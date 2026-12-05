module
public import SAPHillCoercivity
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.Normed.Operator.Banach
@[expose] public section
open Set Filter MeasureTheory
open scoped Topology MeasureTheory NNReal ContDiff
namespace SAP

/-! S020: the actual real L² graph of the compactly supported differential
expression, with linearity, symmetry and density. -/

theorem hill_core_continuous {u : ℝ → ℝ} (hu : HillCore u) : Continuous u := by
  obtain ⟨v,w,h,_⟩ := hu
  exact continuous_iff_continuousAt.mpr fun t => (h.1 t).continuousAt

theorem hill_smooth_compact_core {u : ℝ → ℝ}
    (hs : HasCompactSupport u) (hc : ContDiff ℝ 2 u) : HillCore u := by
  have h1 : ContDiff ℝ 1 (deriv u) := hc.deriv'
  have h2 : ContDiff ℝ 0 (deriv (deriv u)) := h1.deriv'
  obtain ⟨R,hR,hcut⟩ := hs.exists_pos_le_norm
  have hz (t : ℝ) (ht : R < |t|) : u t=0 := hcut t (by simpa [Real.norm_eq_abs] using ht.le)
  have hv (t : ℝ) (ht : R < |t|) : deriv u t=0 := by
    have he : u =ᶠ[𝓝 t] (fun _ : ℝ => 0) := by
      filter_upwards [ (isOpen_lt continuous_const continuous_abs).mem_nhds ht ] with s hs'
      exact hz s hs'
    exact ((hc.differentiable (by norm_num) t).hasDerivAt.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const t (0:ℝ))
  have hw (t : ℝ) (ht : R < |t|) : deriv (deriv u) t=0 := by
    have he : deriv u =ᶠ[𝓝 t] (fun _ : ℝ => 0) := by
      filter_upwards [ (isOpen_lt continuous_const continuous_abs).mem_nhds ht ] with s hs'
      exact hv s hs'
    exact ((h1.differentiable (by norm_num) t).hasDerivAt.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const t (0:ℝ))
  refine ⟨deriv u,deriv (deriv u),⟨fun t => (hc.differentiable (by norm_num) t).hasDerivAt,
    fun t => (h1.differentiable (by norm_num) t).hasDerivAt,h2.continuous⟩,2*R,by linarith,?_⟩
  intro t ht
  have hh : R < |t| := by linarith
  exact ⟨hz t hh,hv t hh,hw t hh⟩

noncomputable def hillCoreL2In (q : ℝ → ℝ) (hq : Continuous q) : hillCoreSubmodule →ₗ[ℝ] HillL2 where
  toFun u := (hill_core_memLp u.property hq).1.toLp u.val
  map_add' u v := by
    change (hill_core_memLp (hill_core_add u.property v.property) hq).1.toLp (u.val+v.val)=_
    exact (hill_core_memLp u.property hq).1.toLp_add (hill_core_memLp v.property hq).1
  map_smul' c u := by
    change (hill_core_memLp (hill_core_smul u.property c) hq).1.toLp (c • u.val)=_
    exact MemLp.toLp_const_smul c (hill_core_memLp u.property hq).1

noncomputable def hillCoreL2Out (q : ℝ → ℝ) (hq : Continuous q) : hillCoreSubmodule →ₗ[ℝ] HillL2 where
  toFun u := (hill_core_memLp u.property hq).2.toLp (hillDifferential q u.val)
  map_add' u v := by
    let hu := (hill_core_memLp u.property hq).2
    let hv := (hill_core_memLp v.property hq).2
    let hw := (hill_core_memLp (hill_core_add u.property v.property) hq).2
    change hw.toLp (hillDifferential q (u.val+v.val))=hu.toLp _+hv.toLp _
    rw [← hu.toLp_add hv]
    apply (hw.toLp_eq_toLp_iff (hu.add hv)).mpr
    exact Eventually.of_forall fun t => congrFun (hill_core_differential_add u.property v.property q) t
  map_smul' c u := by
    let hu := (hill_core_memLp u.property hq).2
    let hw := (hill_core_memLp (hill_core_smul u.property c) hq).2
    change hw.toLp (hillDifferential q (c • u.val))=c • hu.toLp (hillDifferential q u.val)
    rw [← MemLp.toLp_const_smul c hu]
    apply (hw.toLp_eq_toLp_iff (hu.const_smul c)).mpr
    exact Eventually.of_forall fun t => congrFun (hill_core_differential_smul u.property q c) t

noncomputable def hillCoreL2Pair (q : ℝ → ℝ) (hq : Continuous q) :
    hillCoreSubmodule →ₗ[ℝ] (HillL2 × HillL2) :=
  (hillCoreL2In q hq).prod (hillCoreL2Out q hq)

noncomputable def hillL2GraphSubmodule (q : ℝ → ℝ) (hq : Continuous q) : Submodule ℝ (HillL2 × HillL2) :=
  (hillCoreL2Pair q hq).range

theorem hill_l2_graph_exact (q : ℝ → ℝ) (hq : Continuous q) (p : HillL2 × HillL2) :
    p ∈ hillL2GraphSubmodule q hq ↔ p ∈ hillCoreL2Graph q hq := by
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨u.val,u.property,(congrArg Prod.fst hu).symm,(congrArg Prod.snd hu).symm⟩
  · rintro ⟨u,hu,h1,h2⟩
    exact ⟨⟨u,hu⟩,Prod.ext h1.symm h2.symm⟩

theorem hill_l2_graph_vertical (q : ℝ → ℝ) (hq : Continuous q)
    (p : HillL2 × HillL2) (hp : p ∈ hillL2GraphSubmodule q hq) (hz : p.1=0) : p.2=0 := by
  have h := (hill_l2_graph_exact q hq p).mp hp
  have h0 := (hill_l2_graph_exact q hq (0,0)).mp ((hillL2GraphSubmodule q hq).zero_mem)
  have he : p=(0,p.2) := Prod.ext hz rfl
  rw [he] at h
  exact hill_core_l2_graph_single hq h h0

noncomputable def hillL2CoreMap (q : ℝ → ℝ) (hq : Continuous q) : HillL2 →ₗ.[ℝ] HillL2 :=
  (hillL2GraphSubmodule q hq).toLinearPMap

theorem hill_l2_core_map_graph (q : ℝ → ℝ) (hq : Continuous q) :
    (hillL2CoreMap q hq).graph=hillL2GraphSubmodule q hq :=
  Submodule.toLinearPMap_graph_eq _ (hill_l2_graph_vertical q hq)

theorem hill_l2_core_dense (q : ℝ → ℝ) (hq : Continuous q) :
    Dense (Set.range (hillCoreL2In q hq)) := by
  have hd := Lp.dense_hasCompactSupport_contDiff (E := ℝ) (F := ℝ)
    (μ := (volume : Measure ℝ)) (p := 2) (by norm_num)
  apply hd.mono
  rintro x ⟨g,hg,hs,hc⟩
  have hc' : ContDiff ℝ ∞ g := hc
  have hgcore : HillCore g := hill_smooth_compact_core hs (ContDiff.of_le hc' (by norm_num))
  refine ⟨⟨g,hgcore⟩,?_⟩
  apply Lp.ext
  exact (hill_core_memLp hgcore hq).1.coeFn_toLp.trans hg.symm

theorem hill_l2_core_domain_dense (q : ℝ → ℝ) (hq : Continuous q) :
    Dense (↑(hillL2CoreMap q hq).domain : Set HillL2) := by
  apply (hill_l2_core_dense q hq).mono
  rintro x ⟨u,hu⟩
  change x ∈ (hillL2CoreMap q hq).domain
  rw [hillL2CoreMap,Submodule.toLinearPMap_domain]
  exact ⟨hillCoreL2Pair q hq u,⟨u,rfl⟩,hu⟩

theorem hill_l2_inner_representatives {f g : ℝ → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    inner ℝ (hf.toLp f) (hg.toLp g)=∫ t, f t*g t := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with t h1 h2
  rw [Real.inner_apply,h1,h2]

theorem hill_l2_core_pair_symmetry {q : ℝ → ℝ} (hq : Continuous q)
    {p r : HillL2 × HillL2} (hp : p ∈ hillL2GraphSubmodule q hq)
    (hr : r ∈ hillL2GraphSubmodule q hq) : inner ℝ p.1 r.2=inner ℝ p.2 r.1 := by
  obtain ⟨u,hu,h1,h2⟩ := (hill_l2_graph_exact q hq p).mp hp
  obtain ⟨v,hv,h3,h4⟩ := (hill_l2_graph_exact q hq r).mp hr
  rw [h1,h2,h3,h4,hill_l2_inner_representatives,hill_l2_inner_representatives]
  have hs : ∃ R : ℝ, ∀ t, R ≤ |t| → u t=0 := by
    obtain ⟨_,_,_,R,_,hcut⟩ := hu
    exact ⟨R,fun t ht => (hcut t ht).1⟩
  obtain ⟨R,hcut⟩ := hs
  obtain ⟨_,S,_,hcut'⟩ := hill_core_image (q := q) hu hq
  have hi : Integrable (fun t => u t*hillDifferential q v t) :=
    hill_core_support_integrable ((hill_core_continuous hu).mul (hill_core_image hv hq).1)
      (R := R) (fun t ht => by rw [hcut t ht,zero_mul])
  have hj : Integrable (fun t => hillDifferential q u t*v t) :=
    hill_core_support_integrable ((hill_core_image hu hq).1.mul (hill_core_continuous hv))
      (R := S) (fun t ht => by rw [hcut' t ht,zero_mul])
  have hh := hill_core_full_symmetry hu hv hq
  rw [integral_sub hi hj] at hh
  linarith

/-! S021: closed, densely defined symmetric realization on real L².
The graph closure is proved to be single-valued, not defined by assumption.
The bounded-below estimates pass to the actual closed graph. -/

noncomputable def hillL2ClosedGraph (q : ℝ → ℝ) (hq : Continuous q) : Submodule ℝ (HillL2 × HillL2) :=
  (hillL2GraphSubmodule q hq).topologicalClosure

theorem hill_l2_graph_le_closed (q : ℝ → ℝ) (hq : Continuous q) :
    hillL2GraphSubmodule q hq ≤ hillL2ClosedGraph q hq := by
  intro p hp
  exact subset_closure hp

theorem hill_l2_closed_graph_isClosed (q : ℝ → ℝ) (hq : Continuous q) :
    IsClosed (↑(hillL2ClosedGraph q hq) : Set (HillL2 × HillL2)) := isClosed_closure

theorem hill_l2_closed_pair_symmetry {q : ℝ → ℝ} (hq : Continuous q)
    {p r : HillL2 × HillL2} (hp : p ∈ hillL2ClosedGraph q hq)
    (hr : r ∈ hillL2ClosedGraph q hq) : inner ℝ p.1 r.2=inner ℝ p.2 r.1 := by
  have hleft (s : HillL2 × HillL2) (hs : s ∈ hillL2GraphSubmodule q hq) :
      inner ℝ s.1 r.2=inner ℝ s.2 r.1 := by
    have hc : IsClosed {t : HillL2 × HillL2 | inner ℝ s.1 t.2=inner ℝ s.2 t.1} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    have hi : (↑(hillL2GraphSubmodule q hq) : Set (HillL2 × HillL2)) ⊆
        {t : HillL2 × HillL2 | inner ℝ s.1 t.2=inner ℝ s.2 t.1} :=
      fun t ht => hill_l2_core_pair_symmetry hq hs ht
    exact closure_minimal hi hc hr
  have hc : IsClosed {s : HillL2 × HillL2 | inner ℝ s.1 r.2=inner ℝ s.2 r.1} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  exact closure_minimal (s := (↑(hillL2GraphSubmodule q hq) : Set (HillL2 × HillL2)))
    (fun s hs => hleft s hs) hc hp

theorem hill_l2_closed_graph_vertical (q : ℝ → ℝ) (hq : Continuous q)
    (p : HillL2 × HillL2) (hp : p ∈ hillL2ClosedGraph q hq) (hz : p.1=0) : p.2=0 := by
  have hc : IsClosed {x : HillL2 | inner ℝ p.2 x=0} := isClosed_eq (by fun_prop) continuous_const
  have hi : Set.range (hillCoreL2In q hq) ⊆ {x : HillL2 | inner ℝ p.2 x=0} := by
    rintro x ⟨u,hu⟩
    have hmem : hillCoreL2Pair q hq u ∈ hillL2ClosedGraph q hq :=
      hill_l2_graph_le_closed q hq ⟨u,rfl⟩
    have hh := hill_l2_closed_pair_symmetry hq hp hmem
    change inner ℝ p.1 (hillCoreL2Out q hq u)=inner ℝ p.2 (hillCoreL2In q hq u) at hh
    rw [hz,hu] at hh
    simpa using hh.symm
  have hh : inner ℝ p.2 p.2=0 := closure_minimal hi hc (hill_l2_core_dense q hq p.2)
  rw [real_inner_self_eq_norm_sq] at hh
  exact norm_eq_zero.mp (by nlinarith : ‖p.2‖=0)

noncomputable def hillL2ClosedMap (q : ℝ → ℝ) (hq : Continuous q) : HillL2 →ₗ.[ℝ] HillL2 :=
  (hillL2ClosedGraph q hq).toLinearPMap

theorem hill_l2_closed_map_graph (q : ℝ → ℝ) (hq : Continuous q) :
    (hillL2ClosedMap q hq).graph=hillL2ClosedGraph q hq :=
  Submodule.toLinearPMap_graph_eq _ (hill_l2_closed_graph_vertical q hq)

theorem hill_l2_closed_map_isClosed (q : ℝ → ℝ) (hq : Continuous q) : (hillL2ClosedMap q hq).IsClosed := by
  unfold LinearPMap.IsClosed
  rw [hill_l2_closed_map_graph]
  exact hill_l2_closed_graph_isClosed q hq

theorem hill_l2_core_closable (q : ℝ → ℝ) (hq : Continuous q) : (hillL2CoreMap q hq).IsClosable := by
  refine ⟨hillL2ClosedMap q hq,?_⟩
  rw [hill_l2_core_map_graph,hill_l2_closed_map_graph]
  rfl

theorem hill_l2_closed_is_closure (q : ℝ → ℝ) (hq : Continuous q) :
    (hillL2CoreMap q hq).closure=hillL2ClosedMap q hq := by
  apply LinearPMap.eq_of_eq_graph
  rw [← (hill_l2_core_closable q hq).graph_closure_eq_closure_graph,
    hill_l2_core_map_graph,hill_l2_closed_map_graph]
  rfl

theorem hill_l2_closed_domain_dense (q : ℝ → ℝ) (hq : Continuous q) :
    Dense (↑(hillL2ClosedMap q hq).domain : Set HillL2) := by
  apply (hill_l2_core_domain_dense q hq).mono
  intro x hx
  change x ∈ (hillL2CoreMap q hq).domain at hx
  change x ∈ (hillL2ClosedMap q hq).domain
  rw [hillL2CoreMap,Submodule.toLinearPMap_domain] at hx
  rw [hillL2ClosedMap,Submodule.toLinearPMap_domain]
  obtain ⟨p,hp,hx⟩ := hx
  exact ⟨p,hill_l2_graph_le_closed q hq hp,hx⟩

theorem hill_l2_closed_map_symmetric (q : ℝ → ℝ) (hq : Continuous q) :
    (hillL2ClosedMap q hq).IsFormalAdjoint (hillL2ClosedMap q hq) := by
  intro x y
  have hx := (hillL2ClosedMap q hq).mem_graph x
  have hy := (hillL2ClosedMap q hq).mem_graph y
  rw [hill_l2_closed_map_graph] at hx hy
  exact (hill_l2_closed_pair_symmetry hq hx hy).symm

theorem hill_l2_shifted_norm {q : ℝ → ℝ} (hq : Continuous q) {u : ℝ → ℝ}
    (hu : HillCore u) (E : ℝ) :
    ‖(hill_core_memLp hu hq).2.toLp (hillDifferential q u)-
        E • (hill_core_memLp hu hq).1.toLp u‖^2 = ∫ t, (hillDifferential q u t-E*u t)^2 := by
  let h1 := (hill_core_memLp hu hq).1
  let h2 := (hill_core_memLp hu hq).2
  have hs : MemLp (fun t => hillDifferential q u t-E*u t) 2 volume := h2.sub (h1.const_smul E)
  have he : hs.toLp (fun t => hillDifferential q u t-E*u t)=h2.toLp _-E • h1.toLp _ := by
    apply Lp.ext
    filter_upwards [hs.coeFn_toLp,h2.coeFn_toLp,h1.coeFn_toLp,
      Lp.coeFn_sub (h2.toLp (hillDifferential q u)) (E • h1.toLp u),
      Lp.coeFn_smul E (h1.toLp u)] with t ha hb hc hd he
    rw [ha,hd]
    change hillDifferential q u t-E*u t=(h2.toLp (hillDifferential q u)) t-(E • h1.toLp u : HillL2) t
    rw [hb,he]
    change hillDifferential q u t-E*u t=hillDifferential q u t-E*(h1.toLp u) t
    rw [hc]
  rw [← he,hill_l2_norm_square]

theorem hill_l2_core_coercivity_iff {q : ℝ → ℝ} (hq : Continuous q) (E : ℝ) :
    HillCoreCoercive q E ↔ ∃ C : ℝ, 0≤C ∧ ∀ p ∈ hillL2GraphSubmodule q hq,
      ‖p.1‖^2 ≤ C*‖p.2-E • p.1‖^2 := by
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,?_⟩
    intro p hp
    obtain ⟨u,hu,h1,h2⟩ := (hill_l2_graph_exact q hq p).mp hp
    rw [h1,h2,hill_l2_norm_square,hill_l2_shifted_norm hq hu E]
    exact h u hu
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,?_⟩
    intro u hu
    have hh := h (hillCoreL2Pair q hq ⟨u,hu⟩) ⟨⟨u,hu⟩,rfl⟩
    change ‖(hill_core_memLp hu hq).1.toLp u‖^2 ≤ C*‖(hill_core_memLp hu hq).2.toLp
      (hillDifferential q u)-E • (hill_core_memLp hu hq).1.toLp u‖^2 at hh
    rw [hill_l2_norm_square,hill_l2_shifted_norm hq hu E] at hh
    exact hh

def HillClosedCoercive {q : ℝ → ℝ} (hq : Continuous q) (E : ℝ) : Prop :=
  ∃ C : ℝ, 0≤C ∧ ∀ p ∈ hillL2ClosedGraph q hq, ‖p.1‖^2 ≤ C*‖p.2-E • p.1‖^2

theorem hill_l2_closed_coercivity_iff {q : ℝ → ℝ} (hq : Continuous q) (E : ℝ) :
    HillClosedCoercive hq E ↔ HillCoreCoercive q E := by
  rw [hill_l2_core_coercivity_iff hq E]
  constructor
  · rintro ⟨C,hC,h⟩
    exact ⟨C,hC,fun p hp => h p (hill_l2_graph_le_closed q hq hp)⟩
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,?_⟩
    have hc : IsClosed {p : HillL2 × HillL2 | ‖p.1‖^2 ≤ C*‖p.2-E • p.1‖^2} :=
      isClosed_le (by fun_prop) (by fun_prop)
    intro p hp
    exact closure_minimal (s := (↑(hillL2GraphSubmodule q hq) : Set (HillL2 × HillL2)))
      (fun r hr => h r hr) hc hp

theorem hill_l2_closed_coercive_iff_gap {q : ℝ → ℝ} {E L : ℝ}
    (F : HillFrame q E) (hq : Continuous q) (hp : Function.Periodic q L) (hL : 0<L) :
    HillClosedCoercive hq E ↔ 4<(F.y L+F.r L)^2 := by
  rw [hill_l2_closed_coercivity_iff hq E,hill_core_coercive_iff_gap F hq hp hL]

/-- Shifted image of the actual closed graph. The graph topology is inherited
from the complete product, not from the unbounded operator's domain norm. -/
noncomputable def hillL2ClosedShift {q : ℝ → ℝ} (hq : Continuous q) (E : ℝ) :
    hillL2ClosedGraph q hq →L[ℝ] HillL2 :=
  ((ContinuousLinearMap.snd ℝ HillL2 HillL2)-E • (ContinuousLinearMap.fst ℝ HillL2 HillL2)).comp
    (hillL2ClosedGraph q hq).subtypeL

theorem hill_l2_closed_shift_bound {q : ℝ → ℝ} (hq : Continuous q) (E : ℝ)
    (hc : HillClosedCoercive hq E) : ∃ C : ℝ, 0<C ∧
      ∀ p : hillL2ClosedGraph q hq, ‖p‖ ≤ C*‖hillL2ClosedShift hq E p‖ := by
  obtain ⟨K,hK,hb⟩ := hc
  let A := Real.sqrt K
  have hA : 0≤A := Real.sqrt_nonneg K
  have hA2 : A^2=K := Real.sq_sqrt hK
  refine ⟨1+(1+|E|)*A,by positivity,?_⟩
  intro p
  have hp := hb p.val p.property
  change ‖p.val.1‖^2 ≤ K*‖hillL2ClosedShift hq E p‖^2 at hp
  have hx : ‖p.val.1‖ ≤ A*‖hillL2ClosedShift hq E p‖ := by
    have hh : ‖p.val.1‖^2≤(A*‖hillL2ClosedShift hq E p‖)^2 := by
      rw [mul_pow,hA2]
      exact hp
    nlinarith [norm_nonneg p.val.1,mul_nonneg hA (norm_nonneg (hillL2ClosedShift hq E p))]
  have he : p.val.2=hillL2ClosedShift hq E p+E • p.val.1 := by
    change p.val.2=p.val.2-E • p.val.1+E • p.val.1
    abel
  have hy : ‖p.val.2‖≤(1+|E| * A)*‖hillL2ClosedShift hq E p‖ := by
    rw [he]
    calc
      _ ≤ ‖hillL2ClosedShift hq E p‖+‖E • p.val.1‖ := norm_add_le _ _
      _ = ‖hillL2ClosedShift hq E p‖+|E| * ‖p.val.1‖ := by rw [norm_smul,Real.norm_eq_abs]
      _ ≤ ‖hillL2ClosedShift hq E p‖+|E| * (A*‖hillL2ClosedShift hq E p‖) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hx (abs_nonneg E)) _
      _ = _ := by ring
  change max ‖p.val.1‖ ‖p.val.2‖ ≤ _
  apply max_le
  · exact hx.trans (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg (abs_nonneg E) hA]) (norm_nonneg _))
  · exact hy.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

theorem hill_l2_closed_shift_antilipschitz {q : ℝ → ℝ} (hq : Continuous q) (E : ℝ)
    (hc : HillClosedCoercive hq E) : ∃ C : ℝ≥0, AntilipschitzWith C (hillL2ClosedShift hq E) := by
  obtain ⟨C,hC,hb⟩ := hill_l2_closed_shift_bound hq E hc
  refine ⟨⟨C,hC.le⟩,AntilipschitzWith.of_le_mul_dist ?_⟩
  intro x y
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact hb (x-y)

theorem hill_l2_closed_shift_closed_range {q : ℝ → ℝ} (hq : Continuous q) (E : ℝ)
    (hc : HillClosedCoercive hq E) : IsClosed (Set.range (hillL2ClosedShift hq E)) := by
  let : CompleteSpace (hillL2ClosedGraph q hq) :=
    (hill_l2_closed_graph_isClosed q hq).completeSpace_coe
  obtain ⟨C,hC⟩ := hill_l2_closed_shift_antilipschitz hq E hc
  exact hC.isClosed_range (hillL2ClosedShift hq E).uniformContinuous

/-! S022: compact sources have exponentially decaying inhomogeneous
solutions in a hyperbolic gap. Cut them off in the genuine C² core and
estimate the resulting source error in real L². -/

theorem hill_source_integral_zero {f : ℝ → ℝ} {a b : ℝ}
    (h : ∀ t ∈ uIcc a b, f t=0) : (∫ t in a..b, f t)=0 := by
  calc
    _ = ∫ t in a..b, (0:ℝ) := intervalIntegral.integral_congr h
    _ = 0 := by simp

theorem hill_source_tail_coefficients {u z f : ℝ → ℝ} (hu : Continuous u)
    (hz : Continuous z) (hf : Continuous f) {R W : ℝ} (hR : 0<R)
    (hcut : ∀ t, R ≤ |t| → f t=0) :
    (∀ t, R≤t → hillSourceLeft z f W (-R) t=hillSourceLeft z f W (-R) R ∧
      hillSourceRight u f W R t=0) ∧
    (∀ t, t≤ -R → hillSourceLeft z f W (-R) t=0 ∧
      hillSourceRight u f W R t=hillSourceRight u f W R (-R)) := by
  have hzu (g : ℝ → ℝ) (a b : ℝ) (hab : a≤b) (ha : R≤a) :
      (∫ t in a..b, g t*f t/W)=0 := by
    apply hill_source_integral_zero
    intro t ht
    rw [uIcc_of_le hab] at ht
    rw [hcut t (le_trans (ha.trans ht.1) (le_abs_self t)),mul_zero,zero_div]
  have hzl (g : ℝ → ℝ) (a b : ℝ) (hab : a≤b) (hb : b≤ -R) :
      (∫ t in a..b, g t*f t/W)=0 := by
    apply hill_source_integral_zero
    intro t ht
    rw [uIcc_of_le hab] at ht
    rw [hcut t (by have hh := ht.2.trans hb; rw [abs_of_nonpos (by linarith : t≤0)]; linarith),mul_zero,zero_div]
  constructor
  · intro t ht
    have hh := intervalIntegral.integral_add_adjacent_intervals
      (((hz.mul hf).div_const W).intervalIntegrable (μ := volume) (-R) R)
      (((hz.mul hf).div_const W).intervalIntegrable (μ := volume) R t)
    change (∫ s in (-R)..R,z s*f s/W)+(∫ s in R..t,z s*f s/W)=(∫ s in (-R)..t,z s*f s/W) at hh
    rw [hzu z R t ht le_rfl,add_zero] at hh
    constructor
    · rw [hill_source_left_integral hz hf,hill_source_left_integral hz hf]
      exact hh.symm
    · rw [hill_source_right_integral hu hf,intervalIntegral.integral_symm,hzu u R t ht le_rfl,neg_zero]
  · intro t ht
    have hh := intervalIntegral.integral_add_adjacent_intervals
      (((hu.mul hf).div_const W).intervalIntegrable (μ := volume) t (-R))
      (((hu.mul hf).div_const W).intervalIntegrable (μ := volume) (-R) R)
    change (∫ s in t..(-R),u s*f s/W)+(∫ s in (-R)..R,u s*f s/W)=(∫ s in t..R,u s*f s/W) at hh
    rw [hzl u t (-R) ht le_rfl,zero_add] at hh
    constructor
    · rw [hill_source_left_integral hz hf,intervalIntegral.integral_symm,hzl z t (-R) ht le_rfl,neg_zero]
    · rw [hill_source_right_integral hu hf,hill_source_right_integral hu hf]
      exact hh.symm

theorem hill_exponential_tail_square_integrable {g : ℝ → ℝ} (hg : Continuous g)
    {R a C D : ℝ} (hR : 0<R) (ha : 0<a)
    (hC : 0≤C) (hD : 0≤D)
    (hr : ∀ t, R≤t → |g t|≤C*Real.exp (-(a*t)))
    (hl : ∀ t, t≤ -R → |g t|≤D*Real.exp (a*t)) : Integrable (fun t => g t^2) := by
  let H := fun t : ℝ => |g t| * Real.exp (a*|t|)
  have hH : Continuous H := hg.abs.mul (Real.continuous_exp.comp (continuous_const.mul continuous_abs))
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image (K := Icc (-R) R) hH.continuousOn
  let K := max (max C D) (max B 0)
  have hK : 0≤K := by
    have hh : 0 ≤ max C D := by
      rcases le_total C D with h | h
      · rwa [max_eq_right h]
      · rwa [max_eq_left h]
    exact hh.trans (le_max_left _ _)
  have hb (t : ℝ) : |g t|≤K*Real.exp (-(a*|t|)) := by
    by_cases h : R≤t
    · rw [abs_of_nonneg (hR.le.trans h)]
      exact (hr t h).trans (mul_le_mul_of_nonneg_right ((le_max_left C D).trans (le_max_left _ _)) (Real.exp_pos _).le)
    · by_cases h' : t≤ -R
      · rw [abs_of_nonpos (by linarith : t≤0),show -(a*(-t))=a*t by ring]
        exact (hl t h').trans (mul_le_mul_of_nonneg_right ((le_max_right C D).trans (le_max_left _ _)) (Real.exp_pos _).le)
      · have ht : t∈Icc (-R) R := ⟨(lt_of_not_ge h').le,(lt_of_not_ge h).le⟩
        have hh : H t≤K := (hB ⟨t,ht,rfl⟩).trans ((le_max_left B 0).trans (le_max_right _ _))
        have hh' := mul_le_mul_of_nonneg_right hh (Real.exp_pos (-(a*|t|))).le
        change |g t| * Real.exp (a*|t|)*Real.exp (-(a*|t|))≤_ at hh'
        rw [mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one] at hh'
        exact hh'
  apply ((hill_exp_majorant_integrable (show 0<2*a by linarith) 0).const_mul (K^2)).mono'
    (hg.pow 2).aestronglyMeasurable
  filter_upwards [] with t
  change ‖g t ^ 2‖ ≤ K ^ 2 * hillExpMajorant (2 * a) 0 t
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (g t))]
  have hh := mul_le_mul (hb t) (hb t) (abs_nonneg (g t)) (mul_nonneg hK (Real.exp_pos _).le)
  change g t^2 ≤ K^2 * hillExpMajorant (2*a) 0 t
  calc
    g t^2 = |g t| * |g t| := by rw [← pow_two, sq_abs]
    _ ≤ (K * Real.exp (-(a*|t|))) * (K * Real.exp (-(a*|t|))) := hh
    _ = K^2 * hillExpMajorant (2*a) 0 t := by
      unfold hillExpMajorant
      rw [zero_sub,abs_neg,show -(2*a*|t|)= -(a*|t|)+ -(a*|t|) by ring, Real.exp_add]
      ring

/-- A finite-source Green solution and its first derivative are both square
integrable on the whole line; no derivative estimate is assumed. -/
theorem hill_gap_forced_l2_jet {q f : ℝ → ℝ} {E L R : ℝ}
    (F : HillFrame q E) (hp : Function.Periodic q L) (hL : 0<L)
    (hgap : 4<(F.y L+F.r L)^2) (hf : Continuous f) (hR : 0<R)
    (hcut : ∀ t, R≤|t| → f t=0) :
    ∃ Y P : ℝ → ℝ, (∀ t, HasDerivAt Y (P t) t) ∧
      (∀ t, HasDerivAt P (-(E+q t)*Y t-f t) t) ∧
      Integrable (fun t => Y t^2) ∧ Integrable (fun t => P t^2) := by
  obtain ⟨m,n,hmn,hm,hm1,_,u,v,z,r,hu,hz,hup,hzp,hw⟩ := hill_hyperbolic_fundamental_pair F hp hgap
  obtain ⟨a,ha,hmw,hnw⟩ := hill_bloch_rate hL hm hm1 hmn
  have huc : Continuous u := continuous_iff_continuousAt.mpr fun t => (hu.1 t).continuousAt
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun t => (hu.2 t).continuousAt
  have hzc : Continuous z := continuous_iff_continuousAt.mpr fun t => (hz.1 t).continuousAt
  have hrc : Continuous r := continuous_iff_continuousAt.mpr fun t => (hz.2 t).continuousAt
  obtain ⟨C,hC,hcu⟩ := hill_bloch_weight_bound hL.ne' huc (fun t => (hup t).1) hmw
  obtain ⟨D,hD,hcv⟩ := hill_bloch_weight_bound hL.ne' hvc (fun t => (hup t).2) hmw
  obtain ⟨B,hB,hcz⟩ := hill_bloch_weight_bound hL.ne' hzc (fun t => (hzp t).1) hnw
  obtain ⟨J,hJ,hcr⟩ := hill_bloch_weight_bound hL.ne' hrc (fun t => (hzp t).2) hnw
  let W := u 0*r 0-v 0*z 0
  have hW : W≠0 := hw 0
  have hWr (t : ℝ) : u t*r t-v t*z t=W := (hill_wronskian hu hz 0 t).symm
  let Y := hillFiniteGreen u z f W (-R) R
  let P := hillFiniteGreenVelocity u v z r f W (-R) R
  obtain ⟨hY,hP⟩ := hill_finite_green_jet hu hz hf hW hWr (-R) R
  have hYc : Continuous Y := continuous_iff_continuousAt.mpr fun t => (hY t).continuousAt
  have hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
  obtain ⟨htr,htl⟩ := hill_source_tail_coefficients huc hzc hf (W := W) hR hcut
  let A := hillSourceLeft z f W (-R) R
  let G := hillSourceRight u f W R (-R)
  refine ⟨Y,P,hY,hP,?_,?_⟩
  · apply hill_exponential_tail_square_integrable hYc hR ha (mul_nonneg (abs_nonneg A) hC) (mul_nonneg (abs_nonneg G) hB)
    · intro t ht
      obtain ⟨h1,h2⟩ := htr t ht
      dsimp [Y,hillFiniteGreen]
      rw [h1,h2,zero_mul,add_zero,abs_mul]
      exact (mul_le_mul_of_nonneg_left (hcu t) (abs_nonneg A)).trans_eq (by ring)
    · intro t ht
      obtain ⟨h1,h2⟩ := htl t ht
      dsimp [Y,hillFiniteGreen]
      rw [h1,h2,zero_mul,zero_add,abs_mul]
      have hh := mul_le_mul_of_nonneg_left (hcz t) (abs_nonneg G)
      rw [show -((-a)*t)=a*t by ring] at hh
      exact hh.trans_eq (by ring)
  · apply hill_exponential_tail_square_integrable hPc hR ha (mul_nonneg (abs_nonneg A) hD) (mul_nonneg (abs_nonneg G) hJ)
    · intro t ht
      obtain ⟨h1,h2⟩ := htr t ht
      dsimp [P,hillFiniteGreenVelocity]
      rw [h1,h2,zero_mul,add_zero,abs_mul]
      exact (mul_le_mul_of_nonneg_left (hcv t) (abs_nonneg A)).trans_eq (by ring)
    · intro t ht
      obtain ⟨h1,h2⟩ := htl t ht
      dsimp [P,hillFiniteGreenVelocity]
      rw [h1,h2,zero_mul,zero_add,abs_mul]
      have hh := mul_le_mul_of_nonneg_left (hcr t) (abs_nonneg G)
      rw [show -((-a)*t)=a*t by ring] at hh
      exact hh.trans_eq (by ring)

theorem hill_forced_cutoff_jet {q f Y P : ℝ → ℝ} {E R : ℝ}
    (hq : Continuous q) (hf : Continuous f)
    (hY : ∀ t, HasDerivAt Y (P t) t)
    (hP : ∀ t, HasDerivAt P (-(E+q t)*Y t-f t) t) :
    HillJet2 (fun t => hillWeylCut R t*Y t)
      (fun t => hillWeylD R t*Y t+hillWeylCut R t*P t)
      (fun t => hillWeylDD R t*Y t+2*hillWeylD R t*P t+
        hillWeylCut R t*(-(E+q t)*Y t-f t)) := by
  have hYc : Continuous Y := continuous_iff_continuousAt.mpr fun t => (hY t).continuousAt
  have hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
  have hc : Continuous (hillWeylCut R) := continuous_iff_continuousAt.mpr fun t => (hill_weyl_cut_deriv R t).continuousAt
  have hd : Continuous (hillWeylD R) := continuous_iff_continuousAt.mpr fun t => (hill_weyl_cut_second R t).continuousAt
  have he : Continuous (hillWeylDD R) := by
    have hh := (hill_weyl_bump_deriv_regular.deriv' : ContDiff ℝ 0 (deriv (deriv (hillWeylBump : ℝ → ℝ)))).continuous
    exact (hh.comp (continuous_id.div_const R)).div_const (R^2)
  refine ⟨?_,?_,?_⟩
  · intro t
    exact (hill_weyl_cut_deriv R t).mul (hY t)
  · intro t
    exact (((hill_weyl_cut_second R t).mul (hY t)).add ((hill_weyl_cut_deriv R t).mul (hP t))).congr_deriv (by ring)
  · exact ((he.mul hYc).add ((continuous_const.mul hd).mul hPc)).add
      (hc.mul (((continuous_const.add hq).neg.mul hYc).sub hf))

theorem hill_forced_cutoff_core {q f Y P : ℝ → ℝ} {E R : ℝ}
    (hq : Continuous q) (hf : Continuous f) (hR : 0<R)
    (hY : ∀ t, HasDerivAt Y (P t) t)
    (hP : ∀ t, HasDerivAt P (-(E+q t)*Y t-f t) t) :
    HillCore (fun t => hillWeylCut R t*Y t) := by
  refine ⟨_,_,hill_forced_cutoff_jet (R := R) hq hf hY hP,3*R,by linarith,?_⟩
  intro t ht
  have hh : 2*R < |t| := by linarith
  obtain ⟨h1,h2⟩ := hill_weyl_cut_derivatives_zero hR hh
  simp [hill_weyl_cut_zero hR hh.le,h1,h2]

theorem hill_forced_cutoff_error {q f Y P : ℝ → ℝ} {E R R₀ : ℝ}
    (hq : Continuous q) (hf : Continuous f) (hR : 0<R) (hRR : R₀≤R)
    (hcut : ∀ t, R₀≤|t| → f t=0)
    (hY : ∀ t, HasDerivAt Y (P t) t)
    (hP : ∀ t, HasDerivAt P (-(E+q t)*Y t-f t) t) (t : ℝ) :
    hillDifferential q (fun s => hillWeylCut R s*Y s) t-E*(hillWeylCut R t*Y t)-f t=
      -hillWeylDD R t*Y t-2*hillWeylD R t*P t := by
  rw [hill_jet2_expression (hill_forced_cutoff_jet (R := R) hq hf hY hP) q t]
  have hh : hillWeylCut R t*f t=f t := by
    by_cases h : |t|≤R
    · rw [hill_weyl_cut_one hR h,one_mul]
    · rw [hcut t (hRR.trans (lt_of_not_ge h).le),mul_zero]
  linear_combination hh

theorem hill_cutoff_uniform_error_bound : ∃ A B : ℝ, 0≤A ∧ 0≤B ∧
    ∀ R t : ℝ, 0<R → (hillWeylD R t)^2≤A/R^2 ∧ (hillWeylDD R t)^2≤B/R^4 := by
  obtain ⟨A,B,hA,hB,h⟩ := hill_weyl_derivative_bounds
  refine ⟨A,B,hA,hB,?_⟩
  intro R t hR
  by_cases ht : |t|≤2*R
  · exact h R t hR ht
  · obtain ⟨h1,h2⟩ := hill_weyl_cut_derivatives_zero hR (lt_of_not_ge ht)
    rw [h1,h2]
    constructor
    · simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using (div_nonneg hA (sq_nonneg R))
    · simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using (div_nonneg hB (pow_nonneg hR.le 4))

theorem hill_forced_error_square {y p d b A B : ℝ} (hd : d^2≤A) (hb : b^2≤B) :
    (-b*y-2*d*p)^2≤2*B*y^2+8*A*p^2 := by
  have h1 := mul_le_mul_of_nonneg_right hb (sq_nonneg y)
  have h2 := mul_le_mul_of_nonneg_right hd (sq_nonneg p)
  nlinarith [sq_nonneg (b*y-2*d*p)]

theorem hill_l2_source_error_norm {q f u : ℝ → ℝ} (hq : Continuous q) (hu : HillCore u)
    (hf : MemLp f 2 volume) (E : ℝ) :
    ‖(hill_core_memLp hu hq).2.toLp (hillDifferential q u)-
      E • (hill_core_memLp hu hq).1.toLp u-hf.toLp f‖^2=
    ∫ t, (hillDifferential q u t-E*u t-f t)^2 := by
  let h1 := (hill_core_memLp hu hq).1
  let h2 := (hill_core_memLp hu hq).2
  have hs : MemLp (fun t => hillDifferential q u t-E*u t) 2 volume := h2.sub (h1.const_smul E)
  have he : hs.toLp (fun t => hillDifferential q u t-E*u t)=h2.toLp _-E • h1.toLp _ := by
    apply Lp.ext
    filter_upwards [hs.coeFn_toLp,h2.coeFn_toLp,h1.coeFn_toLp,
      Lp.coeFn_sub (h2.toLp (hillDifferential q u)) (E • h1.toLp u),
      Lp.coeFn_smul E (h1.toLp u)] with t ha hb hc hd he
    rw [ha,hd]
    change hillDifferential q u t-E*u t=(h2.toLp (hillDifferential q u)) t-(E • h1.toLp u : HillL2) t
    rw [hb,he]
    change hillDifferential q u t-E*u t=hillDifferential q u t-E*(h1.toLp u) t
    rw [hc]
  rw [← he,← hs.toLp_sub hf,hill_l2_norm_square]
  rfl

/-- For a fixed compact source, the cutoff error tends to zero in the actual
L² norm. This produces dense shifted range without invoking an abstract
resolvent or assuming a spectral theorem. -/
theorem hill_gap_source_approximation {q f : ℝ → ℝ} {E L R₀ : ℝ}
    (F : HillFrame q E) (hq : Continuous q) (hp : Function.Periodic q L)
    (hL : 0<L) (hgap : 4<(F.y L+F.r L)^2) (hf : Continuous f)
    (hR₀ : 0<R₀) (hcut : ∀ t, R₀≤|t| → f t=0) (ε : ℝ) (hε : 0<ε) :
    ∃ u : ℝ → ℝ, HillCore u ∧ (∫ t, (hillDifferential q u t-E*u t-f t)^2)<ε^2 := by
  obtain ⟨Y,P,hY,hP,hI,hJ⟩ := hill_gap_forced_l2_jet F hp hL hgap hf hR₀ hcut
  obtain ⟨A,B,hA,hB,hbound⟩ := hill_cutoff_uniform_error_bound
  let I := ∫ t, Y t^2
  let J := ∫ t, P t^2
  have hI0 : 0≤I := integral_nonneg (fun t => sq_nonneg (Y t))
  have hJ0 : 0≤J := integral_nonneg (fun t => sq_nonneg (P t))
  let K := 2*B*I+8*A*J
  have hK : 0≤K := by dsimp [K]; positivity
  let R := max (max R₀ 1) (1+K/ε^2)
  have hR₁ : 1≤R := (le_max_right R₀ 1).trans (le_max_left _ _)
  have hR : 0<R := lt_of_lt_of_le zero_lt_one hR₁
  have hRR : R₀≤R := (le_max_left R₀ 1).trans (le_max_left _ _)
  have hlarge : K/ε^2<R := by have hh := le_max_right (max R₀ 1) (1+K/ε^2); linarith
  have hR2 : R≤R^2 := by nlinarith [mul_nonneg hR.le (sub_nonneg.mpr hR₁)]
  have hlarge' : K/ε^2<R^2 := hlarge.trans_le hR2
  have hfin : K/R^2<ε^2 := by
    apply (div_lt_iff₀ (show 0<R^2 by positivity)).2
    have hh := (div_lt_iff₀ (show 0<ε^2 by positivity)).1 hlarge'
    nlinarith only [hh]
  have hpow : R^2≤R^4 := by
    have hh : 1≤R^2 := hR₁.trans hR2
    nlinarith [mul_nonneg (sq_nonneg R) (sub_nonneg.mpr hh)]
  have hB' : B/R^4≤B/R^2 := div_le_div_of_nonneg_left hB (by positivity) hpow
  let u := fun t => hillWeylCut R t*Y t
  have hu : HillCore u := hill_forced_cutoff_core hq hf hR hY hP
  refine ⟨u,hu,?_⟩
  have herr (t : ℝ) : hillDifferential q u t-E*u t-f t=-hillWeylDD R t*Y t-2*hillWeylD R t*P t :=
    hill_forced_cutoff_error hq hf hR hRR hcut hY hP t
  have hb (t : ℝ) : (hillDifferential q u t-E*u t-f t)^2≤
      (2*(B/R^2))*Y t^2+(8*(A/R^2))*P t^2 := by
    rw [herr t]
    obtain ⟨h1,h2⟩ := hbound R t hR
    have hh := hill_forced_error_square (y := Y t) (p := P t) h1 (h2.trans hB')
    exact hh
  have hL : Integrable (fun t => (hillDifferential q u t-E*u t-f t)^2) := by
    obtain ⟨hc,S,hS,hc0⟩ := hill_core_shifted_source (E := E) hq hu
    apply hill_core_support_integrable ((hc.sub hf).pow 2) (R := max S R₀)
    intro t ht
    change (hillDifferential q u t-E*u t-f t)^2=0
    rw [show hillDifferential q u t-E*u t=0 from hc0 t ((le_max_left _ _).trans ht),
      hcut t ((le_max_right _ _).trans ht)]
    norm_num
  have hi := hI.const_mul (2*(B/R^2))
  have hj := hJ.const_mul (8*(A/R^2))
  have hh := integral_mono hL (hi.add hj) hb
  change (∫ t, (hillDifferential q u t-E*u t-f t)^2)≤
    ∫ t, (2*(B/R^2))*Y t^2+(8*(A/R^2))*P t^2 at hh
  rw [integral_add hi hj,integral_const_mul,integral_const_mul] at hh
  have he : (2*(B/R^2))*I+(8*(A/R^2))*J=K/R^2 := by dsimp [K]; ring
  change (∫ t, (hillDifferential q u t-E*u t-f t)^2)≤(2*(B/R^2))*I+(8*(A/R^2))*J at hh
  rw [he] at hh
  exact lt_of_le_of_lt hh hfin

theorem hill_gap_closed_shift_dense {q : ℝ → ℝ} {E L : ℝ}
    (F : HillFrame q E) (hq : Continuous q) (hp : Function.Periodic q L)
    (hL : 0<L) (hgap : 4<(F.y L+F.r L)^2) : Dense (Set.range (hillL2ClosedShift hq E)) := by
  have hsub : Set.range (hillCoreL2In q hq) ⊆ closure (Set.range (hillL2ClosedShift hq E)) := by
    rintro x ⟨u,rfl⟩
    obtain ⟨R,hR,hcut⟩ : ∃ R : ℝ, 0<R ∧ ∀ t, R≤|t| → u.val t=0 := by
      obtain ⟨_,_,_,R,hR,hh⟩ := u.property
      exact ⟨R,hR,fun t ht => (hh t ht).1⟩
    have huc := hill_core_continuous u.property
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨y,hy,he⟩ := hill_gap_source_approximation F hq hp hL hgap huc hR hcut ε hε
    let p : hillL2ClosedGraph q hq := ⟨hillCoreL2Pair q hq ⟨y,hy⟩,
      hill_l2_graph_le_closed q hq ⟨⟨y,hy⟩,rfl⟩⟩
    refine ⟨hillL2ClosedShift hq E p,⟨p,rfl⟩,?_⟩
    rw [dist_eq_norm,norm_sub_rev]
    have hh : ‖hillL2ClosedShift hq E p-hillCoreL2In q hq u‖^2<ε^2 := by
      change ‖(hill_core_memLp hy hq).2.toLp (hillDifferential q y)-
        E • (hill_core_memLp hy hq).1.toLp y-(hill_core_memLp u.property hq).1.toLp u.val‖^2<ε^2
      rw [hill_l2_source_error_norm hq hy (hill_core_memLp u.property hq).1 E]
      exact he
    by_contra! hbad
    have hpos := mul_nonneg (sub_nonneg.mpr hbad) (add_nonneg (norm_nonneg (hillL2ClosedShift hq E p-hillCoreL2In q hq u)) hε.le)
    nlinarith
  intro x
  exact closure_minimal hsub isClosed_closure (hill_l2_core_dense q hq x)

theorem hill_gap_closed_shift_surjective {q : ℝ → ℝ} {E L : ℝ}
    (F : HillFrame q E) (hq : Continuous q) (hp : Function.Periodic q L)
    (hL : 0<L) (hgap : 4<(F.y L+F.r L)^2) : Function.Surjective (hillL2ClosedShift hq E) := by
  have hc := (hill_l2_closed_coercive_iff_gap F hq hp hL).2 hgap
  have hclosed := hill_l2_closed_shift_closed_range hq E hc
  intro x
  have hh := hill_gap_closed_shift_dense F hq hp hL hgap x
  rwa [hclosed.closure_eq] at hh

/-! S023: self-adjointness of the real L² graph closure and its actual real
bounded-inverse spectrum. Complexification and its nonreal resolvent are
separate questions; the real operator is not a replacement for the QFT. -/

theorem hill_l2_core_lower_bound {q : ℝ → ℝ} (hq : Continuous q)
    {Q : ℝ} (hQ : ∀ t, q t≤Q) {p : HillL2 × HillL2}
    (hp : p ∈ hillL2GraphSubmodule q hq) : -Q*‖p.1‖^2≤ inner ℝ p.1 p.2 := by
  obtain ⟨u,hu,h1,h2⟩ := (hill_l2_graph_exact q hq p).mp hp
  rw [h1,h2,hill_l2_norm_square,hill_l2_inner_representatives]
  exact hill_core_full_lower hu hq hQ

theorem hill_l2_core_below_coercive {q : ℝ → ℝ} (hq : Continuous q)
    {Q E : ℝ} (hQ : ∀ t, q t≤Q) (hE : E+Q≤ -1) : HillCoreCoercive q E := by
  apply (hill_l2_core_coercivity_iff hq E).2
  refine ⟨1,by norm_num,?_⟩
  intro p hp
  have hlow := hill_l2_core_lower_bound hq hQ hp
  have hi : inner ℝ p.1 (p.2-E • p.1)=inner ℝ p.1 p.2-E*‖p.1‖^2 := by
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  have hineq : ‖p.1‖^2≤ inner ℝ p.1 (p.2-E • p.1) := by
    rw [hi]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (show E+Q+1≤0 by linarith) (sq_nonneg ‖p.1‖)]
  have hb := hineq.trans (real_inner_le_norm p.1 (p.2-E • p.1))
  have hh : ‖p.1‖≤‖p.2-E • p.1‖ := by
    by_contra! hbad
    have hpos : 0<‖p.1‖ := lt_of_le_of_lt (norm_nonneg _) hbad
    have h := mul_pos hpos (sub_pos.mpr hbad)
    nlinarith only [h,hb]
  have h := mul_le_mul hh hh (norm_nonneg _) (norm_nonneg _)
  nlinarith only [h]

theorem hill_l2_gap_below_bound {q : ℝ → ℝ} {L E Q : ℝ}
    (F : HillFrame q E) (hq : Continuous q) (hp : Function.Periodic q L) (hL : 0<L)
    (hQ : ∀ t, q t≤Q) (hE : E+Q≤ -1) : 4<(F.y L+F.r L)^2 :=
  (hill_core_coercive_iff_gap F hq hp hL).1 (hill_l2_core_below_coercive hq hQ hE)

/-- A real symmetric closed graph with an onto real shift agrees with its
actual Mathlib adjoint. No abstract self-adjointness assumption is used. -/
theorem hill_l2_closed_selfadjoint_of_onto {q : ℝ → ℝ} (hq : Continuous q) (E : ℝ)
    (hsurj : Function.Surjective (hillL2ClosedShift hq E)) : IsSelfAdjoint (hillL2ClosedMap q hq) := by
  apply LinearPMap.isSelfAdjoint_def.mpr
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint (hill_l2_closed_domain_dense q hq),hill_l2_closed_map_graph]
  apply le_antisymm
  · intro p hp
    have ha := (Submodule.mem_adjoint_iff (hillL2ClosedGraph q hq) p).mp hp
    obtain ⟨r,hr⟩ := hsurj (p.2-E • p.1)
    change r.val.2-E • r.val.1=p.2-E • p.1 at hr
    have he : p.2-r.val.2=E • (p.1-r.val.1) := by
      calc
        p.2-r.val.2=(p.2-E • p.1)-(r.val.2-E • r.val.1)+E • (p.1-r.val.1) := by
          rw [smul_sub]
          abel
        _ = _ := by rw [hr,sub_self,zero_add]
    have hzero (s : hillL2ClosedGraph q hq) :
        inner ℝ (hillL2ClosedShift hq E s) (p.1-r.val.1)=0 := by
      have h1 := ha s.val.1 s.val.2 s.property
      have h2 := hill_l2_closed_pair_symmetry hq s.property r.property
      calc
        inner ℝ (hillL2ClosedShift hq E s) (p.1-r.val.1) =
            inner ℝ s.val.2 p.1-inner ℝ s.val.2 r.val.1-inner ℝ s.val.1 (E • (p.1-r.val.1)) := by
          change inner ℝ (s.val.2-E • s.val.1) (p.1-r.val.1)=_
          rw [inner_sub_left,real_inner_smul_left,real_inner_smul_right,inner_sub_right]
        _ = 0 := by rw [← he,inner_sub_right]; linarith
    obtain ⟨s,hs⟩ := hsurj (p.1-r.val.1)
    have hh := hzero s
    rw [hs,real_inner_self_eq_norm_sq] at hh
    have hnorm : ‖p.1-r.val.1‖=0 := by nlinarith
    have hfirst : p.1=r.val.1 := sub_eq_zero.mp (norm_eq_zero.mp hnorm)
    rw [hfirst,sub_self,smul_zero] at he
    have hsecond := sub_eq_zero.mp he
    have hpr : p=r.val := Prod.ext hfirst hsecond
    rw [hpr]
    exact r.property
  · intro p hp
    apply (Submodule.mem_adjoint_iff (hillL2ClosedGraph q hq) p).2
    intro a b hab
    have hh := hill_l2_closed_pair_symmetry hq hab hp
    exact sub_eq_zero.mpr hh.symm

theorem hill_l2_closed_selfadjoint {q : ℝ → ℝ} {L : ℝ}
    (hq : Continuous q) (hp : Function.Periodic q L) (hL : 0<L) :
    IsSelfAdjoint (hillL2ClosedMap q hq) := by
  obtain ⟨Q,_,hQ⟩ := hill_periodic_potential_bound q L hL.ne' hq hp
  let E := -Q-1
  let F := hillPeriodicFrame q E L hL.ne' hq hp
  have hg := hill_l2_gap_below_bound F hq hp hL (fun t => (le_abs_self _).trans (hQ t))
    (show E+Q≤ -1 by dsimp [E]; linarith)
  exact hill_l2_closed_selfadjoint_of_onto hq E (hill_gap_closed_shift_surjective F hq hp hL hg)

/-- Real spectral parameter has a genuine everywhere-defined bounded
linear two-sided inverse of the unbounded real operator shifted by E. -/
def HillRealResolvent {q : ℝ → ℝ} (hq : Continuous q) (E : ℝ) : Prop :=
  ∃ B : HillL2 →L[ℝ] HillL2,
    (∀ f, (B f,f+E • B f) ∈ hillL2ClosedGraph q hq) ∧
    (∀ p ∈ hillL2ClosedGraph q hq, B (p.2-E • p.1)=p.1)

def hillRealSpectrum {q : ℝ → ℝ} (hq : Continuous q) : Set ℝ :=
  {E | ¬ HillRealResolvent hq E}

theorem hill_real_resolvent_coercive {q : ℝ → ℝ} (hq : Continuous q) (E : ℝ)
    (hr : HillRealResolvent hq E) : HillClosedCoercive hq E := by
  obtain ⟨B,_,hB⟩ := hr
  refine ⟨‖B‖^2,sq_nonneg _,?_⟩
  intro p hp
  have h := B.le_opNorm (p.2-E • p.1)
  rw [hB p hp] at h
  have hh := mul_le_mul h h (norm_nonneg _) (mul_nonneg (norm_nonneg B) (norm_nonneg _))
  nlinarith only [hh]

theorem hill_real_resolvent_of_coercive_onto {q : ℝ → ℝ} (hq : Continuous q) (E : ℝ)
    (hc : HillClosedCoercive hq E) (hs : Function.Surjective (hillL2ClosedShift hq E)) :
    HillRealResolvent hq E := by
  obtain ⟨K,hK,hb⟩ := hill_l2_closed_shift_bound hq E hc
  obtain ⟨C,hC⟩ := hill_l2_closed_shift_antilipschitz hq E hc
  let e : hillL2ClosedGraph q hq ≃ₗ[ℝ] HillL2 :=
    LinearEquiv.ofBijective (hillL2ClosedShift hq E).toLinearMap ⟨hC.injective,hs⟩
  have hbound (f : HillL2) : ‖e.symm f‖≤K*‖f‖ := by
    have hh := hb (e.symm f)
    have he : hillL2ClosedShift hq E (e.symm f)=f := e.apply_symm_apply f
    rwa [he] at hh
  let J : HillL2 →L[ℝ] hillL2ClosedGraph q hq := e.symm.toLinearMap.mkContinuous K hbound
  let B : HillL2 →L[ℝ] HillL2 :=
    (ContinuousLinearMap.fst ℝ HillL2 HillL2).comp ((hillL2ClosedGraph q hq).subtypeL.comp J)
  refine ⟨B,?_,?_⟩
  · intro f
    have h := (e.symm f).property
    have he : (e.symm f).val.2-E • (e.symm f).val.1=f := e.apply_symm_apply f
    have he' : f+E • (e.symm f).val.1=(e.symm f).val.2 := by
      calc
        f+E • (e.symm f).val.1 = ((e.symm f).val.2-E • (e.symm f).val.1)+E • (e.symm f).val.1 := congrArg (fun x => x+E • (e.symm f).val.1) he.symm
        _ = _ := sub_add_cancel _ _
    change ((e.symm f).val.1,f+E • (e.symm f).val.1) ∈ hillL2ClosedGraph q hq
    rw [he']
    exact h
  · intro p hp
    let r : hillL2ClosedGraph q hq := ⟨p,hp⟩
    have he : e.symm (p.2-E • p.1)=r := e.symm_apply_apply r
    change (e.symm (p.2-E • p.1)).val.1=p.1
    rw [he]

theorem hill_real_resolvent_iff_gap {q : ℝ → ℝ} {L E : ℝ}
    (F : HillFrame q E) (hq : Continuous q) (hp : Function.Periodic q L) (hL : 0<L) :
    HillRealResolvent hq E ↔ 4<(F.y L+F.r L)^2 := by
  constructor
  · intro hr
    exact (hill_l2_closed_coercive_iff_gap F hq hp hL).1 (hill_real_resolvent_coercive hq E hr)
  · intro hg
    exact hill_real_resolvent_of_coercive_onto hq E
      ((hill_l2_closed_coercive_iff_gap F hq hp hL).2 hg)
      (hill_gap_closed_shift_surjective F hq hp hL hg)

theorem hill_real_spectrum_iff_band {q : ℝ → ℝ} {E L : ℝ}
    (F : HillFrame q E) (hq : Continuous q) (hp : Function.Periodic q L) (hL : 0<L) :
    E ∈ hillRealSpectrum hq ↔ HillBlochBand q L E := by
  change (¬ HillRealResolvent hq E) ↔ _
  rw [hill_real_resolvent_iff_gap F hq hp hL,hill_bloch_band_iff F hp,not_lt]

theorem hill_real_spectrum_eq_discriminant {q : ℝ → ℝ} {L : ℝ}
    (hq : Continuous q) (hp : Function.Periodic q L) (hL : 0<L) :
    hillRealSpectrum hq={E | ((hillPeriodicFrame q E L hL.ne' hq hp).y L+
      (hillPeriodicFrame q E L hL.ne' hq hp).r L)^2≤4} := by
  ext E
  rw [hill_real_spectrum_iff_band (hillPeriodicFrame q E L hL.ne' hq hp) hq hp hL]
  exact hill_bloch_band_iff (hillPeriodicFrame q E L hL.ne' hq hp) hp

theorem hill_covariance_forces_real_spectral_halfline (q : ℝ → ℝ) (L : ℝ) (hL : 0<L)
    (hq : Continuous q) (hp : Function.Periodic q L)
    (hcov : ∀ᵐ E ∂(volume : Measure ℝ), 0<E →
      ∃ u v w, QuantumCovariance ((hillPeriodicFrame q E L hL.ne' hq hp).y L)
        ((hillPeriodicFrame q E L hL.ne' hq hp).z L) ((hillPeriodicFrame q E L hL.ne' hq hp).p L)
        ((hillPeriodicFrame q E L hL.ne' hq hp).r L) u v w) :
    Ici (0:ℝ) ⊆ hillRealSpectrum hq := by
  have hb := hill_periodic_nonnegative_discriminant q L hL.ne' hq hp hcov
  rw [hill_real_spectrum_eq_discriminant hq hp hL]
  intro E hE
  exact hb E hE

/-! S024. Exact mixed-energy transfer identities and the algebraic
nondegeneracy of the discriminant derivative at a Jordan edge. The limit
of the mixed-energy integrals and the inverse finite-gap theorem are
not assumed or declared proved here. -/

theorem hill_mixed_wronskian_deriv {q y p z r : ℝ → ℝ} {E B : ℝ}
    (hy : HillSolution q E y p) (hz : HillSolution q B z r) (t : ℝ) :
    HasDerivAt (fun s => y s*r s-p s*z s) ((E-B)*(y t*z t)) t := by
  exact (((hy.1 t).mul (hz.2 t)).sub ((hy.2 t).mul (hz.1 t))).congr_deriv (by ring)

theorem hill_mixed_wronskian_integral {q y p z r : ℝ → ℝ} {E B : ℝ}
    (hy : HillSolution q E y p) (hz : HillSolution q B z r) (a b : ℝ) :
    y b*r b-p b*z b-(y a*r a-p a*z a)=(E-B)*(∫ t in a..b,y t*z t) := by
  have hc : Continuous (fun t => y t*z t) :=
    (continuous_iff_continuousAt.mpr (fun t => (hy.1 t).continuousAt)).mul
      (continuous_iff_continuousAt.mpr (fun t => (hz.1 t).continuousAt))
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=b)
    (fun t _ => hill_mixed_wronskian_deriv hy hz t) ((continuous_const.mul hc).intervalIntegrable a b)
  rw [intervalIntegral.integral_const_mul] at hh
  exact hh.symm

theorem hill_mixed_frame_transfer {q : ℝ → ℝ} {E B : ℝ}
    (F : HillFrame q E) (G : HillFrame q B) (L : ℝ) :
    F.r L*G.y L-F.z L*G.p L=1+(B-E)*(∫ t in 0..L,F.z t*G.y t) ∧
    F.y L*G.p L-F.p L*G.y L=-(B-E)*(∫ t in 0..L,F.y t*G.y t) ∧
    F.r L*G.z L-F.z L*G.r L=(B-E)*(∫ t in 0..L,F.z t*G.z t) ∧
    F.y L*G.r L-F.p L*G.z L=1-(B-E)*(∫ t in 0..L,F.y t*G.z t) := by
  have h1 := hill_mixed_wronskian_integral F.second G.first 0 L
  have h2 := hill_mixed_wronskian_integral F.first G.first 0 L
  have h3 := hill_mixed_wronskian_integral F.second G.second 0 L
  have h4 := hill_mixed_wronskian_integral F.first G.second 0 L
  rw [F.z0,F.r0,G.y0,G.p0] at h1
  rw [F.y0,F.p0,G.y0,G.p0] at h2
  rw [F.z0,F.r0,G.z0,G.r0] at h3
  rw [F.y0,F.p0,G.z0,G.r0] at h4
  exact ⟨by linear_combination -h1,by linear_combination h2,
    by linear_combination -h3,by linear_combination h4⟩

theorem hill_mixed_trace_difference {q : ℝ → ℝ} {E B : ℝ}
    (F : HillFrame q E) (G : HillFrame q B) (L : ℝ) :
    G.y L+G.r L-(F.y L+F.r L)=(B-E)*
      (F.y L*(∫ t in 0..L,F.z t*G.y t)-F.z L*(∫ t in 0..L,F.y t*G.y t)+
       F.p L*(∫ t in 0..L,F.z t*G.z t)-F.r L*(∫ t in 0..L,F.y t*G.z t)) := by
  obtain ⟨h1,h2,h3,h4⟩ := hill_mixed_frame_transfer F G L
  linear_combination F.y L*h1+F.z L*h2+F.p L*h3+F.r L*h4-
    (G.y L+G.r L)*(hill_frame_det F L)

/-- At a nonscalar parabolic matrix, contraction with a positive Gram
matrix cannot vanish. This is the algebraic Jordan-edge obstruction. -/
theorem hill_jordan_trace_coefficient_ne {a b c d X Y Z : ℝ}
    (hd : a*d-b*c=1) (ht : (a+d)^2=4) (hX : 0<X) (hG : 0<X*Z-Y^2)
    (hs : b≠0 ∨ c≠0) : (a-d)*Y-b*X+c*Z≠0 := by
  intro hT
  have hedge : (a-d)^2+4*b*c=0 := by linear_combination ht-4*hd
  have hzero : ((a-d)*X+2*c*Y)^2+4*c^2*(X*Z-Y^2)=0 := by
    linear_combination X^2*hedge+4*c*X*hT
  have hc : c=0 := by
    by_contra hn
    have hh : 0<4*c^2*(X*Z-Y^2) := mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hn)) hG
    nlinarith only [hzero,hh,sq_nonneg ((a-d)*X+2*c*Y)]
  have had : a=d := by
    rw [hc] at hedge
    nlinarith only [hedge,sq_nonneg (a-d)]
  have hb : b=0 := by
    rw [hc,had] at hT
    have hh : b*X=0 := by linarith
    exact (mul_eq_zero.mp hh).resolve_right hX.ne'
  exact hs.elim (fun h => h hb) (fun h => h hc)

/-- A differentiable discriminant bounded by 2 in absolute value on a
neighborhood of a band edge has vanishing derivative there. -/
theorem hill_interior_edge_derivative_zero {D : ℝ → ℝ} {E v : ℝ}
    (hD : HasDerivAt D v E) (he : D E^2=4)
    (hb : ∀ᶠ x in 𝓝 E, D x^2≤4) : v=0 := by
  have hs : HasDerivAt (fun x => D x^2) (2*D E*v) E := by
    exact (hD.pow 2).congr_deriv (by ring)
  have hm : IsLocalMax (fun x => D x^2) E := by
    filter_upwards [hb] with x hx
    rwa [he]
  have hz : 2*D E*v=0 := by rw [← hs.deriv,hm.deriv_eq_zero]
  have hne : D E≠0 := by intro h; rw [h] at he; norm_num at he
  exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num) hne)

end SAP
#print axioms SAP.hill_core_continuous
#print axioms SAP.hill_smooth_compact_core
#print axioms SAP.hill_l2_graph_exact
#print axioms SAP.hill_l2_graph_vertical
#print axioms SAP.hill_l2_core_map_graph
#print axioms SAP.hill_l2_core_dense
#print axioms SAP.hill_l2_core_domain_dense
#print axioms SAP.hill_l2_inner_representatives
#print axioms SAP.hill_l2_core_pair_symmetry
#print axioms SAP.hill_l2_graph_le_closed
#print axioms SAP.hill_l2_closed_graph_isClosed
#print axioms SAP.hill_l2_closed_pair_symmetry
#print axioms SAP.hill_l2_closed_graph_vertical
#print axioms SAP.hill_l2_closed_map_graph
#print axioms SAP.hill_l2_closed_map_isClosed
#print axioms SAP.hill_l2_core_closable
#print axioms SAP.hill_l2_closed_is_closure
#print axioms SAP.hill_l2_closed_domain_dense
#print axioms SAP.hill_l2_closed_map_symmetric
#print axioms SAP.hill_l2_shifted_norm
#print axioms SAP.hill_l2_core_coercivity_iff
#print axioms SAP.hill_l2_closed_coercivity_iff
#print axioms SAP.hill_l2_closed_coercive_iff_gap
#print axioms SAP.hill_l2_closed_shift_bound
#print axioms SAP.hill_l2_closed_shift_antilipschitz
#print axioms SAP.hill_l2_closed_shift_closed_range
#print axioms SAP.hill_source_integral_zero
#print axioms SAP.hill_source_tail_coefficients
#print axioms SAP.hill_exponential_tail_square_integrable
#print axioms SAP.hill_gap_forced_l2_jet
#print axioms SAP.hill_forced_cutoff_jet
#print axioms SAP.hill_forced_cutoff_core
#print axioms SAP.hill_forced_cutoff_error
#print axioms SAP.hill_cutoff_uniform_error_bound
#print axioms SAP.hill_forced_error_square
#print axioms SAP.hill_l2_source_error_norm
#print axioms SAP.hill_gap_source_approximation
#print axioms SAP.hill_gap_closed_shift_dense
#print axioms SAP.hill_gap_closed_shift_surjective
#print axioms SAP.hill_l2_core_lower_bound
#print axioms SAP.hill_l2_core_below_coercive
#print axioms SAP.hill_l2_gap_below_bound
#print axioms SAP.hill_l2_closed_selfadjoint_of_onto
#print axioms SAP.hill_l2_closed_selfadjoint
#print axioms SAP.hill_real_resolvent_coercive
#print axioms SAP.hill_real_resolvent_of_coercive_onto
#print axioms SAP.hill_real_resolvent_iff_gap
#print axioms SAP.hill_real_spectrum_iff_band
#print axioms SAP.hill_real_spectrum_eq_discriminant
#print axioms SAP.hill_covariance_forces_real_spectral_halfline
#print axioms SAP.hill_mixed_wronskian_deriv
#print axioms SAP.hill_mixed_wronskian_integral
#print axioms SAP.hill_mixed_frame_transfer
#print axioms SAP.hill_mixed_trace_difference
#print axioms SAP.hill_jordan_trace_coefficient_ne
#print axioms SAP.hill_interior_edge_derivative_zero
