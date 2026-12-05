module
public import SAPHillResolvent
public import Mathlib.MeasureTheory.Function.L2Space
@[expose] public section
open Set Filter MeasureTheory
open scoped Topology MeasureTheory
namespace SAP

/-! S014: concrete compactly supported C² core of the real differential
expression. This is a function-space core, not yet an L² graph closure. -/

def HillCore (u : ℝ → ℝ) : Prop :=
  ∃ v w : ℝ → ℝ, HillJet2 u v w ∧
    ∃ R : ℝ, 0 < R ∧ ∀ t, R ≤ |t| → u t = 0 ∧ v t = 0 ∧ w t = 0

theorem hill_core_zero : HillCore (fun _ => 0) := by
  refine ⟨fun _ => 0, fun _ => 0, ⟨fun t => hasDerivAt_const t (0:ℝ),
    fun t => hasDerivAt_const t (0:ℝ), continuous_const⟩, 1, by norm_num, ?_⟩
  intro t ht
  exact ⟨rfl,rfl,rfl⟩

theorem hill_core_add {u f : ℝ → ℝ} (hu : HillCore u) (hf : HillCore f) :
    HillCore (u + f) := by
  obtain ⟨v,w,hu,R,hR,hcut⟩ := hu
  obtain ⟨g,j,hf,S,hS,hcut'⟩ := hf
  refine ⟨v+g,w+j,⟨fun t => (hu.1 t).add (hf.1 t),
    fun t => (hu.2.1 t).add (hf.2.1 t),hu.2.2.add hf.2.2⟩,
    max R S,hR.trans_le (le_max_left _ _),?_⟩
  intro t ht
  obtain ⟨h1,h2,h3⟩ := hcut t ((le_max_left _ _).trans ht)
  obtain ⟨h4,h5,h6⟩ := hcut' t ((le_max_right _ _).trans ht)
  simp [Pi.add_apply,h1,h2,h3,h4,h5,h6]

theorem hill_core_smul {u : ℝ → ℝ} (hu : HillCore u) (c : ℝ) :
    HillCore (c • u) := by
  obtain ⟨v,w,hu,R,hR,hcut⟩ := hu
  refine ⟨c • v,c • w,⟨?_,?_,?_⟩,R,hR,?_⟩
  · intro t
    change HasDerivAt (fun x : ℝ => c * u x) (c * v t) t
    exact (hu.1 t).const_mul c
  · intro t
    change HasDerivAt (fun x : ℝ => c * v x) (c * w t) t
    exact (hu.2.1 t).const_mul c
  · change Continuous (fun x : ℝ => c * w x)
    exact continuous_const.mul hu.2.2
  · intro t ht
    obtain ⟨h1,h2,h3⟩ := hcut t ht
    simp [Pi.smul_apply,h1,h2,h3]

def hillCoreSubmodule : Submodule ℝ (ℝ → ℝ) where
  carrier := {u | HillCore u}
  zero_mem' := hill_core_zero
  add_mem' := hill_core_add
  smul_mem' c _ h := hill_core_smul h c

theorem hill_core_image {u : ℝ → ℝ} (hu : HillCore u) {q : ℝ → ℝ}
    (hq : Continuous q) : Continuous (hillDifferential q u) ∧
      ∃ R : ℝ, 0 < R ∧ ∀ t, R ≤ |t| → hillDifferential q u t = 0 := by
  obtain ⟨v,w,h,R,hR,hcut⟩ := hu
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun t => (h.1 t).continuousAt
  have he : hillDifferential q u = fun t => -w t-q t*u t := funext (hill_jet2_expression h q)
  rw [he]
  refine ⟨h.2.2.neg.sub (hq.mul hc),R,hR,?_⟩
  intro t ht
  obtain ⟨h1,_,h3⟩ := hcut t ht
  simp [h1,h3]

theorem hill_core_differential_add {u f : ℝ → ℝ} (hu : HillCore u)
    (hf : HillCore f) (q : ℝ → ℝ) :
    hillDifferential q (u+f) = hillDifferential q u+hillDifferential q f := by
  obtain ⟨v,w,hu,_⟩ := hu
  obtain ⟨g,j,hf,_⟩ := hf
  have hh : HillJet2 (u+f) (v+g) (w+j) :=
    ⟨fun t => (hu.1 t).add (hf.1 t),fun t => (hu.2.1 t).add (hf.2.1 t),hu.2.2.add hf.2.2⟩
  funext t
  rw [hill_jet2_expression hh q t]
  change -(w t+j t)-q t*(u t+f t)=hillDifferential q u t+hillDifferential q f t
  rw [hill_jet2_expression hu q t,hill_jet2_expression hf q t]
  ring

theorem hill_core_differential_smul {u : ℝ → ℝ} (hu : HillCore u) (q : ℝ → ℝ) (c : ℝ) :
    hillDifferential q (c • u) = c • hillDifferential q u := by
  obtain ⟨v,w,hu,_⟩ := hu
  have hh : HillJet2 (c • u) (c • v) (c • w) := by
    refine ⟨?_,?_,?_⟩
    · intro t
      change HasDerivAt (fun x : ℝ => c * u x) (c * v t) t
      exact (hu.1 t).const_mul c
    · intro t
      change HasDerivAt (fun x : ℝ => c * v x) (c * w t) t
      exact (hu.2.1 t).const_mul c
    · change Continuous (fun x : ℝ => c * w x)
      exact continuous_const.mul hu.2.2
  funext t
  rw [hill_jet2_expression hh q t]
  change -(c*w t)-q t*(c*u t)=c*hillDifferential q u t
  rw [hill_jet2_expression hu q t]
  ring

noncomputable def hillCoreOperator (q : ℝ → ℝ) : hillCoreSubmodule →ₗ[ℝ] (ℝ → ℝ) where
  toFun u := hillDifferential q u.val
  map_add' u f := hill_core_differential_add u.property f.property q
  map_smul' c u := hill_core_differential_smul u.property q c

theorem hill_core_full_symmetry {u f : ℝ → ℝ} (hu : HillCore u) (hf : HillCore f)
    {q : ℝ → ℝ} (hq : Continuous q) :
    (∫ t, u t*hillDifferential q f t-hillDifferential q u t*f t)=0 := by
  obtain ⟨v,w,hu,R,hR,hcut⟩ := hu
  obtain ⟨g,j,hf,S,hS,hcut'⟩ := hf
  let T := max R S
  have hT : 0 < T := hR.trans_le (le_max_left _ _)
  have hz (t : ℝ) (ht : T ≤ |t|) : u t=0 ∧ f t=0 :=
    ⟨(hcut t ((le_max_left _ _).trans ht)).1,(hcut' t ((le_max_right _ _).trans ht)).1⟩
  have hleft := hz (-2*T) (by rw [abs_of_nonpos (by linarith : -2*T≤0)]; linarith)
  have hright := hz (2*T) (by rw [abs_of_nonneg (by linarith : 0≤2*T)]; linarith)
  rw [← hill_weyl_whole_integral _ hT (fun t ht => by
    obtain ⟨h1,h2⟩ := hz t (by linarith)
    simp [h1,h2])]
  exact hill_form_symmetric hu hf hq _ _ hleft.1 hright.1 hleft.2 hright.2

/-- Compact support and continuity imply actual full-line integrability. -/
theorem hill_core_support_integrable {f : ℝ → ℝ} (hf : Continuous f)
    {R : ℝ} (hcut : ∀ t, R ≤ |t| → f t=0) : Integrable f := by
  have hi : IntegrableOn f (Icc (-R) R) := hf.continuousOn.integrableOn_compact isCompact_Icc
  have hz : IntegrableOn f (Icc (-R) R)ᶜ := by
    have h0 : Integrable (fun _ : ℝ => (0 : ℝ)) (volume.restrict (Icc (-R) R)ᶜ) := by simp
    apply h0.congr
    apply (ae_restrict_iff' measurableSet_Icc.compl).2
    exact Eventually.of_forall fun t ht => by
      symm
      apply hcut
      by_contra! h
      exact ht ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2.le⟩
  have hh := hi.union hz
  rw [union_compl_self,integrableOn_univ] at hh
  exact hh

theorem hill_core_square_integrable {u : ℝ → ℝ} (hu : HillCore u)
    {q : ℝ → ℝ} (hq : Continuous q) :
    Integrable (fun t => u t^2) ∧ Integrable (fun t => (hillDifferential q u t)^2) := by
  obtain ⟨hc,S,hS,hc0⟩ := hill_core_image hu hq
  obtain ⟨v,w,h,R,hR,hcut⟩ := hu
  have hu' : Continuous u := continuous_iff_continuousAt.mpr fun t => (h.1 t).continuousAt
  exact ⟨hill_core_support_integrable (hu'.pow 2) (R := R) (fun t ht => by simp [(hcut t ht).1]),
    hill_core_support_integrable (hc.pow 2) (R := S) (fun t ht => by simp [hc0 t ht])⟩

theorem hill_core_full_lower {u : ℝ → ℝ} (hu : HillCore u)
    {q : ℝ → ℝ} (hq : Continuous q) {Q : ℝ} (hQ : ∀ t, q t ≤ Q) :
    -Q*(∫ t, u t^2) ≤ ∫ t, u t*hillDifferential q u t := by
  obtain ⟨v,w,h,R,hR,hcut⟩ := hu
  have ha : u (-2*R)=0 := (hcut _ (by rw [abs_of_nonpos (by linarith : -2*R≤0)]; linarith)).1
  have hb : u (2*R)=0 := (hcut _ (by rw [abs_of_nonneg (by linarith : 0≤2*R)]; linarith)).1
  have hh := hill_energy_form_lower h hq (by linarith : -2*R≤2*R) ha hb hQ
  rw [hill_weyl_whole_integral _ hR (fun t ht => by simp [(hcut t (by linarith)).1]),
    hill_weyl_whole_integral _ hR (fun t ht => by simp [(hcut t (by linarith)).1]),integral_const_mul] at hh
  exact hh

/-- Real L² membership of the core and its actual differential image. -/
theorem hill_core_memLp {u : ℝ → ℝ} (hu : HillCore u) {q : ℝ → ℝ}
    (hq : Continuous q) : MemLp u 2 volume ∧ MemLp (hillDifferential q u) 2 volume := by
  obtain ⟨h1,h2⟩ := hill_core_square_integrable hu hq
  have hc : Continuous (hillDifferential q u) := (hill_core_image hu hq).1
  obtain ⟨v,w,h,_⟩ := hu
  have hu' : Continuous u := continuous_iff_continuousAt.mpr fun t => (h.1 t).continuousAt
  exact ⟨(memLp_two_iff_integrable_sq hu'.aestronglyMeasurable).mpr h1,
    (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr h2⟩

noncomputable abbrev HillL2 := Lp ℝ 2 (volume : Measure ℝ)

/-- No two distinct continuous functions represent the same L² element. -/
theorem hill_continuous_ae_unique {u f : ℝ → ℝ} (hu : Continuous u) (hf : Continuous f)
    (h : u =ᵐ[(volume : Measure ℝ)] f) : u=f := by
  funext t
  by_contra ht
  let U : Set ℝ := {s | u s ≠ f s}
  have ho : IsOpen U := isOpen_ne_fun hu hf
  have hn : U.Nonempty := ⟨t,ht⟩
  have hz : (volume : Measure ℝ) U = 0 := MeasureTheory.ae_iff.mp h
  exact spectral_volume_open_nonzero U ho hn hz

noncomputable def hillCoreL2Graph (q : ℝ → ℝ) (hq : Continuous q) : Set (HillL2 × HillL2) :=
  {p | ∃ u : ℝ → ℝ, ∃ hu : HillCore u,
    p.1=(hill_core_memLp hu hq).1.toLp u ∧
    p.2=(hill_core_memLp hu hq).2.toLp (hillDifferential q u)}

theorem hill_core_l2_graph_single {q : ℝ → ℝ} (hq : Continuous q) {x y z : HillL2}
    (hy : (x,y) ∈ hillCoreL2Graph q hq) (hz : (x,z) ∈ hillCoreL2Graph q hq) : y=z := by
  obtain ⟨u,hu,h1,h2⟩ := hy
  obtain ⟨f,hf,h3,h4⟩ := hz
  have hsame := h1.symm.trans h3
  have hae := ((hill_core_memLp hu hq).1.toLp_eq_toLp_iff (hill_core_memLp hf hq).1).mp hsame
  have huc : Continuous u := by
    obtain ⟨v,w,h,_⟩ := hu
    exact continuous_iff_continuousAt.mpr fun t => (h.1 t).continuousAt
  have hfc : Continuous f := by
    obtain ⟨v,w,h,_⟩ := hf
    exact continuous_iff_continuousAt.mpr fun t => (h.1 t).continuousAt
  have he := hill_continuous_ae_unique huc hfc hae
  subst f
  exact h2.trans h4.symm

/-- The actual real L² norm on representatives agrees with the integrated square. -/
theorem hill_l2_norm_square {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖^2 = ∫ t, f t^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with t ht
  rw [Real.inner_apply,ht,pow_two]

end SAP
#print axioms SAP.hill_core_zero
#print axioms SAP.hill_core_add
#print axioms SAP.hill_core_smul
#print axioms SAP.hill_core_image
#print axioms SAP.hill_core_differential_add
#print axioms SAP.hill_core_differential_smul
#print axioms SAP.hill_core_full_symmetry

#print axioms SAP.hill_core_support_integrable
#print axioms SAP.hill_core_square_integrable
#print axioms SAP.hill_core_full_lower

#print axioms SAP.hill_core_memLp
#print axioms SAP.hill_continuous_ae_unique
#print axioms SAP.hill_core_l2_graph_single
#print axioms SAP.hill_l2_norm_square
