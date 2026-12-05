module
public import SAPHillSpectralClosure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.DiscreteSubset
@[expose] public section
open Set Filter MeasureTheory
open scoped Topology MeasureTheory
namespace SAP

/-! S025: positive definite Gram matrix of the normalized fundamental frame. -/
noncomputable def hillGramX {q : ℝ → ℝ} {E : ℝ} (F : HillFrame q E) (L : ℝ) : ℝ :=
  ∫ t in 0..L, F.y t ^ 2
noncomputable def hillGramY {q : ℝ → ℝ} {E : ℝ} (F : HillFrame q E) (L : ℝ) : ℝ :=
  ∫ t in 0..L, F.y t * F.z t
noncomputable def hillGramZ {q : ℝ → ℝ} {E : ℝ} (F : HillFrame q E) (L : ℝ) : ℝ :=
  ∫ t in 0..L, F.z t ^ 2

theorem hill_frame_positions_continuous {q : ℝ → ℝ} {E : ℝ} (F : HillFrame q E) :
    Continuous F.y ∧ Continuous F.z :=
  ⟨continuous_iff_continuousAt.mpr (fun t => (F.first.1 t).continuousAt),
   continuous_iff_continuousAt.mpr (fun t => (F.second.1 t).continuousAt)⟩

theorem hill_gram_quadratic_integral {q : ℝ → ℝ} {E L : ℝ} (F : HillFrame q E) (A B : ℝ) :
    (∫ t in 0..L, (A * F.y t + B * F.z t)^2) =
      A^2 * hillGramX F L + 2*A*B*hillGramY F L + B^2*hillGramZ F L := by
  obtain ⟨hy,hz⟩ := hill_frame_positions_continuous F
  -- Use explicitly typed integrability facts for the three terms.
  have ha : IntervalIntegrable (fun t => A^2 * F.y t^2) volume 0 L :=
    (continuous_const.mul (hy.pow 2)).intervalIntegrable _ _
  have hb : IntervalIntegrable (fun t => (2*A*B)*(F.y t*F.z t)) volume 0 L :=
    (continuous_const.mul (hy.mul hz)).intervalIntegrable _ _
  have hc : IntervalIntegrable (fun t => B^2 * F.z t^2) volume 0 L :=
    (continuous_const.mul (hz.pow 2)).intervalIntegrable _ _
  calc
    (∫ t in 0..L, (A * F.y t + B * F.z t)^2) =
        ∫ t in 0..L, A^2*F.y t^2+(2*A*B)*(F.y t*F.z t)+B^2*F.z t^2 := by
          apply intervalIntegral.integral_congr
          intro t _
          ring
    _ = _ := by
      rw [intervalIntegral.integral_add (ha.add hb) hc, intervalIntegral.integral_add ha hb]
      simp only [intervalIntegral.integral_const_mul, hillGramX, hillGramY, hillGramZ]

theorem hill_gram_quadratic_pos {q : ℝ → ℝ} {E L : ℝ} (F : HillFrame q E)
    (hL : 0 < L) (A B : ℝ) (hn : A ≠ 0 ∨ B ≠ 0) :
    0 < A^2*hillGramX F L+2*A*B*hillGramY F L+B^2*hillGramZ F L := by
  rw [← hill_gram_quadratic_integral F A B]
  obtain ⟨hy,hz⟩ := hill_frame_positions_continuous F
  let f : ℝ → ℝ := fun t => A*F.y t+B*F.z t
  have hf : Continuous f := (continuous_const.mul hy).add (continuous_const.mul hz)
  apply intervalIntegral.integral_pos hL (hf.pow 2).continuousOn
  · intro t _
    exact sq_nonneg (f t)
  · by_contra! h
    have hz0 : ∀ t ∈ Icc (0:ℝ) L, f t = 0 := by
      intro t ht
      have hh := h t ht
      change f t ^ 2 ≤ 0 at hh
      nlinarith [sq_nonneg (f t)]
    have hA : A = 0 := by
      have hh := hz0 0 ⟨le_rfl,hL.le⟩
      simpa [f,F.y0,F.z0] using hh
    have hd : HasDerivAt f B 0 := by
      have hh := (hill_linear_solution F.first F.second A B).1 0
      simpa [f,F.p0,F.r0] using hh
    have hzero : HasDerivWithinAt f 0 (Icc (0:ℝ) L) 0 := by
      apply (hasDerivAt_const (x := (0:ℝ)) (c := (0:ℝ))).hasDerivWithinAt.congr
      · intro t ht
        exact hz0 t ht
      · exact hz0 0 ⟨le_rfl,hL.le⟩
    have hu : UniqueDiffWithinAt ℝ (Icc (0:ℝ) L) 0 :=
      uniqueDiffOn_Icc hL 0 ⟨le_rfl,hL.le⟩
    have hB : B = 0 := (hd.hasDerivWithinAt.derivWithin hu).symm.trans (hzero.derivWithin hu)
    exact hn.elim (fun hh => hh hA) (fun hh => hh hB)

theorem hill_gram_positive {q : ℝ → ℝ} {E L : ℝ} (F : HillFrame q E) (hL : 0<L) :
    0 < hillGramX F L ∧ 0 < hillGramX F L * hillGramZ F L - hillGramY F L ^ 2 := by
  have hx : 0 < hillGramX F L := by
    simpa using hill_gram_quadratic_pos F hL 1 0 (Or.inl (by norm_num))
  refine ⟨hx,?_⟩
  have hh := hill_gram_quadratic_pos F hL (-hillGramY F L) (hillGramX F L) (Or.inr hx.ne')
  have he : (-hillGramY F L)^2*hillGramX F L +
      2*(-hillGramY F L)*hillGramX F L*hillGramY F L+
      hillGramX F L^2*hillGramZ F L =
      hillGramX F L*(hillGramX F L*hillGramZ F L-hillGramY F L^2) := by ring
  rw [he] at hh
  exact pos_of_mul_pos_right hh hx.le

/-! S026: actual parameter derivative, not an assumed differentiability condition. -/
noncomputable def hillEnergyFrame (q : ℝ → ℝ) (L : ℝ) (hL : 0<L)
    (hq : Continuous q) (hp : Function.Periodic q L) (E : ℝ) : HillFrame q E :=
  hillPeriodicFrame q E L hL.ne' hq hp

noncomputable def hillEnergyTrace (q : ℝ → ℝ) (L : ℝ) (hL : 0<L)
    (hq : Continuous q) (hp : Function.Periodic q L) (E : ℝ) : ℝ :=
  (hillEnergyFrame q L hL hq hp E).y L+(hillEnergyFrame q L hL hq hp E).r L

noncomputable def hillTraceCoefficient {q : ℝ → ℝ} {E B : ℝ}
    (F : HillFrame q E) (G : HillFrame q B) (L : ℝ) : ℝ :=
  F.y L*(∫ t in 0..L,F.z t*G.y t)-F.z L*(∫ t in 0..L,F.y t*G.y t)+
  F.p L*(∫ t in 0..L,F.z t*G.z t)-F.r L*(∫ t in 0..L,F.y t*G.z t)

theorem hill_mixed_integral_continuous {f : ℝ → ℝ} {g : ℝ → ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous (Function.uncurry g)) (L : ℝ) :
    Continuous (fun E => ∫ t in 0..L, f t*g E t) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) _ 0 L
  exact (hf.comp continuous_snd).mul hg

theorem hill_trace_coefficient_continuous {q : ℝ → ℝ} {E L : ℝ}
    (F : HillFrame q E) (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) :
    Continuous (fun B => hillTraceCoefficient F (hillEnergyFrame q L hL hq hp B) L) := by
  obtain ⟨hy,hz⟩ := hill_frame_positions_continuous F
  obtain ⟨hy',_,hz',_⟩ := hill_periodic_family_joint q L hL.ne' hq hp
  have hyj : Continuous (Function.uncurry (fun B t => (hillEnergyFrame q L hL hq hp B).y t)) := hy'
  have hzj : Continuous (Function.uncurry (fun B t => (hillEnergyFrame q L hL hq hp B).z t)) := hz'
  unfold hillTraceCoefficient
  exact (((continuous_const.mul (hill_mixed_integral_continuous hz hyj L)).sub
    (continuous_const.mul (hill_mixed_integral_continuous hy hyj L))).add
    (continuous_const.mul (hill_mixed_integral_continuous hz hzj L))).sub
    (continuous_const.mul (hill_mixed_integral_continuous hy hzj L))

theorem hill_trace_coefficient_diagonal {q : ℝ → ℝ} {E : ℝ} (F : HillFrame q E) (L : ℝ) :
    hillTraceCoefficient F F L = (F.y L-F.r L)*hillGramY F L-
      F.z L*hillGramX F L+F.p L*hillGramZ F L := by
  unfold hillTraceCoefficient hillGramX hillGramY hillGramZ
  have h1 : (∫ t in 0..L,F.z t*F.y t) = ∫ t in 0..L,F.y t*F.z t := by
    apply intervalIntegral.integral_congr
    intro t _
    ring
  simp only [pow_two]
  rw [h1]
  ring

theorem hill_energy_trace_hasDerivAt (q : ℝ → ℝ) (L : ℝ) (hL : 0<L)
    (hq : Continuous q) (hp : Function.Periodic q L) (E : ℝ) :
    HasDerivAt (hillEnergyTrace q L hL hq hp)
      (hillTraceCoefficient (hillEnergyFrame q L hL hq hp E) (hillEnergyFrame q L hL hq hp E) L) E := by
  let F := hillEnergyFrame q L hL hq hp E
  let D := hillEnergyTrace q L hL hq hp
  let C := fun B => hillTraceCoefficient F (hillEnergyFrame q L hL hq hp B) L
  have hc : Continuous C := hill_trace_coefficient_continuous F hL hq hp
  apply hasDerivAt_iff_tendsto_slope.mpr
  have ht : Tendsto C (𝓝[≠] E) (𝓝 (C E)) := hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with B hB
  have hn : B ≠ E := hB
  have he : D B-D E=(B-E)*C B := hill_mixed_trace_difference F (hillEnergyFrame q L hL hq hp B) L
  change C B = slope D E B
  rw [slope_fun_def_field]
  change C B = (D B - D E) / (B - E)
  rw [he]
  field_simp [sub_ne_zero.mpr hn]

/-! S027: interior resonance exclusion and pointwise covariance existence. -/
theorem hill_energy_jordan_derivative_ne {q : ℝ → ℝ} {L E : ℝ} (hL : 0<L)
    (hq : Continuous q) (hp : Function.Periodic q L)
    (he : (hillEnergyTrace q L hL hq hp E)^2=4)
    (hs : (hillEnergyFrame q L hL hq hp E).z L≠0 ∨ (hillEnergyFrame q L hL hq hp E).p L≠0) :
    deriv (hillEnergyTrace q L hL hq hp) E≠0 := by
  let F := hillEnergyFrame q L hL hq hp E
  rw [(hill_energy_trace_hasDerivAt q L hL hq hp E).deriv,hill_trace_coefficient_diagonal]
  exact hill_jordan_trace_coefficient_ne (hill_frame_det F L) he
    (hill_gram_positive F hL).1 (hill_gram_positive F hL).2 hs

theorem hill_interior_resonance_scalar {q : ℝ → ℝ} {L E : ℝ} (hL : 0<L)
    (hq : Continuous q) (hp : Function.Periodic q L)
    (he : (hillEnergyTrace q L hL hq hp E)^2=4)
    (hb : ∀ᶠ x in 𝓝 E, (hillEnergyTrace q L hL hq hp x)^2≤4) :
    let F := hillEnergyFrame q L hL hq hp E
    (F.y L=1 ∧ F.z L=0 ∧ F.p L=0 ∧ F.r L=1) ∨
    (F.y L= -1 ∧ F.z L=0 ∧ F.p L=0 ∧ F.r L= -1) := by
  let F := hillEnergyFrame q L hL hq hp E
  have hd := hill_energy_trace_hasDerivAt q L hL hq hp E
  have hzero := hill_interior_edge_derivative_zero hd he hb
  have hz : F.z L=0 ∧ F.p L=0 := by
    by_contra hn
    have hj : F.z L ≠ 0 ∨ F.p L ≠ 0 := by
      by_cases hz : F.z L = 0
      · exact Or.inr (fun hp0 => hn ⟨hz,hp0⟩)
      · exact Or.inl hz
    exact hill_energy_jordan_derivative_ne hL hq hp he hj (hd.deriv.trans hzero)
  have hdet := hill_frame_det F L
  change (F.y L+F.r L)^2=4 at he
  rw [hz.1,hz.2] at hdet
  have ha : F.y L=F.r L := by nlinarith [sq_nonneg (F.y L-F.r L)]
  have hsq : F.y L^2=1 := by rw [← ha] at hdet; nlinarith
  have hh : (F.y L-1)*(F.y L+1)=0 := by nlinarith
  rcases mul_eq_zero.mp hh with h | h
  · have h1 : F.y L=1 := by linarith
    exact Or.inl ⟨h1,hz.1,hz.2,ha.symm.trans h1⟩
  · have h1 : F.y L= -1 := by linarith
    exact Or.inr ⟨h1,hz.1,hz.2,ha.symm.trans h1⟩

theorem hill_gapless_positive_covariance {q : ℝ → ℝ} {L : ℝ} (hL : 0<L)
    (hq : Continuous q) (hp : Function.Periodic q L)
    (hb : ∀ E, 0≤E → (hillEnergyTrace q L hL hq hp E)^2≤4)
    (E : ℝ) (hE : 0<E) :
    let F := hillEnergyFrame q L hL hq hp E
    ∃ u v w, QuantumCovariance (F.y L) (F.z L) (F.p L) (F.r L) u v w := by
  let F := hillEnergyFrame q L hL hq hp E
  apply (hill_monodromy_covariance_iff F L).2
  rcases lt_or_eq_of_le (hb E hE.le) with ht | he
  · exact Or.inl ht
  · apply Or.inr
    apply hill_interior_resonance_scalar hL hq hp he
    filter_upwards [Ioi_mem_nhds hE] with x hx
    exact hb x (le_of_lt hx)

theorem hill_real_halfline_pointwise_covariance {q : ℝ → ℝ} {L : ℝ} (hL : 0<L)
    (hq : Continuous q) (hp : Function.Periodic q L)
    (hb : Ici (0:ℝ) ⊆ hillRealSpectrum hq) (E : ℝ) (hE : 0<E) :
    let F := hillEnergyFrame q L hL hq hp E
    ∃ u v w, QuantumCovariance (F.y L) (F.z L) (F.p L) (F.r L) u v w := by
  apply hill_gapless_positive_covariance hL hq hp _ E hE
  intro B hB
  have hh := hb hB
  rw [hill_real_spectrum_eq_discriminant hq hp hL] at hh
  exact hh

/-! S028: complexification in real/imaginary coordinates. The product
Hilbert graph is concrete. Identification with complex Lp and its adjoint
is a separate obligation. -/
def HillComplexGraphPair {q : ℝ → ℝ} (hq : Continuous q)
    (x y : HillL2 × HillL2) : Prop :=
  (x.1,y.1) ∈ hillL2ClosedGraph q hq ∧ (x.2,y.2) ∈ hillL2ClosedGraph q hq

noncomputable def hillComplexRotate (x : HillL2 × HillL2) : HillL2 × HillL2 := (-x.2,x.1)

theorem hill_complex_pair_rotate {q : ℝ → ℝ} (hq : Continuous q)
    {x y : HillL2 × HillL2} (h : HillComplexGraphPair hq x y) :
    HillComplexGraphPair hq (hillComplexRotate x) (hillComplexRotate y) := by
  exact ⟨(hillL2ClosedGraph q hq).neg_mem h.2,h.1⟩

theorem hill_complex_pair_add {q : ℝ → ℝ} (hq : Continuous q)
    {x y u v : HillL2 × HillL2} (h : HillComplexGraphPair hq x y)
    (g : HillComplexGraphPair hq u v) : HillComplexGraphPair hq (x+u) (y+v) := by
  exact ⟨(hillL2ClosedGraph q hq).add_mem h.1 g.1,(hillL2ClosedGraph q hq).add_mem h.2 g.2⟩

theorem hill_complex_pair_single {q : ℝ → ℝ} (hq : Continuous q)
    {x y z : HillL2 × HillL2} (h : HillComplexGraphPair hq x y)
    (g : HillComplexGraphPair hq x z) : y=z := by
  have h1 := (hillL2ClosedGraph q hq).sub_mem h.1 g.1
  have h2 := (hillL2ClosedGraph q hq).sub_mem h.2 g.2
  have ha := hill_l2_closed_graph_vertical q hq ((x.1,y.1)-(x.1,z.1)) h1 (by simp)
  have hb := hill_l2_closed_graph_vertical q hq ((x.2,y.2)-(x.2,z.2)) h2 (by simp)
  exact Prod.ext (sub_eq_zero.mp ha) (sub_eq_zero.mp hb)

theorem hill_complex_pair_real_shift_onto {q : ℝ → ℝ} (hq : Continuous q) {E : ℝ}
    (hr : HillRealResolvent hq E) (f : HillL2 × HillL2) :
    ∃ x, HillComplexGraphPair hq x (f+E • x) := by
  obtain ⟨B,hB,_⟩ := hr
  exact ⟨(B f.1,B f.2),hB f.1,hB f.2⟩

theorem hill_complex_pair_real_shift_unique {q : ℝ → ℝ} (hq : Continuous q) {E : ℝ}
    (hr : HillRealResolvent hq E) {f x : HillL2 × HillL2}
    (h : HillComplexGraphPair hq x (f+E • x)) :
    ∃ B : HillL2 →L[ℝ] HillL2, x=(B f.1,B f.2) := by
  obtain ⟨B,_,hB⟩ := hr
  refine ⟨B,Prod.ext ?_ ?_⟩
  · have hh := hB (x.1,f.1+E • x.1) h.1
    change B (f.1+E • x.1-E • x.1)=x.1 at hh
    rw [add_sub_cancel_right] at hh
    exact hh.symm
  · have hh := hB (x.2,f.2+E • x.2) h.2
    change B (f.2+E • x.2-E • x.2)=x.2 at hh
    rw [add_sub_cancel_right] at hh
    exact hh.symm

/-! S029: spectral confinement and algebraic KdV identities. No inverse
finite-gap theorem or polynomial existence is postulated. -/
theorem hill_negative_gap_confinement {q : ℝ → ℝ} {L : ℝ} (hL : 0<L)
    (hq : Continuous q) (hp : Function.Periodic q L)
    (hb : Ici (0:ℝ) ⊆ hillRealSpectrum hq) :
    ∃ Q : ℝ, 0≤Q ∧ hillRealSpectrum hq ⊆ Ioi (-Q-1) ∧
      {E | E ∉ hillRealSpectrum hq ∧ -Q-1<E} ⊆ Ioo (-Q-1) 0 := by
  obtain ⟨Q,hQ,hbound⟩ := hill_periodic_potential_bound q L hL.ne' hq hp
  refine ⟨Q,hQ,?_,?_⟩
  · intro E hE
    by_contra hn
    have hn' : E ≤ -Q-1 := le_of_not_gt hn
    let F := hillEnergyFrame q L hL hq hp E
    have hg := hill_l2_gap_below_bound F hq hp hL (fun t => (le_abs_self _).trans (hbound t))
      (show E+Q≤ -1 by linarith)
    exact hE ((hill_real_resolvent_iff_gap F hq hp hL).2 hg)
  · intro E hE
    refine ⟨hE.2,?_⟩
    by_contra! hn
    exact hE.1 (hb hn)

/-- The squared-eigenfunction equation implies the spectral polynomial
first integral. This is an identity for actual differentiable jets. -/
theorem hill_squared_eigenfunction_invariant_deriv {q dq F G H J : ℝ → ℝ} {E : ℝ}
    (hq : ∀ t, HasDerivAt q (dq t) t)
    (hF : ∀ t, HasDerivAt F (G t) t) (hG : ∀ t, HasDerivAt G (H t) t)
    (hH : ∀ t, HasDerivAt H (J t) t)
    (he : ∀ t, J t+4*(E+q t)*G t+2*dq t*F t=0) (t : ℝ) :
    HasDerivAt (fun s => (E+q s)*F s^2+F s*H s/2-G s^2/4) 0 t := by
  have hd := ((((hasDerivAt_const (x := t) (c := E)).add (hq t)).mul ((hF t).pow 2)).add
    (((hF t).mul (hH t)).div_const 2)).sub (((hG t).pow 2).div_const 4)
  apply hd.congr_deriv
  change (0 + dq t) * F t ^ 2 + (E + q t) * ((2:ℝ) * F t ^ (2 - 1) * G t) +
      (G t * H t + F t * J t) / 2 - (2:ℝ) * G t ^ (2 - 1) * H t / 4 = 0
  linear_combination F t / 2 * he t

theorem hill_squared_eigenfunction_invariant {q dq F G H J : ℝ → ℝ} {E : ℝ}
    (hq : ∀ t, HasDerivAt q (dq t) t)
    (hF : ∀ t, HasDerivAt F (G t) t) (hG : ∀ t, HasDerivAt G (H t) t)
    (hH : ∀ t, HasDerivAt H (J t) t)
    (he : ∀ t, J t+4*(E+q t)*G t+2*dq t*F t=0) (a b : ℝ) :
    (E+q a)*F a^2+F a*H a/2-G a^2/4 = (E+q b)*F b^2+F b*H b/2-G b^2/4 := by
  have hd := hill_squared_eigenfunction_invariant_deriv hq hF hG hH he
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) a b

/-- Degree-one polynomial solution forces the first stationary KdV
relation, in the sign convention H = -d² - q. -/
theorem hill_degree_one_kdv {q dq dddq : ℝ} {c : ℝ}
    (h : ∀ E : ℝ, -dddq/2+4*(E+q)*(-dq/2)+2*dq*(E+c-q/2)=0) :
    dddq+6*q*dq-4*c*dq=0 := by
  have hh := h 0
  linear_combination -2*hh

/-! S030: exact scalar-edge cancellation and isolation of all trace edges. -/
noncomputable def hillMixedGram {q : ℝ → ℝ} {E B : ℝ}
    (F : HillFrame q E) (G : HillFrame q B) (L : ℝ) : ℝ :=
  (∫ t in 0..L, F.y t*G.y t)*(∫ t in 0..L, F.z t*G.z t)-
  (∫ t in 0..L, F.z t*G.y t)*(∫ t in 0..L, F.y t*G.z t)

theorem hill_mixed_gram_diagonal {q : ℝ → ℝ} {E L : ℝ} (F : HillFrame q E) :
    hillMixedGram F F L = hillGramX F L*hillGramZ F L-hillGramY F L^2 := by
  unfold hillMixedGram hillGramX hillGramY hillGramZ
  have h : (∫ t in 0..L,F.z t*F.y t) = ∫ t in 0..L,F.y t*F.z t := by
    apply intervalIntegral.integral_congr
    intro t _
    ring
  simp only [pow_two]
  rw [h]

theorem hill_mixed_gram_continuous {q : ℝ → ℝ} {E L : ℝ}
    (F : HillFrame q E) (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) :
    Continuous (fun B => hillMixedGram F (hillEnergyFrame q L hL hq hp B) L) := by
  obtain ⟨hy,hz⟩ := hill_frame_positions_continuous F
  obtain ⟨hy',_,hz',_⟩ := hill_periodic_family_joint q L hL.ne' hq hp
  have hyj : Continuous (Function.uncurry (fun B t => (hillEnergyFrame q L hL hq hp B).y t)) := hy'
  have hzj : Continuous (Function.uncurry (fun B t => (hillEnergyFrame q L hL hq hp B).z t)) := hz'
  unfold hillMixedGram
  exact ((hill_mixed_integral_continuous hy hyj L).mul (hill_mixed_integral_continuous hz hzj L)).sub
    ((hill_mixed_integral_continuous hz hyj L).mul (hill_mixed_integral_continuous hy hzj L))

theorem hill_scalar_edge_transfer {q : ℝ → ℝ} {E B L s : ℝ}
    (F : HillFrame q E) (G : HillFrame q B)
    (ha : F.y L=s) (hb : F.z L=0) (hc : F.p L=0) (hd : F.r L=s) :
    s*G.y L=1+(B-E)*(∫ t in 0..L,F.z t*G.y t) ∧
    s*G.p L=-(B-E)*(∫ t in 0..L,F.y t*G.y t) ∧
    s*G.z L=(B-E)*(∫ t in 0..L,F.z t*G.z t) ∧
    s*G.r L=1-(B-E)*(∫ t in 0..L,F.y t*G.z t) := by
  have h := hill_mixed_frame_transfer F G L
  rw [ha,hb,hc,hd] at h
  simpa using h

theorem hill_scalar_edge_trace_exact {q : ℝ → ℝ} {E B L s : ℝ}
    (F : HillFrame q E) (G : HillFrame q B) (hs : s^2=1)
    (ha : F.y L=s) (hb : F.z L=0) (hc : F.p L=0) (hd : F.r L=s) :
    2-s*(G.y L+G.r L)=(B-E)^2*hillMixedGram F G L := by
  obtain ⟨h1,h2,h3,h4⟩ := hill_scalar_edge_transfer F G ha hb hc hd
  unfold hillMixedGram
  have hdet := hill_frame_det G L
  have hh : (s*G.y L-1)*(s*G.r L-1)-(s*G.z L)*(s*G.p L)=
      (B-E)^2*((∫ t in 0..L,F.y t*G.y t)*(∫ t in 0..L,F.z t*G.z t)-
       (∫ t in 0..L,F.z t*G.y t)*(∫ t in 0..L,F.y t*G.z t)) := by
    have hx : s*G.y L-1=(B-E)*(∫ t in 0..L,F.z t*G.y t) := by linarith
    have hy : s*G.r L-1=-(B-E)*(∫ t in 0..L,F.y t*G.z t) := by linarith
    rw [hx,hy,h2,h3]
    ring
  linear_combination hh-s^2*hdet-hs

theorem hill_scalar_edge_punctured_elliptic {q : ℝ → ℝ} {E L s : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hs : s^2=1)
    (ha : (hillEnergyFrame q L hL hq hp E).y L=s)
    (hb : (hillEnergyFrame q L hL hq hp E).z L=0)
    (hc : (hillEnergyFrame q L hL hq hp E).p L=0)
    (hd : (hillEnergyFrame q L hL hq hp E).r L=s) :
    ∀ᶠ B in 𝓝[≠] E, (hillEnergyTrace q L hL hq hp B)^2<4 := by
  let F := hillEnergyFrame q L hL hq hp E
  let K := fun B => hillMixedGram F (hillEnergyFrame q L hL hq hp B) L
  have hk : Continuous K := hill_mixed_gram_continuous F hL hq hp
  have hk0 : 0<K E := by
    change 0<hillMixedGram F F L
    rw [hill_mixed_gram_diagonal]
    exact (hill_gram_positive F hL).2
  have hpos : ∀ᶠ B in 𝓝 E, 0<K B := hk.continuousAt (Ioi_mem_nhds hk0)
  have hsmall : ∀ᶠ B in 𝓝 E, (B-E)^2*K B<4 := by
    have hcont : Continuous (fun B => (B-E)^2*K B) := ((continuous_id.sub continuous_const).pow 2).mul hk
    have h0 : (E-E)^2*K E < (4:ℝ) := by norm_num
    exact hcont.continuousAt (Iio_mem_nhds h0)
  filter_upwards [hpos.filter_mono nhdsWithin_le_nhds,hsmall.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with B hB hsmallB hn
  have hne : B≠E := hn
  have h := hill_scalar_edge_trace_exact F (hillEnergyFrame q L hL hq hp B) hs ha hb hc hd
  change 2-s*hillEnergyTrace q L hL hq hp B=(B-E)^2*K B at h
  have hpositive := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) hB
  have hlow : -2<s*hillEnergyTrace q L hL hq hp B := by linarith
  have hhigh : s*hillEnergyTrace q L hL hq hp B<2 := by linarith
  have hsq : (s*hillEnergyTrace q L hL hq hp B)^2<4 := by nlinarith [mul_pos (sub_pos.mpr hhigh) (by linarith : 0<s*hillEnergyTrace q L hL hq hp B+2)]
  rw [mul_pow,hs,one_mul] at hsq
  exact hsq

theorem hill_energy_trace_continuous {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) :
    Continuous (hillEnergyTrace q L hL hq hp) :=
  continuous_iff_continuousAt.mpr (fun E => (hill_energy_trace_hasDerivAt q L hL hq hp E).continuousAt)

theorem hill_trace_edge_isolated {q : ℝ → ℝ} {E L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (he : (hillEnergyTrace q L hL hq hp E)^2=4) :
    ∀ᶠ B in 𝓝[≠] E, (hillEnergyTrace q L hL hq hp B)^2≠4 := by
  let F := hillEnergyFrame q L hL hq hp E
  let D := hillEnergyTrace q L hL hq hp
  by_cases hj : F.z L≠0 ∨ F.p L≠0
  · let C := fun B => hillTraceCoefficient F (hillEnergyFrame q L hL hq hp B) L
    have hc : Continuous C := hill_trace_coefficient_continuous F hL hq hp
    have h0 : C E≠0 := by
      change hillTraceCoefficient F F L≠0
      rw [hill_trace_coefficient_diagonal]
      exact hill_jordan_trace_coefficient_ne (hill_frame_det F L) he (hill_gram_positive F hL).1 (hill_gram_positive F hL).2 hj
    have hn : ∀ᶠ B in 𝓝 E, C B≠0 := hc.continuousAt (isOpen_ne.mem_nhds h0)
    have hD : Continuous D := hill_energy_trace_continuous hL hq hp
    have hE : D E+D E≠0 := by intro h; change D E^2=4 at he; nlinarith
    have hsum : ∀ᶠ B in 𝓝 E, D B+D E≠0 := (hD.add continuous_const).continuousAt (isOpen_ne.mem_nhds hE)
    filter_upwards [hn.filter_mono nhdsWithin_le_nhds,hsum.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with B hB hS hne
    have hne' : B≠E := hne
    have hdiff : D B-D E=(B-E)*C B := hill_mixed_trace_difference F (hillEnergyFrame q L hL hq hp B) L
    have hdiffne : D B-D E≠0 := by rw [hdiff]; exact mul_ne_zero (sub_ne_zero.mpr hne') hB
    intro hbad
    change D B^2=4 at hbad
    change D E^2=4 at he
    have hz : (D B-D E)*(D B+D E)=0 := by nlinarith
    exact (mul_ne_zero hdiffne hS) hz
  · have hj' : F.z L = 0 ∧ F.p L = 0 :=
      ⟨Classical.byContradiction (fun h => hj (Or.inl h)),
       Classical.byContradiction (fun h => hj (Or.inr h))⟩
    have hdet := hill_frame_det F L
    change (F.y L+F.r L)^2=4 at he
    rw [hj'.1,hj'.2] at hdet
    have ha : F.y L=F.r L := by nlinarith [sq_nonneg (F.y L-F.r L)]
    have hs : F.y L^2=1 := by rw [← ha] at hdet; nlinarith
    exact (hill_scalar_edge_punctured_elliptic hL hq hp hs rfl hj'.1 hj'.2 ha.symm).mono (fun _ h => ne_of_lt h)

/-! S031: finitely many band-edge energies on each compact interval. -/
theorem hill_trace_edges_finite {q : ℝ → ℝ} {L A B : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) :
    {E ∈ Icc A B | (hillEnergyTrace q L hL hq hp E)^2=4}.Finite := by
  let D := hillEnergyTrace q L hL hq hp
  let K := Icc A B
  let S := {E : ℝ | D E^2≠4}
  have hs : S ∈ Filter.codiscreteWithin K := by
    apply codiscreteWithin_iff_locallyFiniteComplementWithin.mpr
    intro z _
    by_cases hz : D z^2=4
    · have hi := hill_trace_edge_isolated hL hq hp hz
      have hmem : S ∈ 𝓝[≠] z := hi
      obtain ⟨U,hU,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hmem
      refine ⟨U,hU,(Set.finite_singleton z).subset ?_⟩
      intro x hx
      by_contra hne
      exact hx.2.2 (hsub ⟨hx.1,hne⟩)
    · have hcont : Continuous (fun x => D x^2) := (hill_energy_trace_continuous hL hq hp).pow 2
      have hS : S ∈ 𝓝 z := hcont.continuousAt (isOpen_ne.mem_nhds hz)
      refine ⟨S,hS,Set.finite_empty.subset ?_⟩
      intro x hx
      exact (hx.2.2 hx.1).elim
  have hfin := (isCompact_Icc : IsCompact K).finite_sdiff_of_mem_codiscreteWithin hs
  convert hfin using 1
  ext x
  simp [S,D]

theorem hill_gapless_finite_negative_edges {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hb : Ici (0:ℝ) ⊆ hillRealSpectrum hq) :
    ∃ Q : ℝ, 0≤Q ∧ {E ∈ Icc (-Q-1) 0 | (hillEnergyTrace q L hL hq hp E)^2=4}.Finite ∧
      {E | E ∉ hillRealSpectrum hq ∧ -Q-1<E} ⊆ Ioo (-Q-1) 0 := by
  obtain ⟨Q,hQ,_,hg⟩ := hill_negative_gap_confinement hL hq hp hb
  exact ⟨Q,hQ,hill_trace_edges_finite hL hq hp,hg⟩

/-! S032: continuous desingularized covariance coordinates at scalar edges.
The common factor B-E is removed before division. -/
noncomputable def hillResonantCovariance (X Y Z : ℝ) : ℝ × ℝ × ℝ :=
  (Z/(2*Real.sqrt (X*Z-Y^2)), -Y/(2*Real.sqrt (X*Z-Y^2)), X/(2*Real.sqrt (X*Z-Y^2)))

theorem hill_resonant_covariance_pure {X Y Z : ℝ} (hx : 0<X) (hg : 0<X*Z-Y^2) :
    let C := hillResonantCovariance X Y Z
    PositiveForm C.1 C.2.1 C.2.2 ∧ C.1*C.2.2-C.2.1^2=1/4 := by
  have hz : 0<Z := by
    have h : 0<X*Z := by nlinarith [sq_nonneg Y]
    exact pos_of_mul_pos_right h hx.le
  have hs := Real.sqrt_pos.2 hg
  have hs2 := Real.sq_sqrt hg.le
  have hd : Z/(2*Real.sqrt (X*Z-Y^2))*(X/(2*Real.sqrt (X*Z-Y^2)))-
      (-Y/(2*Real.sqrt (X*Z-Y^2)))^2=1/4 := by
    generalize Real.sqrt (X*Z-Y^2) = R at hs hs2 ⊢
    field_simp [hs.ne']
    nlinarith
  change PositiveForm (Z/(2*Real.sqrt (X*Z-Y^2))) (-Y/(2*Real.sqrt (X*Z-Y^2)))
    (X/(2*Real.sqrt (X*Z-Y^2))) ∧ _
  exact ⟨⟨div_pos hz (by positivity),by rw [hd]; norm_num⟩,hd⟩

theorem hill_gram_resonant_covariance {q : ℝ → ℝ} {E L : ℝ} (F : HillFrame q E) (hL : 0<L)
    (hs : (F.y L=1 ∧ F.z L=0 ∧ F.p L=0 ∧ F.r L=1) ∨
      (F.y L= -1 ∧ F.z L=0 ∧ F.p L=0 ∧ F.r L= -1)) :
    let C := hillResonantCovariance (hillGramX F L) (hillGramY F L) (hillGramZ F L)
    QuantumCovariance (F.y L) (F.z L) (F.p L) (F.r L) C.1 C.2.1 C.2.2 := by
  let C := hillResonantCovariance (hillGramX F L) (hillGramY F L) (hillGramZ F L)
  obtain ⟨hpos,hdet⟩ := hill_resonant_covariance_pure (hill_gram_positive F hL).1 (hill_gram_positive F hL).2
  refine ⟨hpos,?_,le_of_eq hdet.symm⟩
  rcases hs with h | h
  · rw [h.1,h.2.1,h.2.2.1,h.2.2.2]
    exact identity_invariant _ _ _
  · rw [h.1,h.2.1,h.2.2.1,h.2.2.2]
    exact minus_identity_invariant _ _ _

/-! S033: actual squared solutions and spectral invariant, not an assumed
third-order equation. -/
theorem hill_squared_solution_jets {q dq y p : ℝ → ℝ} {E : ℝ}
    (hq : ∀ t, HasDerivAt q (dq t) t) (hy : HillSolution q E y p) (t : ℝ) :
    HasDerivAt (fun s => y s^2) (2*y t*p t) t ∧
    HasDerivAt (fun s => 2*y s*p s) (2*p t^2-2*(E+q t)*y t^2) t ∧
    HasDerivAt (fun s => 2*p s^2-2*(E+q s)*y s^2)
      (-8*(E+q t)*y t*p t-2*dq t*y t^2) t := by
  refine ⟨((hy.1 t).pow 2).congr_deriv (by ring),?_,?_⟩
  · exact (((hasDerivAt_const (x:=t) (c:=(2:ℝ))).mul (hy.1 t)).mul (hy.2 t)).congr_deriv (by
      simp only [Pi.mul_apply]
      ring)
  · exact (((hasDerivAt_const (x:=t) (c:=(2:ℝ))).mul ((hy.2 t).pow 2)).sub
      ((((hasDerivAt_const (x:=t) (c:=(2:ℝ))).mul ((hasDerivAt_const (x:=t) (c:=E)).add (hq t))).mul ((hy.1 t).pow 2)))).congr_deriv (by
        simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
        ring)

theorem hill_squared_solution_zero_invariant (E q y p : ℝ) :
    (E+q)*(y^2)^2+y^2*(2*p^2-2*(E+q)*y^2)/2-(2*y*p)^2/4=0 := by ring

theorem hill_product_solution_invariant (E q y p z r : ℝ) :
    (E+q)*(y*z)^2+(y*z)*(2*p*r-2*(E+q)*y*z)/2-(p*z+y*r)^2/4=
      -(y*r-p*z)^2/4 := by ring

theorem hill_quadratic_solution_invariant (E q y p z r A B C : ℝ) :
    let F := A*y^2+2*B*y*z+C*z^2
    let G := 2*A*y*p+2*B*(p*z+y*r)+2*C*z*r
    let H := 2*(A*p^2+2*B*p*r+C*r^2)-2*(E+q)*F
    (E+q)*F^2+F*H/2-G^2/4=(A*C-B^2)*(y*r-p*z)^2 := by
  dsimp
  ring

/-! S034: closed complex-coordinate graph and Hermitian adjoint equations. -/
noncomputable def hillComplexInner (x y : HillL2 × HillL2) : ℂ :=
  ⟨inner ℝ x.1 y.1+inner ℝ x.2 y.2, inner ℝ x.1 y.2-inner ℝ x.2 y.1⟩

theorem hill_complex_graph_closed {q : ℝ → ℝ} (hq : Continuous q) :
    IsClosed {p : (HillL2 × HillL2) × (HillL2 × HillL2) | HillComplexGraphPair hq p.1 p.2} := by
  exact ((hill_l2_closed_graph_isClosed q hq).preimage (continuous_fst.fst.prodMk continuous_snd.fst)).inter
    ((hill_l2_closed_graph_isClosed q hq).preimage (continuous_fst.snd.prodMk continuous_snd.snd))

theorem hill_complex_hermitian_symmetry {q : ℝ → ℝ} (hq : Continuous q)
    {x y u v : HillL2 × HillL2} (h : HillComplexGraphPair hq x y) (g : HillComplexGraphPair hq u v) :
    hillComplexInner x v=hillComplexInner y u := by
  apply Complex.ext
  · change inner ℝ x.1 v.1+inner ℝ x.2 v.2=inner ℝ y.1 u.1+inner ℝ y.2 u.2
    rw [hill_l2_closed_pair_symmetry hq h.1 g.1,hill_l2_closed_pair_symmetry hq h.2 g.2]
  · change inner ℝ x.1 v.2-inner ℝ x.2 v.1=inner ℝ y.1 u.2-inner ℝ y.2 u.1
    rw [hill_l2_closed_pair_symmetry hq h.1 g.2,hill_l2_closed_pair_symmetry hq h.2 g.1]

theorem hill_complex_graph_smul {q : ℝ → ℝ} (hq : Continuous q) (c : ℝ)
    {x y : HillL2 × HillL2} (h : HillComplexGraphPair hq x y) :
    HillComplexGraphPair hq (c • x) (c • y) := by
  exact ⟨(hillL2ClosedGraph q hq).smul_mem c h.1,(hillL2ClosedGraph q hq).smul_mem c h.2⟩

noncomputable def hillComplexScalar (c : ℂ) (x : HillL2 × HillL2) : HillL2 × HillL2 :=
  c.re • x+c.im • hillComplexRotate x

theorem hill_complex_graph_complex_scalar {q : ℝ → ℝ} (hq : Continuous q) (c : ℂ)
    {x y : HillL2 × HillL2} (h : HillComplexGraphPair hq x y) :
    HillComplexGraphPair hq (hillComplexScalar c x) (hillComplexScalar c y) :=
  hill_complex_pair_add hq (hill_complex_graph_smul hq c.re h)
    (hill_complex_graph_smul hq c.im (hill_complex_pair_rotate hq h))

end SAP

#print axioms SAP.hill_frame_positions_continuous
#print axioms SAP.hill_gram_quadratic_integral
#print axioms SAP.hill_gram_quadratic_pos
#print axioms SAP.hill_gram_positive
#print axioms SAP.hill_mixed_integral_continuous
#print axioms SAP.hill_trace_coefficient_continuous
#print axioms SAP.hill_trace_coefficient_diagonal
#print axioms SAP.hill_energy_trace_hasDerivAt
#print axioms SAP.hill_energy_jordan_derivative_ne
#print axioms SAP.hill_interior_resonance_scalar
#print axioms SAP.hill_gapless_positive_covariance
#print axioms SAP.hill_real_halfline_pointwise_covariance
#print axioms SAP.hill_complex_pair_rotate
#print axioms SAP.hill_complex_pair_add
#print axioms SAP.hill_complex_pair_single
#print axioms SAP.hill_complex_pair_real_shift_onto
#print axioms SAP.hill_complex_pair_real_shift_unique
#print axioms SAP.hill_negative_gap_confinement
#print axioms SAP.hill_squared_eigenfunction_invariant_deriv
#print axioms SAP.hill_squared_eigenfunction_invariant
#print axioms SAP.hill_degree_one_kdv

#print axioms SAP.hill_mixed_gram_diagonal
#print axioms SAP.hill_mixed_gram_continuous
#print axioms SAP.hill_scalar_edge_transfer
#print axioms SAP.hill_scalar_edge_trace_exact
#print axioms SAP.hill_scalar_edge_punctured_elliptic
#print axioms SAP.hill_energy_trace_continuous
#print axioms SAP.hill_trace_edge_isolated
#print axioms SAP.hill_trace_edges_finite
#print axioms SAP.hill_gapless_finite_negative_edges
#print axioms SAP.hill_resonant_covariance_pure
#print axioms SAP.hill_gram_resonant_covariance
#print axioms SAP.hill_squared_solution_jets
#print axioms SAP.hill_squared_solution_zero_invariant
#print axioms SAP.hill_product_solution_invariant
#print axioms SAP.hill_quadratic_solution_invariant
#print axioms SAP.hill_complex_graph_closed
#print axioms SAP.hill_complex_hermitian_symmetry
#print axioms SAP.hill_complex_graph_smul
#print axioms SAP.hill_complex_graph_complex_scalar
