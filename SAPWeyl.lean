module
public import SAPHillOperator
@[expose] public section
open Set Filter MeasureTheory
open scoped Topology MeasureTheory
namespace SAP

/-! S009: scaled compact cutoffs and quantitative integrated residuals.
The integrals are ordinary interval integrals, not a declaration of the
spectrum of an unbounded operator. -/
noncomputable def hillWeylBump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
noncomputable def hillWeylCut (R t : ℝ) : ℝ := hillWeylBump (t/R)
noncomputable def hillWeylD (R t : ℝ) : ℝ := deriv (hillWeylBump : ℝ → ℝ) (t/R)/R
noncomputable def hillWeylDD (R t : ℝ) : ℝ := deriv (deriv (hillWeylBump : ℝ → ℝ)) (t/R)/R^2

theorem hill_weyl_cut_one {R t : ℝ} (hR : 0<R) (ht : |t|≤R) : hillWeylCut R t=1 := by
  apply hillWeylBump.one_of_mem_closedBall
  change dist (t/R) 0 ≤ 1
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hR]
  exact (div_le_iff₀ hR).mpr (by simpa using ht)

theorem hill_weyl_cut_zero {R t : ℝ} (hR : 0<R) (ht : 2*R≤|t|) : hillWeylCut R t=0 := by
  apply hillWeylBump.zero_of_le_dist
  change 2 ≤ dist (t/R) 0
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hR]
  exact (le_div_iff₀ hR).mpr ht

theorem hill_weyl_bump_deriv_regular : ContDiff ℝ 1 (deriv (hillWeylBump : ℝ → ℝ)) := by
  exact (show ContDiff ℝ (1+1) (hillWeylBump : ℝ → ℝ) from hillWeylBump.contDiff).deriv'

theorem hill_weyl_cut_deriv (R t : ℝ) : HasDerivAt (hillWeylCut R) (hillWeylD R t) t := by
  have hb : Differentiable ℝ (hillWeylBump : ℝ → ℝ) :=
    (show ContDiff ℝ 1 (hillWeylBump : ℝ → ℝ) from hillWeylBump.contDiff).differentiable (by norm_num)
  change HasDerivAt (fun x : ℝ => hillWeylBump (x/R))
    (deriv (hillWeylBump : ℝ → ℝ) (t/R)/R) t
  simpa only [Function.comp_def,div_eq_mul_inv,one_mul] using
    ((hb (t/R)).hasDerivAt.comp t ((hasDerivAt_id t).div_const R))

theorem hill_weyl_cut_second (R t : ℝ) : HasDerivAt (hillWeylD R) (hillWeylDD R t) t := by
  have hb := hill_weyl_bump_deriv_regular.differentiable (by norm_num)
  have hh := ((hb (t/R)).hasDerivAt.comp t ((hasDerivAt_id t).div_const R)).div_const R
  apply hh.congr_deriv
  simp [hillWeylDD,div_eq_mul_inv,pow_two,mul_assoc]

theorem hill_weyl_derivative_bounds : ∃ A B : ℝ, 0≤A ∧ 0≤B ∧
    ∀ R t : ℝ, 0<R → |t|≤2*R →
      (hillWeylD R t)^2≤A/R^2 ∧ (hillWeylDD R t)^2≤B/R^4 := by
  have h1 := hill_weyl_bump_deriv_regular.continuous
  have h2 := (hill_weyl_bump_deriv_regular.deriv' : ContDiff ℝ 0 (deriv (deriv (hillWeylBump : ℝ → ℝ)))).continuous
  obtain ⟨A,hA⟩ := isCompact_Icc.bddAbove_image (K := Icc (-2:ℝ) 2) (h1.pow 2).continuousOn
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image (K := Icc (-2:ℝ) 2) (h2.pow 2).continuousOn
  refine ⟨max A 0,max B 0,le_max_right _ _,le_max_right _ _,?_⟩
  intro R t hR ht
  have hx : t/R ∈ Icc (-2:ℝ) 2 := by
    obtain ⟨hl,hu⟩ := abs_le.mp ht
    exact ⟨(le_div_iff₀ hR).mpr (by linarith), (div_le_iff₀ hR).mpr hu⟩
  have ha : (deriv (hillWeylBump : ℝ → ℝ) (t/R))^2 ≤ max A 0 :=
    (hA ⟨t/R,hx,rfl⟩).trans (le_max_left _ _)
  have hb : (deriv (deriv (hillWeylBump : ℝ → ℝ)) (t/R))^2 ≤ max B 0 :=
    (hB ⟨t/R,hx,rfl⟩).trans (le_max_left _ _)
  constructor
  · unfold hillWeylD
    rw [div_pow]
    exact div_le_div_of_nonneg_right ha (sq_nonneg R)
  · unfold hillWeylDD
    rw [div_pow,show (R^2)^2=R^4 by ring]
    exact div_le_div_of_nonneg_right hb (by positivity)

/-- Both components share one cutoff. -/
noncomputable def hillWeylMass (R : ℝ) (u : ℝ → ℂ) (t : ℝ) : ℝ :=
  (hillWeylCut R t)^2*hillCellDensity u t
noncomputable def hillWeylResidual (R : ℝ) (u v : ℝ → ℂ) (t : ℝ) : ℝ :=
  (-hillWeylDD R t*(u t).re-2*hillWeylD R t*(v t).re)^2+
  (-hillWeylDD R t*(u t).im-2*hillWeylD R t*(v t).im)^2

theorem hill_weyl_residual_exact {q : ℝ → ℝ} {E : ℝ} {u v : ℝ → ℂ}
    (h : HillComplexSolution q E u v) (R t : ℝ) :
    hillWeylResidual R u v t =
      (hillDifferential q (fun s => hillWeylCut R s*(u s).re) t-E*(hillWeylCut R t*(u t).re))^2+
      (hillDifferential q (fun s => hillWeylCut R s*(u s).im) t-E*(hillWeylCut R t*(u t).im))^2 := by
  unfold hillWeylResidual
  rw [hill_cutoff_residual h.1 (hill_weyl_cut_deriv R) (hill_weyl_cut_second R),
      hill_cutoff_residual h.2 (hill_weyl_cut_deriv R) (hill_weyl_cut_second R)]

theorem hill_weyl_residual_bound (R t Q A B : ℝ) (u v : ℝ → ℂ)
    (hQ : hillCauchyNormSq u v t≤Q) (hA : (hillWeylD R t)^2≤A)
    (hB : (hillWeylDD R t)^2≤B) : hillWeylResidual R u v t≤(2*B+8*A)*Q := by
  let Qr := (u t).re^2+(v t).re^2
  let Qi := (u t).im^2+(v t).im^2
  have hr := hill_cutoff_residual_bound (u t).re (v t).re (hillWeylD R t) (hillWeylDD R t) Qr A B (by rfl) hA hB
  have hi := hill_cutoff_residual_bound (u t).im (v t).im (hillWeylD R t) (hillWeylDD R t) Qi A B (by rfl) hA hB
  have hAB : 0≤2*B+8*A := by linarith [(sq_nonneg (hillWeylD R t)).trans hA,(sq_nonneg (hillWeylDD R t)).trans hB]
  have hsum : Qr+Qi≤Q := by unfold Qr Qi; unfold hillCauchyNormSq at hQ; linarith
  unfold hillWeylResidual
  calc
    _ ≤ (2*B+8*A)*Qr+(2*B+8*A)*Qi := add_le_add hr hi
    _ = (2*B+8*A)*(Qr+Qi) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum hAB

theorem hill_weyl_mass_lower {q : ℝ → ℝ} {E R : ℝ} {u v : ℝ → ℂ}
    (h : HillComplexSolution q E u v) (hR : 0<R) :
    hillCellPrimitive (hillCellDensity u) R ≤ ∫ t in (-2*R)..(2*R), hillWeylMass R u t := by
  have hc : Continuous (hillWeylCut R) := continuous_iff_continuousAt.mpr fun t => (hill_weyl_cut_deriv R t).continuousAt
  have hm : Continuous (hillWeylMass R u) := (hc.pow 2).mul (hill_cell_density_continuous h)
  have hn : ∀ t, 0≤hillWeylMass R u t := fun t => mul_nonneg (sq_nonneg _) (hill_cell_density_nonnegative u t)
  have he : (∫ t in (0:ℝ)..R, hillWeylMass R u t)=hillCellPrimitive (hillCellDensity u) R := by
    unfold hillCellPrimitive
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hR.le] at ht
    unfold hillWeylMass
    rw [hill_weyl_cut_one hR (abs_le.mpr ⟨by linarith [ht.1],ht.2⟩)]
    ring
  rw [← he]
  exact intervalIntegral.integral_mono_interval (by linarith) hR.le (by linarith)
    (Eventually.of_forall hn) (hm.intervalIntegrable _ _)

theorem hill_weyl_residual_integral {q : ℝ → ℝ} {E R Q A B : ℝ} {u v : ℝ → ℂ}
    (h : HillComplexSolution q E u v) (hR : 0<R)
    (hQ : ∀ t, hillCauchyNormSq u v t≤Q)
    (hb : ∀ t, |t|≤2*R → (hillWeylD R t)^2≤A/R^2 ∧ (hillWeylDD R t)^2≤B/R^4) :
    (∫ t in (-2*R)..(2*R), hillWeylResidual R u v t)≤4*R*((2*(B/R^4)+8*(A/R^2))*Q) := by
  have hd : Continuous (hillWeylD R) := continuous_iff_continuousAt.mpr fun t => (hill_weyl_cut_second R t).continuousAt
  have he : Continuous (hillWeylDD R) := by
    have hh := (hill_weyl_bump_deriv_regular.deriv' : ContDiff ℝ 0 (deriv (deriv (hillWeylBump : ℝ → ℝ)))).continuous
    exact (hh.comp (continuous_id.div_const R)).div_const (R^2)
  have ur := continuous_iff_continuousAt.mpr (fun t => (h.1.1 t).continuousAt)
  have ui := continuous_iff_continuousAt.mpr (fun t => (h.2.1 t).continuousAt)
  have vr := continuous_iff_continuousAt.mpr (fun t => (h.1.2 t).continuousAt)
  have vi := continuous_iff_continuousAt.mpr (fun t => (h.2.2 t).continuousAt)
  have hr : Continuous (hillWeylResidual R u v) :=
    (((he.neg.mul ur).sub ((continuous_const.mul hd).mul vr)).pow 2).add
      (((he.neg.mul ui).sub ((continuous_const.mul hd).mul vi)).pow 2)
  calc
    _ ≤ ∫ _ in (-2*R)..(2*R), (2*(B/R^4)+8*(A/R^2))*Q := by
      apply intervalIntegral.integral_mono_on (by linarith) (hr.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
      intro t ht
      obtain ⟨ha,he⟩ := hb t (abs_le.mpr ⟨by linarith [ht.1],ht.2⟩)
      exact hill_weyl_residual_bound R t Q _ _ u v (hQ t) ha he
    _ = _ := by
      rw [intervalIntegral.integral_const,smul_eq_mul]
      ring

/-- The same Bloch state supplies positive mass and a uniform Cauchy bound. -/
theorem hill_weyl_bloch_data {q : ℝ → ℝ} {E L : ℝ} (hL : 0<L)
    (h : HillBlochBand q L E) :
    ∃ u v : ℝ → ℂ, HillComplexSolution q E u v ∧
      ∃ M Q : ℝ, 0<M ∧ 0≤Q ∧ (∀ t, hillCauchyNormSq u v t≤Q) ∧
        ∀ n : ℕ, hillCellPrimitive (hillCellDensity u) ((n:ℝ)*L)=(n:ℝ)*M := by
  obtain ⟨m,hm,u,v,hs,hn,hp⟩ := h
  have h1 : Continuous (fun t => (u t).re) := continuous_iff_continuousAt.mpr (fun t => (hs.1.1 t).continuousAt)
  have h2 : Continuous (fun t => (u t).im) := continuous_iff_continuousAt.mpr (fun t => (hs.2.1 t).continuousAt)
  have h3 : Continuous (fun t => (v t).re) := continuous_iff_continuousAt.mpr (fun t => (hs.1.2 t).continuousAt)
  have h4 : Continuous (fun t => (v t).im) := continuous_iff_continuousAt.mpr (fun t => (hs.2.2 t).continuousAt)
  have hc : Continuous (hillCauchyNormSq u v) := (((h1.pow 2).add (h2.pow 2)).add (h3.pow 2)).add (h4.pow 2)
  obtain ⟨Q,hQ,hb⟩ := hill_periodic_potential_bound (hillCauchyNormSq u v) L hL.ne' hc (hill_unit_bloch_norm_periodic hm hp)
  exact ⟨u,v,hs,hillCellPrimitive (hillCellDensity u) L,Q,
    hill_bloch_cell_mass_pos hs hn hL hm hp,hQ,fun t => (le_abs_self _).trans (hb t),
    fun n => hill_cell_primitive_nat _ L (hill_cell_density_continuous hs)
      (hill_cell_density_periodic hm (fun t => (hp t).1)) n⟩

/-- Integrated residual divided by mass is O(n⁻²), on the expanding
interval containing the compactly supported cutoff. -/
theorem hill_weyl_quantitative {q : ℝ → ℝ} {E L : ℝ} (hL : 0<L)
    (h : HillBlochBand q L E) :
    ∃ u v : ℝ → ℂ, HillComplexSolution q E u v ∧ ∃ M C : ℝ, 0<M ∧ 0≤C ∧
      ∀ n : ℕ, 1≤(n:ℝ)*L →
        let R := (n:ℝ)*L
        (n:ℝ)*M ≤ (∫ t in (-2*R)..(2*R), hillWeylMass R u t) ∧
        (∫ t in (-2*R)..(2*R), hillWeylResidual R u v t) ≤
          C/R := by
  obtain ⟨u,v,hs,M,Q,hM,hQ,hb,hm⟩ := hill_weyl_bloch_data hL h
  obtain ⟨A,B,hA,hB,hd⟩ := hill_weyl_derivative_bounds
  refine ⟨u,v,hs,M,4*(2*B+8*A)*Q,hM,by positivity,?_⟩
  intro n hn
  dsimp only
  let R : ℝ := (n:ℝ)*L
  have hR : 0<R := by dsimp [R]; linarith
  have hR1 : 1≤R := hn
  constructor
  · have hh := hill_weyl_mass_lower hs hR
    rw [hm n] at hh
    exact hh
  · have hh := hill_weyl_residual_integral hs hR hb (fun t ht => hd R t hR ht)
    refine hh.trans ?_
    have hpow : R^2≤R^4 := by
      have h2 : 1≤R^2 := by nlinarith [sq_nonneg (R-1)]
      nlinarith [mul_nonneg (sq_nonneg R) (sub_nonneg.mpr h2)]
    have hdiv : B/R^4≤B/R^2 := div_le_div_of_nonneg_left hB (by positivity) hpow
    calc
      _ ≤ 4*R*((2*(B/R^2)+8*(A/R^2))*Q) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ hQ
        linarith
      _ = _ := by
        change 4*R*((2*(B/R^2)+8*(A/R^2))*Q) = 4*(2*B+8*A)*Q/R
        field_simp [hR.ne'] <;> ring

/-- The derivatives of the compact cutoff vanish off its support interval. -/
theorem hill_weyl_cut_derivatives_zero {R t : ℝ} (hR : 0<R) (ht : 2*R < |t|) :
    hillWeylD R t=0 ∧ hillWeylDD R t=0 := by
  have hfar (s : ℝ) (hs : 2*R < |s|) : hillWeylD R s=0 := by
    have he : hillWeylCut R =ᶠ[𝓝 s] (fun _ => 0) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hs] with x hx
      exact hill_weyl_cut_zero hR hx.le
    exact ((hill_weyl_cut_deriv R s).congr_of_eventuallyEq he.symm).unique (hasDerivAt_const s (0:ℝ))
  have he : hillWeylD R =ᶠ[𝓝 t] (fun _ => 0) := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds ht] with x hx
    exact hfar x hx
  exact ⟨hfar t ht,((hill_weyl_cut_second R t).congr_of_eventuallyEq he.symm).unique (hasDerivAt_const t (0:ℝ))⟩

theorem hill_weyl_whole_integral (f : ℝ → ℝ) {R : ℝ} (hR : 0<R)
    (hf : ∀ t, 2*R < |t| → f t=0) :
    (∫ t in (-2*R)..(2*R), f t)=∫ t, f t := by
  rw [intervalIntegral.integral_of_le (by linarith : -2*R≤2*R), ← integral_Icc_eq_integral_Ioc]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  apply hf
  by_contra! h
  exact ht ⟨by linarith [(abs_le.mp h).1],(abs_le.mp h).2⟩

theorem hill_weyl_whole_mass {R : ℝ} (hR : 0<R) (u : ℝ → ℂ) :
    (∫ t in (-2*R)..(2*R), hillWeylMass R u t)=∫ t, hillWeylMass R u t := by
  apply hill_weyl_whole_integral _ hR
  intro t ht
  simp [hillWeylMass,hill_weyl_cut_zero hR ht.le]

theorem hill_weyl_whole_residual {R : ℝ} (hR : 0<R) (u v : ℝ → ℂ) :
    (∫ t in (-2*R)..(2*R), hillWeylResidual R u v t)=∫ t, hillWeylResidual R u v t := by
  apply hill_weyl_whole_integral _ hR
  intro t ht
  obtain ⟨hd,he⟩ := hill_weyl_cut_derivatives_zero hR ht
  simp [hillWeylResidual,hd,he]

/-- Full-line integrated squared residual per unit mass; explicit rate. -/
theorem hill_weyl_whole_ratio {q : ℝ → ℝ} {E L : ℝ} (hL : 0<L)
    (h : HillBlochBand q L E) :
    ∃ u v : ℝ → ℂ, HillComplexSolution q E u v ∧ ∃ K : ℝ, 0≤K ∧
      ∀ n : ℕ, 1≤(n:ℝ)*L →
        let R := (n:ℝ)*L
        0<(∫ t, hillWeylMass R u t) ∧
        (∫ t, hillWeylResidual R u v t)/(∫ t, hillWeylMass R u t) ≤ K/(n:ℝ)^2 := by
  obtain ⟨u,v,hs,M,C,hM,hC,hb⟩ := hill_weyl_quantitative hL h
  refine ⟨u,v,hs,C/(L*M),by positivity,?_⟩
  intro n hn
  dsimp only
  let R : ℝ := (n:ℝ)*L
  have hR : 0<R := by dsimp [R]; linarith
  have hn0 : 0<(n:ℝ) := by
    by_contra! hh
    have hbad := mul_nonpos_of_nonpos_of_nonneg hh hL.le
    linarith
  obtain ⟨hm,hr⟩ := hb n hn
  change (n:ℝ)*M ≤ (∫ t in (-2*R)..(2*R), hillWeylMass R u t) at hm
  change (∫ t in (-2*R)..(2*R), hillWeylResidual R u v t) ≤ C/R at hr
  rw [hill_weyl_whole_mass hR u] at hm
  rw [hill_weyl_whole_residual hR u v] at hr
  have hp : 0<(∫ t, hillWeylMass R u t) := (mul_pos hn0 hM).trans_le hm
  refine ⟨hp,?_⟩
  calc
    _ ≤ (C/R)/(∫ t, hillWeylMass R u t) := div_le_div_of_nonneg_right hr hp.le
    _ ≤ (C/R)/((n:ℝ)*M) := div_le_div_of_nonneg_left (by positivity) (mul_pos hn0 hM) hm
    _ = _ := by dsimp [R]; field_simp [hL.ne',hM.ne',hn0.ne'] <;> ring

/-- A full-line normalized pair of actual test functions, with compact
support and explicit residual rate. The two real components encode the
complex test function; no choice of operator domain is hidden here. -/
theorem hill_weyl_normalized_pair {q : ℝ → ℝ} {E L : ℝ} (hL : 0<L)
    (h : HillBlochBand q L E) :
    ∃ K : ℝ, 0≤K ∧ ∀ n : ℕ, 1≤(n:ℝ)*L →
      ∃ φ ψ : ℝ → ℝ, (∀ t, 2*((n:ℝ)*L) < |t| → φ t=0 ∧ ψ t=0) ∧
        (∫ t, (φ t)^2+(ψ t)^2)=1 ∧
        (∫ t, (hillDifferential q φ t-E*φ t)^2+(hillDifferential q ψ t-E*ψ t)^2)≤K/(n:ℝ)^2 := by
  obtain ⟨u,v,hs,K,hK,hb⟩ := hill_weyl_whole_ratio hL h
  refine ⟨K,hK,?_⟩
  intro n hn
  let R : ℝ := (n:ℝ)*L
  have hR : 0<R := by dsimp [R]; linarith
  obtain ⟨hpos,hbound⟩ := hb n hn
  let M : ℝ := ∫ t, hillWeylMass R u t
  have hM : 0<M := hpos
  let α : ℝ := 1/Real.sqrt M
  have ha : α^2=1/M := by
    unfold α
    rw [div_pow,Real.sq_sqrt hM.le,one_pow]
  let c := fun t => α*hillWeylCut R t
  let d := fun t => α*hillWeylD R t
  let e := fun t => α*hillWeylDD R t
  have hc (t : ℝ) : HasDerivAt c (d t) t := (hill_weyl_cut_deriv R t).const_mul α
  have hd (t : ℝ) : HasDerivAt d (e t) t := (hill_weyl_cut_second R t).const_mul α
  let φ := fun t => c t*(u t).re
  let ψ := fun t => c t*(u t).im
  refine ⟨φ,ψ,?_,?_,?_⟩
  · intro t ht
    simp [φ,ψ,c,hill_weyl_cut_zero hR ht.le]
  · have he : (fun t => (φ t)^2+(ψ t)^2)=fun t => α^2*hillWeylMass R u t := by
      funext t
      dsimp [φ,ψ,c,hillWeylMass,hillCellDensity]
      ring
    change (∫ t, (fun t => (φ t)^2+(ψ t)^2) t)=1
    rw [he,integral_const_mul,ha]
    change (1/M)*M=1
    field_simp [hM.ne']
  · have he : (fun t => (hillDifferential q φ t-E*φ t)^2+
          (hillDifferential q ψ t-E*ψ t)^2)=fun t => α^2*hillWeylResidual R u v t := by
      funext t
      change (hillDifferential q (fun s => c s*(u s).re) t-E*(c t*(u t).re))^2+
        (hillDifferential q (fun s => c s*(u s).im) t-E*(c t*(u t).im))^2=_
      rw [hill_cutoff_residual hs.1 hc hd t,hill_cutoff_residual hs.2 hc hd t]
      dsimp [d,e,hillWeylResidual]
      ring
    change (∫ t, (fun t => (hillDifferential q φ t-E*φ t)^2+
      (hillDifferential q ψ t-E*ψ t)^2) t)≤_
    rw [he,integral_const_mul,ha]
    change (1/M)*(∫ t, hillWeylResidual R u v t) ≤ _
    calc
      _ = (∫ t, hillWeylResidual R u v t)/M := by ring
      _ ≤ _ := hbound

end SAP

#print axioms SAP.hill_weyl_cut_one
#print axioms SAP.hill_weyl_cut_zero
#print axioms SAP.hill_weyl_bump_deriv_regular
#print axioms SAP.hill_weyl_cut_deriv
#print axioms SAP.hill_weyl_cut_second
#print axioms SAP.hill_weyl_derivative_bounds
#print axioms SAP.hill_weyl_residual_exact
#print axioms SAP.hill_weyl_residual_bound
#print axioms SAP.hill_weyl_mass_lower
#print axioms SAP.hill_weyl_residual_integral
#print axioms SAP.hill_weyl_bloch_data
#print axioms SAP.hill_weyl_quantitative
#print axioms SAP.hill_weyl_cut_derivatives_zero
#print axioms SAP.hill_weyl_whole_integral
#print axioms SAP.hill_weyl_whole_mass
#print axioms SAP.hill_weyl_whole_residual
#print axioms SAP.hill_weyl_whole_ratio
#print axioms SAP.hill_weyl_normalized_pair
