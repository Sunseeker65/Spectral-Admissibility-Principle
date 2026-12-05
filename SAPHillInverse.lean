module
public import SAPHillCore
@[expose] public section
open Smodule
public import SAPHillCore
@[expose] public section
open Set Filter MeasureTheory
open scoped Topology MeasureTheory
namespace SAP

/-! S015: two-sided finite-source Green identities. The boundary conditions
are explicit; the passage to a closed L² operator is not asserted. -/

noncomputable def hillSourceLeft (z f : ℝ → ℝ) (W a t : ℝ) : ℝ :=
  hillGreenA z f W t - hillGreenA z f W a
noncomputable def hillSourceRight (u f : ℝ → ℝ) (W b t : ℝ) : ℝ :=
  hillGreenB u f W t - hillGreenB u f W b
noncomputable def hillFiniteGreen (u z f : ℝ → ℝ) (W a b t : ℝ) : ℝ :=
  hillSourceLeft z f W a t*u t + hillSourceRight u f W b t*z t
noncomputable def hillFiniteGreenVelocity (u v z r f : ℝ → ℝ) (W a b t : ℝ) : ℝ :=
  hillSourceLeft z f W a t*v t + hillSourceRight u f W b t*r t

theorem hill_source_left_integral {z f : ℝ → ℝ} (hz : Continuous z) (hf : Continuous f)
    (W a t : ℝ) : hillSourceLeft z f W a t = ∫ s in a..t, z s*f s/W := by
  have hc := (hz.mul hf).div_const W
  have hh := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 a) (hc.intervalIntegrable (μ := volume) a t)
  change (∫ x in 0..a, z x*f x/W) + (∫ x in a..t, z x*f x/W) = (∫ x in 0..t, z x*f x/W) at hh
  unfold hillSourceLeft hillGreenA hillCellPrimitive
  linarith

theorem hill_source_right_integral {u f : ℝ → ℝ} (hu : Continuous u) (hf : Continuous f)
    (W b t : ℝ) : hillSourceRight u f W b t = ∫ s in t..b, u s*f s/W := by
  have hc := (hu.mul hf).div_const W
  have hh := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 t) (hc.intervalIntegrable (μ := volume) t b)
  change (∫ x in 0..t, u x*f x/W) + (∫ x in t..b, u x*f x/W) = (∫ x in 0..b, u x*f x/W) at hh
  have he (x y : ℝ) : (∫ s in x..y, -u s*f s/W) = -(∫ s in x..y, u s*f s/W) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro s hs
    ring
  unfold hillSourceRight hillGreenB hillCellPrimitive
  rw [he,he]
  linarith

theorem hill_finite_green_jet {q f u v z r : ℝ → ℝ} {E W : ℝ}
    (hu : HillSolution q E u v) (hz : HillSolution q E z r)
    (hf : Continuous f) (hW : W ≠ 0) (hw : ∀ t, u t*r t-v t*z t=W)
    (a b : ℝ) :
    (∀ t, HasDerivAt (hillFiniteGreen u z f W a b) (hillFiniteGreenVelocity u v z r f W a b t) t) ∧
    (∀ t, HasDerivAt (hillFiniteGreenVelocity u v z r f W a b)
      (-(E+q t)*hillFiniteGreen u z f W a b t-f t) t) := by
  have huc : Continuous u := continuous_iff_continuousAt.mpr fun t => (hu.1 t).continuousAt
  have hzc : Continuous z := continuous_iff_continuousAt.mpr fun t => (hz.1 t).continuousAt
  have hA (t : ℝ) : HasDerivAt (hillSourceLeft z f W a) (z t*f t/W) t := by
    exact (hill_cell_primitive_deriv _ ((hzc.mul hf).div_const W) t).sub_const _
  have hB (t : ℝ) : HasDerivAt (hillSourceRight u f W b) (-u t*f t/W) t := by
    exact (hill_cell_primitive_deriv _ ((huc.neg.mul hf).div_const W) t).sub_const _
  constructor
  · intro t
    exact (((hA t).mul (hu.1 t)).add ((hB t).mul (hz.1 t))).congr_deriv (by unfold hillFiniteGreenVelocity; ring)
  · intro t
    apply (((hA t).mul (hu.2 t)).add ((hB t).mul (hz.2 t))).congr_deriv
    unfold hillFiniteGreen
    field_simp [hW]
    linear_combination -f t*(hw t)

theorem hill_finite_green_right_inverse {q f u v z r : ℝ → ℝ} {E W : ℝ}
    (hu : HillSolution q E u v) (hz : HillSolution q E z r)
    (hf : Continuous f) (hW : W ≠ 0) (hw : ∀ t, u t*r t-v t*z t=W)
    (a b t : ℝ) : hillDifferential q (hillFiniteGreen u z f W a b) t -
      E*hillFiniteGreen u z f W a b t = f t := by
  obtain ⟨h1,h2⟩ := hill_finite_green_jet hu hz hf hW hw a b
  have he : deriv (hillFiniteGreen u z f W a b) = hillFiniteGreenVelocity u v z r f W a b :=
    funext fun s => (h1 s).deriv
  unfold hillDifferential
  rw [he,(h2 t).deriv]
  ring

theorem hill_finite_green_boundary (u v z r f : ℝ → ℝ) (W a b : ℝ) :
    hillFiniteGreen u z f W a b a = hillSourceRight u f W b a*z a ∧
    hillFiniteGreenVelocity u v z r f W a b a = hillSourceRight u f W b a*r a ∧
    hillFiniteGreen u z f W a b b = hillSourceLeft z f W a b*u b ∧
    hillFiniteGreenVelocity u v z r f W a b b = hillSourceLeft z f W a b*v b := by
  simp [hillFiniteGreen,hillFiniteGreenVelocity,hillSourceLeft,hillSourceRight]

/-- Homogeneous solutions have no nonzero solution satisfying the two
opposite Bloch boundary lines, since their Wronskian is nonzero. -/
theorem hill_finite_green_unique {q u v z r y p : ℝ → ℝ} {E W a b : ℝ}
    (hu : HillSolution q E u v) (hz : HillSolution q E z r)
    (hy : HillSolution q E y p) (hW : W ≠ 0)
    (hw : ∀ t, u t*r t-v t*z t=W)
    (ha : y a*r a-p a*z a=0) (hb : y b*v b-p b*u b=0) :
    ∀ t, y t=0 ∧ p t=0 := by
  intro t
  have h1 : y t*r t-p t*z t=0 := by rw [← hill_wronskian hy hz a t,ha]
  have h2 : y t*v t-p t*u t=0 := by rw [← hill_wronskian hy hu b t,hb]
  have h3 : y t*W=0 := by linear_combination u t*h1-z t*h2-y t*(hw t)
  have h4 : p t*W=0 := by linear_combination v t*h1-r t*h2-p t*(hw t)
  exact ⟨(mul_eq_zero.mp h3).resolve_right hW,(mul_eq_zero.mp h4).resolve_right hW⟩

/-- The finite-source solution is also a left inverse on solutions with
    the two prescribed boundary lines. -/
theorem hill_finite_green_left_inverse {q f u v z r y p : ℝ → ℝ} {E W a b : ℝ}
    (hu : HillSolution q E u v) (hz : HillSolution q E z r)
    (hf : Continuous f) (hW : W ≠ 0) (hw : ∀ t, u t*r t-v t*z t=W)
    (hy : ∀ t, HasDerivAt y (p t) t)
    (hp : ∀ t, HasDerivAt p (-(E+q t)*y t-f t) t)
    (ha : y a*r a-p a*z a=0) (hb : y b*v b-p b*u b=0) :
    y = hillFiniteGreen u z f W a b := by
  obtain ⟨h1,h2⟩ := hill_finite_green_jet hu hz hf hW hw a b
  let Y := hillFiniteGreen u z f W a b
  let P := hillFiniteGreenVelocity u v z r f W a b
  have hh : HillSolution q E (fun t => y t-Y t) (fun t => p t-P t) := by
    constructor
    · intro t
      exact (hy t).sub (h1 t)
    · intro t
      exact ((hp t).sub (h2 t)).congr_deriv (by change -(E+q t)*y t-f t-(-(E+q t)*Y t-f t)=-(E+q t)*(y t-Y t); ring)
  obtain ⟨h3,h4,h5,h6⟩ := hill_finite_green_boundary u v z r f W a b
  have ha' : (y a-Y a)*r a-(p a-P a)*z a=0 := by
    dsimp [Y,P]
    rw [h3,h4]
    linear_combination ha
  have hb' : (y b-Y b)*v b-(p b-P b)*u b=0 := by
    dsimp [Y,P]
    rw [h5,h6]
    linear_combination hb
  funext t
  exact sub_eq_zero.mp (hill_finite_green_unique hu hz hh hW hw ha' hb' t).1

/-- Integral over a bounded source interval coincides with the Green
    kernel action on that interval. -/
theorem hill_finite_green_kernel {u z f : ℝ → ℝ} (hu : Continuous u)
    (hz : Continuous z) (hf : Continuous f) (W : ℝ) {a b t : ℝ}
    (hat : a ≤ t) (htb : t ≤ b) :
    hillFiniteGreen u z f W a b t = ∫ s in a..b, hillGreenKernel u z W t s*f s := by
  have he : hillGreenKernel u z W t = fun s => u (max t s)*z (min t s)/W := by
    funext s
    by_cases h : s ≤ t
    · rw [hillGreenKernel,ite_eq_left h,max_eq_left h,min_eq_right h]
    · have ht : t ≤ s := le_of_lt (lt_of_not_ge h)
      rw [hillGreenKernel,ite_eq_right h,max_eq_right ht,min_eq_left ht,mul_comm (z t) (u s)]
  have hc : Continuous (hillGreenKernel u z W t) := by
    rw [he]
    exact ((hu.comp (continuous_const.max continuous_id)).mul
      (hz.comp (continuous_const.min continuous_id))).div_const W
  have hl : (∫ s in a..t, hillGreenKernel u z W t s*f s) = ∫ s in a..t, u t*(z s*f s/W) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hat] at hs
    change hillGreenKernel u z W t s * f s = u t * (z s * f s / W)
    rw [congrFun he s]
    change u (max t s) * z (min t s) / W * f s = u t * (z s * f s / W)
    rw [max_eq_left hs.2,min_eq_right hs.2]
    ring
  have hr : (∫ s in t..b, hillGreenKernel u z W t s*f s) = ∫ s in t..b, z t*(u s*f s/W) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le htb] at hs
    change hillGreenKernel u z W t s * f s = z t * (u s * f s / W)
    rw [congrFun he s]
    change u (max t s) * z (min t s) / W * f s = z t * (u s * f s / W)
    rw [max_eq_right hs.1,min_eq_left hs.1]
    ring
  have hleft : IntervalIntegrable (fun s => hillGreenKernel u z W t s * f s) volume a t :=
    (hc.mul hf).intervalIntegrable a t
  have hright : IntervalIntegrable (fun s => hillGreenKernel u z W t s * f s) volume t b :=
    (hc.mul hf).intervalIntegrable t b
  have hadd := intervalIntegral.integral_add_adjacent_intervals hleft hright
  change (∫ s in a..t, hillGreenKernel u z W t s*f s) + (∫ s in t..b, hillGreenKernel u z W t s*f s) = (∫ s in a..b, hillGreenKernel u z W t s*f s) at hadd
  calc
    hillFiniteGreen u z f W a b t =
        (∫ s in a..t, hillGreenKernel u z W t s*f s) +
        (∫ s in t..b, hillGreenKernel u z W t s*f s) := by
      rw [hl,hr]
      simp only [intervalIntegral.integral_const_mul]
      unfold hillFiniteGreen
      rw [hill_source_left_integral hz hf,hill_source_right_integral hu hf]
      ring
    _ = _ := hadd

/-- For a source supported inside [-2R,2R], the actual full-line kernel
    integral agrees with the finite-source formula on that interval. -/
theorem hill_green_action_on_source_interval {u z f : ℝ → ℝ} (hu : Continuous u)
    (hz : Continuous z) (hf : Continuous f) (W : ℝ) {R t : ℝ} (hR : 0<R)
    (hcut : ∀ s, 2*R < |s| → f s=0) (ha : -2*R≤t) (hb : t≤2*R) :
    hillGreenAction (hillGreenKernel u z W) f t=hillFiniteGreen u z f W (-2*R) (2*R) t := by
  unfold hillGreenAction
  rw [← hill_weyl_whole_integral _ hR (fun s hs => by simp [hcut s hs])]
  exact (hill_finite_green_kernel hu hz hf W ha hb).symm

/-- The full-line Green integral solves the differential equation at every
point for a continuous compactly supported source. -/
theorem hill_green_action_right_inverse {q f u v z r : ℝ → ℝ} {E W R₀ : ℝ}
    (hu : HillSolution q E u v) (hz : HillSolution q E z r)
    (hf : Continuous f) (hW : W ≠ 0) (hw : ∀ t, u t*r t-v t*z t=W)
    (hcut : ∀ s, R₀ ≤ |s| → f s=0) (t : ℝ) :
    hillDifferential q (hillGreenAction (hillGreenKernel u z W) f) t -
      E*hillGreenAction (hillGreenKernel u z W) f t = f t := by
  let R := max (max R₀ 1) (|t|+1)
  have hR : 0<R := (show (0:ℝ)<1 by norm_num).trans_le
    ((le_max_right R₀ 1).trans (le_max_left _ _))
  have hR₀ : R₀≤R := (le_max_left R₀ 1).trans (le_max_left _ _)
  have ht : t ∈ Ioo (-2*R) (2*R) := by
    have h := le_max_right (max R₀ 1) (|t|+1)
    change |t|+1≤R at h
    exact ⟨by linarith [neg_abs_le t],by linarith [le_abs_self t]⟩
  let Y := hillFiniteGreen u z f W (-2*R) (2*R)
  let P := hillFiniteGreenVelocity u v z r f W (-2*R) (2*R)
  let A := hillGreenAction (hillGreenKernel u z W) f
  have huc : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu.1 x).continuousAt
  have hzc : Continuous z := continuous_iff_continuousAt.mpr fun x => (hz.1 x).continuousAt
  have he (s : ℝ) (hs : s ∈ Ioo (-2*R) (2*R)) : A s=Y s :=
    hill_green_action_on_source_interval huc hzc hf W hR
      (fun x hx => hcut x (by linarith)) hs.1.le hs.2.le
  obtain ⟨h1,h2⟩ := hill_finite_green_jet hu hz hf hW hw (-2*R) (2*R)
  have hd (s : ℝ) (hs : s ∈ Ioo (-2*R) (2*R)) : deriv A s=P s := by
    have he' : A =ᶠ[𝓝 s] Y := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx
      exact he x hx
    have hh : HasDerivAt Y (P s) s := h1 s
    exact (hh.congr_of_eventuallyEq he').deriv
  have he' : deriv A =ᶠ[𝓝 t] P := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    exact hd x hx
  have hh : HasDerivAt P (-(E+q t)*Y t-f t) t := h2 t
  have hdd := (hh.congr_of_eventuallyEq he').deriv
  change -deriv (deriv A) t-q t*A t-E*A t=f t
  rw [hdd,he t ht]
  ring

/-- Exact full-line left inverse on the actual compactly supported C² core. -/
theorem hill_green_action_core_left_inverse {q u v z r y : ℝ → ℝ} {E W : ℝ}
    (hq : Continuous q) (hu : HillSolution q E u v) (hz : HillSolution q E z r)
    (hW : W ≠ 0) (hw : ∀ t, u t*r t-v t*z t=W) (hy : HillCore y) :
    hillGreenAction (hillGreenKernel u z W) (fun s => hillDifferential q y s-E*y s)=y := by
  obtain ⟨p,j,h,R₀,hR₀,hcut⟩ := hy
  have hyc : Continuous y := continuous_iff_continuousAt.mpr fun t => (h.1 t).continuousAt
  let f := fun s => hillDifferential q y s-E*y s
  have he : f=fun s => -j s-q s*y s-E*y s := by
    funext s
    unfold f
    rw [hill_jet2_expression h q s]
  have hf : Continuous f := by
    rw [he]
    exact (h.2.2.neg.sub (hq.mul hyc)).sub (continuous_const.mul hyc)
  have hf0 (s : ℝ) (hs : R₀≤ |s|) : f s=0 := by
    obtain ⟨h1,_,h3⟩ := hcut s hs
    rw [he]
    simp [h1,h3]
  have hp (s : ℝ) : HasDerivAt p (-(E+q s)*y s-f s) s := by
    apply (h.2.1 s).congr_deriv
    rw [he]
    ring
  have huc : Continuous u := continuous_iff_continuousAt.mpr fun t => (hu.1 t).continuousAt
  have hzc : Continuous z := continuous_iff_continuousAt.mpr fun t => (hz.1 t).continuousAt
  funext t
  let R := max R₀ (|t|+1)
  have hR : 0<R := hR₀.trans_le (le_max_left _ _)
  have hRt : |t|+1≤R := le_max_right _ _
  have hRbase : R₀≤R := le_max_left _ _
  have ha : R₀≤ |-2*R| := by rw [abs_of_nonpos (by linarith : -2*R≤0)]; linarith [hRbase]
  have hb : R₀≤ |2*R| := by rw [abs_of_nonneg (by linarith : 0≤2*R)]; linarith [hRbase]
  obtain ⟨hya,hpa,_⟩ := hcut (-2*R) ha
  obtain ⟨hyb,hpb,_⟩ := hcut (2*R) hb
  have hleft : y (-2*R)*r (-2*R)-p (-2*R)*z (-2*R)=0 := by rw [hya,hpa]; ring
  have hright : y (2*R)*v (2*R)-p (2*R)*u (2*R)=0 := by simp [hyb,hpb]
  have hh := hill_finite_green_left_inverse hu hz hf hW hw h.1 hp hleft hright
  change hillGreenAction (hillGreenKernel u z W) f t=y t
  rw [hill_green_action_on_source_interval huc hzc hf W hR
    (fun s hs => hf0 s (by linarith [hRbase]))
    (by linarith [neg_abs_le t]) (by linarith [le_abs_self t])]
  exact (congrFun hh t).symm

end SAP
#print axioms SAP.hill_source_left_integral
#print axioms SAP.hill_source_right_integral
#print axioms SAP.hill_finite_green_jet
#print axioms SAP.hill_finite_green_right_inverse
#print axioms SAP.hill_finite_green_boundary
#print axioms SAP.hill_finite_green_unique

#print axioms SAP.hill_finite_green_left_inverse
#print axioms SAP.hill_finite_green_kernel
#print axioms SAP.hill_green_action_on_source_interval

#print axioms SAP.hill_green_action_right_inverse
#print axioms SAP.hill_green_action_core_left_inverse
et Filter MeasureTheory
open scoped Topology MeasureTheory
namespace SAP

/-! S015: two-sided finite-source Green identities. The boundary conditions
are explicit; the passage to a closed L² operator is not asserted. -/

noncomputable def hillSourceLeft (z f : ℝ → ℝ) (W a t : ℝ) : ℝ :=
  hillGreenA z f W t - hillGreenA z f W a
noncomputable def hillSourceRight (u f : ℝ → ℝ) (W b t : ℝ) : ℝ :=
  hillGreenB u f W t - hillGreenB u f W b
noncomputable def hillFiniteGreen (u z f : ℝ → ℝ) (W a b t : ℝ) : ℝ :=
  hillSourceLeft z f W a t*u t + hillSourceRight u f W b t*z t
noncomputable def hillFiniteGreenVelocity (u v z r f : ℝ → ℝ) (W a b t : ℝ) : ℝ :=
  hillSourceLeft z f W a t*v t + hillSourceRight u f W b t*r t

theorem hill_source_left_integral {z f : ℝ → ℝ} (hz : Continuous z) (hf : Continuous f)
    (W a t : ℝ) : hillSourceLeft z f W a t = ∫ s in a..t, z s*f s/W := by
  have hc := (hz.mul hf).div_const W
  have hh := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 a) (hc.intervalIntegrable (μ := volume) a t)
  change (∫ x in 0..a, z x*f x/W) + (∫ x in a..t, z x*f x/W) = (∫ x in 0..t, z x*f x/W) at hh
  unfold hillSourceLeft hillGreenA hillCellPrimitive
  linarith

theorem hill_source_right_integral {u f : ℝ → ℝ} (hu : Continuous u) (hf : Continuous f)
    (W b t : ℝ) : hillSourceRight u f W b t = ∫ s in t..b, u s*f s/W := by
  have hc := (hu.mul hf).div_const W
  have hh := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 t) (hc.intervalIntegrable (μ := volume) t b)
  change (∫ x in 0..t, u x*f x/W) + (∫ x in t..b, u x*f x/W) = (∫ x in 0..b, u x*f x/W) at hh
  have he (x y : ℝ) : (∫ s in x..y, -u s*f s/W) = -(∫ s in x..y, u s*f s/W) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro s hs
    ring
  unfold hillSourceRight hillGreenB hillCellPrimitive
  rw [he,he]
  linarith

theorem hill_finite_green_jet {q f u v z r : ℝ → ℝ} {E W : ℝ}
    (hu : HillSolution q E u v) (hz : HillSolution q E z r)
    (hf : Continuous f) (hW : W ≠ 0) (hw : ∀ t, u t*r t-v t*z t=W)
    (a b : ℝ) :
    (∀ t, HasDerivAt (hillFiniteGreen u z f W a b) (hillFiniteGreenVelocity u v z r f W a b t) t) ∧
    (∀ t, HasDerivAt (hillFiniteGreenVelocity u v z r f W a b)
      (-(E+q t)*hillFiniteGreen u z f W a b t-f t) t) := by
  have huc : Continuous u := continuous_iff_continuousAt.mpr fun t => (hu.1 t).continuousAt
  have hzc : Continuous z := continuous_iff_continuousAt.mpr fun t => (hz.1 t).continuousAt
  have hA (t : ℝ) : HasDerivAt (hillSourceLeft z f W a) (z t*f t/W) t := by
    exact (hill_cell_primitive_deriv _ ((hzc.mul hf).div_const W) t).sub_const _
  have hB (t : ℝ) : HasDerivAt (hillSourceRight u f W b) (-u t*f t/W) t := by
    exact (hill_cell_primitive_deriv _ ((huc.neg.mul hf).div_const W) t).sub_const _
  constructor
  · intro t
    exact (((hA t).mul (hu.1 t)).add ((hB t).mul (hz.1 t))).congr_deriv (by unfold hillFiniteGreenVelocity; ring)
  · intro t
    apply (((hA t).mul (hu.2 t)).add ((hB t).mul (hz.2 t))).congr_deriv
    unfold hillFiniteGreen
    field_simp [hW]
    linear_combination -f t*(hw t)

theorem hill_finite_green_right_inverse {q f u v z r : ℝ → ℝ} {E W : ℝ}
    (hu : HillSolution q E u v) (hz : HillSolution q E z r)
    (hf : Continuous f) (hW : W ≠ 0) (hw : ∀ t, u t*r t-v t*z t=W)
    (a b t : ℝ) : hillDifferential q (hillFiniteGreen u z f W a b) t -
      E*hillFiniteGreen u z f W a b t = f t := by
  obtain ⟨h1,h2⟩ := hill_finite_green_jet hu hz hf hW hw a b
  have he : deriv (hillFiniteGreen u z f W a b) = hillFiniteGreenVelocity u v z r f W a b :=
    funext fun s => (h1 s).deriv
  unfold hillDifferential
  rw [he,(h2 t).deriv]
  ring

theorem hill_finite_green_boundary (u v z r f : ℝ → ℝ) (W a b : ℝ) :
    hillFiniteGreen u z f W a b a = hillSourceRight u f W b a*z a ∧
    hillFiniteGreenVelocity u v z r f W a b a = hillSourceRight u f W b a*r a ∧
    hillFiniteGreen u z f W a b b = hillSourceLeft z f W a b*u b ∧
    hillFiniteGreenVelocity u v z r f W a b b = hillSourceLeft z f W a b*v b := by
  simp [hillFiniteGreen,hillFiniteGreenVelocity,hillSourceLeft,hillSourceRight]

/-- Homogeneous solutions have no nonzero solution satisfying the two
opposite Bloch boundary lines, since their Wronskian is nonzero. -/
theorem hill_finite_green_unique {q u v z r y p : ℝ → ℝ} {E W a b : ℝ}
    (hu : HillSolution q E u v) (hz : HillSolution q E z r)
    (hy : HillSolution q E y p) (hW : W ≠ 0)
    (hw : ∀ t, u t*r t-v t*z t=W)
    (ha : y a*r a-p a*z a=0) (hb : y b*v b-p b*u b=0) :
    ∀ t, y t=0 ∧ p t=0 := by
  intro t
  have h1 : y t*r t-p t*z t=0 := by rw [← hill_wronskian hy hz a t,ha]
  have h2 : y t*v t-p t*u t=0 := by rw [← hill_wronskian hy hu b t,hb]
  have h3 : y t*W=0 := by linear_combination u t*h1-z t*h2-y t*(hw t)
  have h4 : p t*W=0 := by linear_combination v t*h1-r t*h2-p t*(hw t)
  exact ⟨(mul_eq_zero.mp h3).resolve_right hW,(mul_eq_zero.mp h4).resolve_right hW⟩

/-- The finite-source solution is also a left inverse on solutions with
    the two prescribed boundary lines. -/
theorem hill_finite_green_left_inverse {q f u v z r y p : ℝ → ℝ} {E W a b : ℝ}
    (hu : HillSolution q E u v) (hz : HillSolution q E z r)
    (hf : Continuous f) (hW : W ≠ 0) (hw : ∀ t, u t*r t-v t*z t=W)
    (hy : ∀ t, HasDerivAt y (p t) t)
    (hp : ∀ t, HasDerivAt p (-(E+q t)*y t-f t) t)
    (ha : y a*r a-p a*z a=0) (hb : y b*v b-p b*u b=0) :
    y = hillFiniteGreen u z f W a b := by
  obtain ⟨h1,h2⟩ := hill_finite_green_jet hu hz hf hW hw a b
  let Y := hillFiniteGreen u z f W a b
  let P := hillFiniteGreenVelocity u v z r f W a b
  have hh : HillSolution q E (fun t => y t-Y t) (fun t => p t-P t) := by
    constructor
    · intro t
      exact (hy t).sub (h1 t)
    · intro t
      exact ((hp t).sub (h2 t)).congr_deriv (by change -(E+q t)*y t-f t-(-(E+q t)*Y t-f t)=-(E+q t)*(y t-Y t); ring)
  obtain ⟨h3,h4,h5,h6⟩ := hill_finite_green_boundary u v z r f W a b
  have ha' : (y a-Y a)*r a-(p a-P a)*z a=0 := by
    dsimp [Y,P]
    rw [h3,h4]
    linear_combination ha
  have hb' : (y b-Y b)*v b-(p b-P b)*u b=0 := by
    dsimp [Y,P]
    rw [h5,h6]
    linear_combination hb
  funext t
  exact sub_eq_zero.mp (hill_finite_green_unique hu hz hh hW hw ha' hb' t).1

/-- Integral over a bounded source interval coincides with the Green
    kernel action on that interval. -/
theorem hill_finite_green_kernel {u z f : ℝ → ℝ} (hu : Continuous u)
    (hz : Continuous z) (hf : Continuous f) (W : ℝ) {a b t : ℝ}
    (hat : a ≤ t) (htb : t ≤ b) :
    hillFiniteGreen u z f W a b t = ∫ s in a..b, hillGreenKernel u z W t s*f s := by
  have he : hillGreenKernel u z W t = fun s => u (max t s)*z (min t s)/W := by
    funext s
    by_cases h : s ≤ t
    · rw [hillGreenKernel,ite_eq_left h,max_eq_left h,min_eq_right h]
    · have ht : t ≤ s := le_of_lt (lt_of_not_ge h)
      rw [hillGreenKernel,ite_eq_right h,max_eq_right ht,min_eq_left ht,mul_comm (z t) (u s)]
  have hc : Continuous (hillGreenKernel u z W t) := by
    rw [he]
    exact ((hu.comp (continuous_const.max continuous_id)).mul
      (hz.comp (continuous_const.min continuous_id))).div_const W
  have hl : (∫ s in a..t, hillGreenKernel u z W t s*f s) = ∫ s in a..t, u t*(z s*f s/W) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hat] at hs
    change hillGreenKernel u z W t s * f s = u t * (z s * f s / W)
    rw [congrFun he s]
    change u (max t s) * z (min t s) / W * f s = u t * (z s * f s / W)
    rw [max_eq_left hs.2,min_eq_right hs.2]
    ring
  have hr : (∫ s in t..b, hillGreenKernel u z W t s*f s) = ∫ s in t..b, z t*(u s*f s/W) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le htb] at hs
    change hillGreenKernel u z W t s * f s = z t * (u s * f s / W)
    rw [congrFun he s]
    change u (max t s) * z (min t s) / W * f s = z t * (u s * f s / W)
    rw [max_eq_right hs.1,min_eq_left hs.1]
    ring
  have hleft : IntervalIntegrable (fun s => hillGreenKernel u z W t s * f s) volume a t :=
    (hc.mul hf).intervalIntegrable a t
  have hright : IntervalIntegrable (fun s => hillGreenKernel u z W t s * f s) volume t b :=
    (hc.mul hf).intervalIntegrable t b
  have hadd := intervalIntegral.integral_add_adjacent_intervals hleft hright
  change (∫ s in a..t, hillGreenKernel u z W t s*f s) + (∫ s in t..b, hillGreenKernel u z W t s*f s) = (∫ s in a..b, hillGreenKernel u z W t s*f s) at hadd
  calc
    hillFiniteGreen u z f W a b t =
        (∫ s in a..t, hillGreenKernel u z W t s*f s) +
        (∫ s in t..b, hillGreenKernel u z W t s*f s) := by
      rw [hl,hr]
      simp only [intervalIntegral.integral_const_mul]
      unfold hillFiniteGreen
      rw [hill_source_left_integral hz hf,hill_source_right_integral hu hf]
      ring
    _ = _ := hadd

/-- For a source supported inside [-2R,2R], the actual full-line kernel
    integral agrees with the finite-source formula on that interval. -/
theorem hill_green_action_on_source_interval {u z f : ℝ → ℝ} (hu : Continuous u)
    (hz : Continuous z) (hf : Continuous f) (W : ℝ) {R t : ℝ} (hR : 0<R)
    (hcut : ∀ s, 2*R < |s| → f s=0) (ha : -2*R≤t) (hb : t≤2*R) :
    hillGreenAction (hillGreenKernel u z W) f t=hillFiniteGreen u z f W (-2*R) (2*R) t := by
  unfold hillGreenAction
  rw [← hill_weyl_whole_integral _ hR (fun s hs => by simp [hcut s hs])]
  exact (hill_finite_green_kernel hu hz hf W ha hb).symm

/-- The full-line Green integral solves the differential equation at every
point for a continuous compactly supported source. -/
theorem hill_green_action_right_inverse {q f u v z r : ℝ → ℝ} {E W R₀ : ℝ}
    (hu : HillSolution q E u v) (hz : HillSolution q E z r)
    (hf : Continuous f) (hW : W ≠ 0) (hw : ∀ t, u t*r t-v t*z t=W)
    (hcut : ∀ s, R₀ ≤ |s| → f s=0) (t : ℝ) :
    hillDifferential q (hillGreenAction (hillGreenKernel u z W) f) t -
      E*hillGreenAction (hillGreenKernel u z W) f t = f t := by
  let R := max (max R₀ 1) (|t|+1)
  have hR : 0<R := (show (0:ℝ)<1 by norm_num).trans_le
    ((le_max_right R₀ 1).trans (le_max_left _ _))
  have hR₀ : R₀≤R := (le_max_left R₀ 1).trans (le_max_left _ _)
  have ht : t ∈ Ioo (-2*R) (2*R) := by
    have h := le_max_right (max R₀ 1) (|t|+1)
    change |t|+1≤R at h
    exact ⟨by linarith [neg_abs_le t],by linarith [le_abs_self t]⟩
  let Y := hillFiniteGreen u z f W (-2*R) (2*R)
  let P := hillFiniteGreenVelocity u v z r f W (-2*R) (2*R)
  let A := hillGreenAction (hillGreenKernel u z W) f
  have huc : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu.1 x).continuousAt
  have hzc : Continuous z := continuous_iff_continuousAt.mpr fun x => (hz.1 x).continuousAt
  have he (s : ℝ) (hs : s ∈ Ioo (-2*R) (2*R)) : A s=Y s :=
    hill_green_action_on_source_interval huc hzc hf W hR
      (fun x hx => hcut x (by linarith)) hs.1.le hs.2.le
  obtain ⟨h1,h2⟩ := hill_finite_green_jet hu hz hf hW hw (-2*R) (2*R)
  have hd (s : ℝ) (hs : s ∈ Ioo (-2*R) (2*R)) : deriv A s=P s := by
    have he' : A =ᶠ[𝓝 s] Y := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx
      exact he x hx
    have hh : HasDerivAt Y (P s) s := h1 s
    exact (hh.congr_of_eventuallyEq he').deriv
  have he' : deriv A =ᶠ[𝓝 t] P := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    exact hd x hx
  have hh : HasDerivAt P (-(E+q t)*Y t-f t) t := h2 t
  have hdd := (hh.congr_of_eventuallyEq he').deriv
  change -deriv (deriv A) t-q t*A t-E*A t=f t
  rw [hdd,he t ht]
  ring

/-- Exact full-line left inverse on the actual compactly supported C² core. -/
theorem hill_green_action_core_left_inverse {q u v z r y : ℝ → ℝ} {E W : ℝ}
    (hq : Continuous q) (hu : HillSolution q E u v) (hz : HillSolution q E z r)
    (hW : W ≠ 0) (hw : ∀ t, u t*r t-v t*z t=W) (hy : HillCore y) :
    hillGreenAction (hillGreenKernel u z W) (fun s => hillDifferential q y s-E*y s)=y := by
  obtain ⟨p,j,h,R₀,hR₀,hcut⟩ := hy
  have hyc : Continuous y := continuous_iff_continuousAt.mpr fun t => (h.1 t).continuousAt
  let f := fun s => hillDifferential q y s-E*y s
  have he : f=fun s => -j s-q s*y s-E*y s := by
    funext s
    unfold f
    rw [hill_jet2_expression h q s]
  have hf : Continuous f := by
    rw [he]
    exact (h.2.2.neg.sub (hq.mul hyc)).sub (continuous_const.mul hyc)
  have hf0 (s : ℝ) (hs : R₀≤ |s|) : f s=0 := by
    obtain ⟨h1,_,h3⟩ := hcut s hs
    rw [he]
    simp [h1,h3]
  have hp (s : ℝ) : HasDerivAt p (-(E+q s)*y s-f s) s := by
    apply (h.2.1 s).congr_deriv
    rw [he]
    ring
  have huc : Continuous u := continuous_iff_continuousAt.mpr fun t => (hu.1 t).continuousAt
  have hzc : Continuous z := continuous_iff_continuousAt.mpr fun t => (hz.1 t).continuousAt
  funext t
  let R := max R₀ (|t|+1)
  have hR : 0<R := hR₀.trans_le (le_max_left _ _)
  have hRt : |t|+1≤R := le_max_right _ _
  have hRbase : R₀≤R := le_max_left _ _
  have ha : R₀≤ |-2*R| := by rw [abs_of_nonpos (by linarith : -2*R≤0)]; linarith [hRbase]
  have hb : R₀≤ |2*R| := by rw [abs_of_nonneg (by linarith : 0≤2*R)]; linarith [hRbase]
  obtain ⟨hya,hpa,_⟩ := hcut (-2*R) ha
  obtain ⟨hyb,hpb,_⟩ := hcut (2*R) hb
  have hleft : y (-2*R)*r (-2*R)-p (-2*R)*z (-2*R)=0 := by rw [hya,hpa]; ring
  have hright : y (2*R)*v (2*R)-p (2*R)*u (2*R)=0 := by simp [hyb,hpb]
  have hh := hill_finite_green_left_inverse hu hz hf hW hw h.1 hp hleft hright
  change hillGreenAction (hillGreenKernel u z W) f t=y t
  rw [hill_green_action_on_source_interval huc hzc hf W hR
    (fun s hs => hf0 s (by linarith [hRbase]))
    (by linarith [neg_abs_le t]) (by linarith [le_abs_self t])]
  exact (congrFun hh t).symm

end SAP
#print axioms SAP.hill_source_left_integral
#print axioms SAP.hill_source_right_integral
#print axioms SAP.hill_finite_green_jet
#print axioms SAP.hill_finite_green_right_inverse
#print axioms SAP.hill_finite_green_boundary
#print axioms SAP.hill_finite_green_unique

#print axioms SAP.hill_finite_green_left_inverse
#print axioms SAP.hill_finite_green_kernel
#print axioms SAP.hill_green_action_on_source_interval

#print axioms SAP.hill_green_action_right_inverse
#print axioms SAP.hill_green_action_core_left_inverse
