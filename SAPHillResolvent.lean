module
public import SAPHillKernel
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod
@[expose] public section
open Set Filter MeasureTheory
open scoped Topology MeasureTheory
namespace SAP

/-! S013: full-line integrable exponential majorant and Schur bounds.
The L² inverse and the domain of the closed differential operator are
not identified in this module. -/

noncomputable def hillExpMajorant (a t s : ℝ) : ℝ := Real.exp (-(a * |t-s|))

theorem hill_exp_majorant_left (a t : ℝ) :
    EqOn (hillExpMajorant a t) (fun s => Real.exp (-(a*t))*Real.exp (a*s)) (Iic t) := by
  intro s hs
  have h : s≤t := hs
  change Real.exp (-(a * |t-s|)) = Real.exp (-(a*t))*Real.exp (a*s)
  rw [abs_of_nonneg (sub_nonneg.mpr h),← Real.exp_add,show -(a*(t-s))= -(a*t)+a*s by ring]

theorem hill_exp_majorant_right (a t : ℝ) :
    EqOn (hillExpMajorant a t) (fun s => Real.exp (a*t)*Real.exp ((-a)*s)) (Ioi t) := by
  intro s hs
  have h : t<s := hs
  change Real.exp (-(a * |t-s|)) = Real.exp (a*t)*Real.exp ((-a)*s)
  rw [abs_of_nonpos (sub_nonpos.mpr h.le),← Real.exp_add,show -(a*(-(t-s)))=a*t+(-a)*s by ring]

theorem hill_exp_majorant_integrable {a : ℝ} (ha : 0<a) (t : ℝ) :
    Integrable (hillExpMajorant a t) := by
  have hl : IntegrableOn (hillExpMajorant a t) (Iic t) :=
    ((integrableOn_exp_mul_Iic ha t).const_mul (Real.exp (-(a*t)))).congr
      ((ae_restrict_iff' measurableSet_Iic).2 (Eventually.of_forall fun s hs => (hill_exp_majorant_left a t hs).symm))
  have hr : IntegrableOn (hillExpMajorant a t) (Ioi t) :=
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) t).const_mul (Real.exp (a*t))).congr
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => (hill_exp_majorant_right a t hs).symm))
  have hh := hl.union hr
  rw [Iic_union_Ioi,integrableOn_univ] at hh
  exact hh

theorem hill_exp_majorant_integral {a : ℝ} (ha : 0<a) (t : ℝ) :
    (∫ s, hillExpMajorant a t s)=2/a := by
  have hi := hill_exp_majorant_integrable ha t
  have hl : IntegrableOn (hillExpMajorant a t) (Iic t) := hi.integrableOn
  have hr : IntegrableOn (hillExpMajorant a t) (Ioi t) := hi.integrableOn
  have hsplit := setIntegral_union (show Disjoint (Iic t) (Ioi t) from by
    rw [Set.disjoint_left]; intro x hx hy; exact (not_lt_of_ge hx) hy) measurableSet_Ioi hl hr
  rw [Iic_union_Ioi,setIntegral_univ] at hsplit
  rw [hsplit,setIntegral_congr_fun measurableSet_Iic (hill_exp_majorant_left a t),
    setIntegral_congr_fun measurableSet_Ioi (hill_exp_majorant_right a t),
    integral_const_mul,integral_const_mul,integral_exp_mul_Iic ha t,
    integral_exp_mul_Ioi (neg_lt_zero.mpr ha) t]
  simp only [neg_mul,Real.exp_neg]
  field_simp [ne_of_gt ha,ne_of_gt (Real.exp_pos (a*t))]; ring

theorem hill_green_kernel_row_measurable {u z : ℝ → ℝ} (hu : Continuous u)
    (hz : Continuous z) (W t : ℝ) : Measurable (hillGreenKernel u z W t) := by
  have he : hillGreenKernel u z W t = fun s => u (max t s)*z (min t s)/W := by
    funext s
    by_cases h : s≤t
    · rw [hillGreenKernel,ite_eq_left h,max_eq_left h,min_eq_right h]
    · have ht : t ≤ s := le_of_lt (lt_of_not_ge h)
      rw [hillGreenKernel,ite_eq_right h,max_eq_right ht,min_eq_left ht,mul_comm (z t) (u s)]
  rw [he]
  exact (((hu.comp (continuous_const.max continuous_id)).mul
    (hz.comp (continuous_const.min continuous_id))).div_const W).measurable

theorem hill_kernel_row_bound {K : ℝ → ℝ → ℝ} {C a : ℝ} (ha : 0<a)
    (hm : ∀ t, Measurable (K t))
    (hb : ∀ t s, |K t s|≤C*hillExpMajorant a t s) (t : ℝ) :
    Integrable (K t) ∧ (∫ s, |K t s|)≤2*C/a := by
  have hmaj := (hill_exp_majorant_integrable ha t).const_mul C
  have hi : Integrable (K t) := hmaj.mono' (hm t).aestronglyMeasurable
    (Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hb t s)
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫ s, C*hillExpMajorant a t s := integral_mono hi.abs hmaj (hb t)
    _ = _ := by rw [integral_const_mul,hill_exp_majorant_integral ha]; ring

noncomputable def hillGreenAction (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s, K t s*f s

theorem hill_kernel_bounded_source {K : ℝ → ℝ → ℝ} {C a B : ℝ} {f : ℝ → ℝ}
    (ha : 0<a) (hB : 0≤B) (hm : ∀ t, Measurable (K t)) (hf : Measurable f)
    (hb : ∀ t s, |K t s|≤C*hillExpMajorant a t s) (hfb : ∀ s, |f s|≤B) (t : ℝ) :
    Integrable (fun s => K t s*f s) ∧ |hillGreenAction K f t|≤(2*C/a)*B := by
  obtain ⟨hi,hr⟩ := hill_kernel_row_bound ha hm hb t
  have hmaj := hi.abs.mul_const B
  have hp (s : ℝ) : |K t s*f s|≤ |K t s| * B := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hfb s) (abs_nonneg _)
  have hj : Integrable (fun s => K t s*f s) := hmaj.mono'
    ((hm t).mul hf).aestronglyMeasurable (Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hp s)
  refine ⟨hj,?_⟩
  unfold hillGreenAction
  calc
    _ ≤ ∫ s, |K t s*f s| := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun s => K t s*f s)
    _ ≤ ∫ s, |K t s| * B := integral_mono hj.abs hmaj hp
    _ = (∫ s, |K t s|)*B := by rw [integral_mul_const]
    _ ≤ _ := mul_le_mul_of_nonneg_right hr hB

/-- Weighted Cauchy-Schwarz via an integrated quadratic inequality. -/
theorem hill_schur_row_square {k f : ℝ → ℝ} {M : ℝ} (hM : 0<M)
    (hk : Integrable k) (h1 : Integrable (fun s => k s*f s))
    (h2 : Integrable (fun s => |k s| * f s^2)) (hm : (∫ s, |k s|)≤M) :
    (∫ s, k s*f s)^2≤M*(∫ s, |k s| * f s^2) := by
  let y : ℝ := ∫ s, k s*f s
  have hp (s : ℝ) : 2*y*(k s*f s)≤(y^2/M) * |k s| +M*(|k s| * f s^2) := by
    rcases le_total 0 (k s) with hs | hs
    · rw [abs_of_nonneg hs]
      have hh := mul_nonneg hs (sq_nonneg (y-M*f s))
      by_contra! hbad
      have hbad' := mul_lt_mul_of_pos_right hbad hM
      have he : (y^2/M)*M=y^2 := by field_simp [ne_of_gt hM]
      rw [add_mul,show (y^2/M*k s)*M=(y^2/M*M)*k s by ring,he] at hbad'
      nlinarith
    · rw [abs_of_nonpos hs]
      have hh := mul_nonneg (neg_nonneg.mpr hs) (sq_nonneg (y+M*f s))
      by_contra! hbad
      have hbad' := mul_lt_mul_of_pos_right hbad hM
      have he : (y^2/M)*M=y^2 := by field_simp [ne_of_gt hM]
      rw [add_mul,show (y^2/M*(-k s))*M=(y^2/M*M)*(-k s) by ring,he] at hbad'
      nlinarith
  have hi := integral_mono (h1.const_mul (2*y)) ((hk.abs.const_mul (y^2/M)).add (h2.const_mul M)) hp
  change (∫ s, 2*y*(k s*f s)) ≤
    (∫ s, y^2/M*|k s| + M*(|k s| * f s^2)) at hi
  rw [integral_const_mul, integral_add (hk.abs.const_mul (y^2/M))
    (h2.const_mul M), integral_const_mul, integral_const_mul] at hi
  change 2*y*y≤(y^2/M)*(∫ s, |k s|)+M*(∫ s, |k s| * f s^2) at hi
  have hh := mul_le_mul_of_nonneg_left hm (div_nonneg (sq_nonneg y) hM.le)
  have he : y^2/M*M=y^2 := by field_simp [ne_of_gt hM]
  rw [he] at hh
  change y^2≤_
  nlinarith

/-- Full-line Schur inequality on the explicitly integrable class.
The product integrability and measurability hypotheses are displayed,
not identified with an already constructed L² operator domain. -/
theorem hill_schur_full_line {K : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {M : ℝ}
    (hM : 0<M) (hf : Integrable (fun s => f s^2))
    (hk : ∀ t, Integrable (K t)) (h1 : ∀ t, Integrable (fun s => K t s*f s))
    (h2 : ∀ t, Integrable (fun s => |K t s| * f s^2))
    (hr : ∀ t, (∫ s, |K t s|)≤M) (hcol : ∀ s, (∫ t, |K t s|)≤M)
    (hprod : Integrable (Function.uncurry (fun t s => |K t s| * f s^2)) (volume.prod volume))
    (hy : AEStronglyMeasurable (fun t => (hillGreenAction K f t)^2)) :
    Integrable (fun t => (hillGreenAction K f t)^2) ∧
      (∫ t, (hillGreenAction K f t)^2)≤M^2*(∫ s, f s^2) := by
  have hb (t : ℝ) : (hillGreenAction K f t)^2≤M*(∫ s, |K t s| * f s^2) :=
    hill_schur_row_square hM (hk t) (h1 t) (h2 t) (hr t)
  have hi : Integrable (fun t => ∫ s, |K t s| * f s^2) := hprod.integral_prod_left
  have hj : Integrable (fun t => (hillGreenAction K f t)^2) := (hi.const_mul M).mono' hy
    (Eventually.of_forall fun t => by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact hb t)
  have hh := integral_mono hj (hi.const_mul M) hb
  rw [integral_const_mul] at hh
  have hswap := integral_integral_swap hprod
  have houter : Integrable (fun s => ∫ t, |K t s| * f s^2) := hprod.integral_prod_right
  have hbound (s : ℝ) : (∫ t, |K t s| * f s^2)≤M*f s^2 := by
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hcol s) (sq_nonneg _)
  have hfin := integral_mono houter (hf.const_mul M) hbound
  rw [integral_const_mul] at hfin
  rw [hswap] at hh
  refine ⟨hj,?_⟩
  calc
    _ ≤ M*(∫ s, ∫ t, |K t s| * f s^2) := hh
    _ ≤ M*(M*(∫ s, f s^2)) := mul_le_mul_of_nonneg_left hfin hM.le
    _ = _ := by ring
theorem hill_hyperbolic_integrable_kernel {q : ℝ → ℝ} {E L : ℝ}
    (F : HillFrame q E) (hq : Function.Periodic q L) (hL : 0<L)
    (hD : 4<(F.y L+F.r L)^2) :
    ∃ u v z r : ℝ → ℝ, ∃ W a C : ℝ,
      HillSolution q E u v ∧ HillSolution q E z r ∧ W≠0 ∧ 0<a ∧ 0≤C ∧
      (∀ t, u t*r t-v t*z t=W) ∧
      (∀ t, Integrable (hillGreenKernel u z W t) ∧
        (∫ s, |hillGreenKernel u z W t s|)≤2*C/a) ∧
      (∀ s, Integrable (fun t => hillGreenKernel u z W t s) ∧
        (∫ t, |hillGreenKernel u z W t s|)≤2*C/a) := by
  obtain ⟨u,v,z,r,W,a,C,hu,hz,hW,ha,hC,hw,hb⟩ := hill_hyperbolic_global_kernel F hq hL hD
  have huc : Continuous u := continuous_iff_continuousAt.mpr fun t => (hu.1 t).continuousAt
  have hzc : Continuous z := continuous_iff_continuousAt.mpr fun t => (hz.1 t).continuousAt
  have hr := hill_kernel_row_bound ha (hill_green_kernel_row_measurable huc hzc W) hb
  refine ⟨u,v,z,r,W,a,C,hu,hz,hW,ha,hC,hw,hr,?_⟩
  intro s
  have he : (fun t => hillGreenKernel u z W t s)=hillGreenKernel u z W s :=
    funext fun t => hill_green_kernel_symmetric u z W t s
  refine ⟨?_,?_⟩
  · rw [he]
    exact (hr s).1
  · change (∫ t, |(fun x => hillGreenKernel u z W x s) t|) ≤ 2*C/a
    calc
      _ = ∫ t, |hillGreenKernel u z W s t| := by
        apply integral_congr_ae
        exact Eventually.of_forall fun t => congrArg abs (hill_green_kernel_symmetric u z W t s)
      _ ≤ _ := (hr s).2

end SAP

#print axioms SAP.hill_exp_majorant_left
#print axioms SAP.hill_exp_majorant_right
#print axioms SAP.hill_exp_majorant_integrable
#print axioms SAP.hill_exp_majorant_integral
#print axioms SAP.hill_green_kernel_row_measurable
#print axioms SAP.hill_kernel_row_bound
#print axioms SAP.hill_kernel_bounded_source
#print axioms SAP.hill_schur_row_square
#print axioms SAP.hill_schur_full_line
#print axioms SAP.hill_hyperbolic_integrable_kernel
