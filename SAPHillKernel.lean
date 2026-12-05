module
public import SAPHillGreen
@[expose] public section
open Set Filter MeasureTheory
open scoped Topology MeasureTheory
namespace SAP

/-! S012: global exponential Green-kernel estimates from genuine Bloch solutions. -/

theorem hill_bloch_weight_bound {u : ℝ → ℝ} {m L a : ℝ}
    (hL : L ≠ 0) (hu : Continuous u) (hp : ∀ t, u (t+L)=m*u t)
    (ha : Real.exp (a*L)*|m|=1) :
    ∃ C : ℝ, 0≤C ∧ ∀ t, |u t|≤C*Real.exp (-(a*t)) := by
  let g := fun t : ℝ => Real.exp (a*t)*|u t|
  have hg : Continuous g := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hu.abs
  have hgp : Function.Periodic g L := by
    intro t
    change Real.exp (a*(t+L))*|u (t+L)|=Real.exp (a*t)*|u t|
    rw [hp,abs_mul,show a*(t+L)=a*t+a*L by ring,Real.exp_add]
    calc
      _ = Real.exp (a*t)*(Real.exp (a*L)*|m|)*|u t| := by ring
      _ = _ := by rw [ha,mul_one]
  obtain ⟨C,hC,hb⟩ := hill_periodic_potential_bound g L hL hg hgp
  refine ⟨C,hC,fun t => ?_⟩
  have h := le_trans (le_abs_self (g t)) (hb t)
  change Real.exp (a*t)*|u t|≤C at h
  have hh := mul_le_mul_of_nonneg_right h (Real.exp_pos (-(a*t))).le
  rw [show Real.exp (a*t)*|u t| *Real.exp (-(a*t))=|u t| by
    calc
      _ = |u t| *(Real.exp (a*t)*Real.exp (-(a*t))) := by ring
      _ = |u t| := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]] at hh
  exact hh

theorem hill_bloch_rate {m n L : ℝ} (hL : 0<L) (hm : 0 < |m|)
    (hm1 : |m|<1) (hmn : m*n=1) :
    ∃ a : ℝ, 0<a ∧ Real.exp (a*L)*|m|=1 ∧ Real.exp ((-a)*L)*|n|=1 := by
  let a := -Real.log |m| / L
  have hpos : 0<a := div_pos (neg_pos.mpr (Real.log_neg hm hm1)) hL
  have h1 : a*L= -Real.log |m| := by dsimp [a]; field_simp [ne_of_gt hL]
  have h2 : (-a)*L=Real.log |m| := by linarith
  have h3 : |m| * |n|=1 := by rw [← abs_mul,hmn,abs_one]
  refine ⟨a,hpos,?_,?_⟩
  · rw [h1,Real.exp_neg,Real.exp_log hm,inv_mul_cancel₀ (ne_of_gt hm)]
  · rw [h2,Real.exp_log hm,h3]

noncomputable def hillGreenKernel (u z : ℝ → ℝ) (W t s : ℝ) : ℝ :=
  if s≤t then u t*z s/W else z t*u s/W

theorem hill_green_kernel_symmetric (u z : ℝ → ℝ) (W t s : ℝ) :
    hillGreenKernel u z W t s=hillGreenKernel u z W s t := by
  unfold hillGreenKernel
  rcases lt_trichotomy s t with h | h | h
  · rw [ite_eq_left h.le,ite_eq_right (not_le.mpr h)]; ring
  · subst s
    rfl
  · rw [ite_eq_right (not_le.mpr h),ite_eq_left h.le]; ring

theorem hill_green_product_bound {u z : ℝ → ℝ} {a C D t s : ℝ}
    (hu : ∀ x, |u x|≤C*Real.exp (-(a*x)))
    (hz : ∀ x, |z x|≤D*Real.exp (a*x)) :
    |u t*z s|≤C*D*Real.exp (-(a*(t-s))) := by
  rw [abs_mul]
  calc
    _ ≤ (C*Real.exp (-(a*t)))*(D*Real.exp (a*s)) :=
      mul_le_mul (hu t) (hz s) (abs_nonneg _) (le_trans (abs_nonneg _) (hu t))
    _ = C*D*(Real.exp (-(a*t))*Real.exp (a*s)) := by ring
    _ = _ := by rw [← Real.exp_add,show -(a*t)+a*s= -(a*(t-s)) by ring]

theorem hill_green_kernel_bound {u z : ℝ → ℝ} {W a C D : ℝ}
    (hW : W≠0) (hu : ∀ x, |u x|≤C*Real.exp (-(a*x)))
    (hz : ∀ x, |z x|≤D*Real.exp (a*x)) (t s : ℝ) :
    |hillGreenKernel u z W t s|≤(C*D/|W|)*Real.exp (-(a*|t-s|)) := by
  have hWp : 0 < |W| := abs_pos.mpr hW
  by_cases h : s≤t
  · rw [hillGreenKernel,ite_eq_left h,abs_div,abs_of_nonneg (sub_nonneg.mpr h)]
    calc
      _ ≤ (C*D*Real.exp (-(a*(t-s))))/|W| :=
        div_le_div_of_nonneg_right (hill_green_product_bound hu hz) hWp.le
      _ = _ := by ring
  · rw [hill_green_kernel_symmetric u z W t s,hillGreenKernel,ite_eq_left (le_of_lt (lt_of_not_ge h)),abs_div]
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt (lt_of_not_ge h))),neg_sub]
    calc
      _ ≤ (C*D*Real.exp (-(a*(s-t))))/|W| :=
        div_le_div_of_nonneg_right (hill_green_product_bound hu hz) hWp.le
      _ = _ := by ring

theorem hill_hyperbolic_global_kernel {q : ℝ → ℝ} {E L : ℝ}
    (F : HillFrame q E) (hq : Function.Periodic q L) (hL : 0<L)
    (hD : 4<(F.y L+F.r L)^2) :
    ∃ u v z r : ℝ → ℝ, ∃ W a C : ℝ,
      HillSolution q E u v ∧ HillSolution q E z r ∧ W≠0 ∧ 0<a ∧ 0≤C ∧
      (∀ t, u t*r t-v t*z t=W) ∧
      ∀ t s, |hillGreenKernel u z W t s|≤C*Real.exp (-(a*|t-s|)) := by
  obtain ⟨m,n,hmn,hm,hm1,_,u,v,z,r,hu,hz,hup,hzp,hw⟩ := hill_hyperbolic_fundamental_pair F hq hD
  obtain ⟨a,ha,hmw,hnw⟩ := hill_bloch_rate hL hm hm1 hmn
  have huc : Continuous u := continuous_iff_continuousAt.mpr fun t => (hu.1 t).continuousAt
  have hzc : Continuous z := continuous_iff_continuousAt.mpr fun t => (hz.1 t).continuousAt
  obtain ⟨C,hC,hcu⟩ := hill_bloch_weight_bound (ne_of_gt hL) huc (fun t => (hup t).1) hmw
  obtain ⟨D,hDb,hcz⟩ := hill_bloch_weight_bound (ne_of_gt hL) hzc (fun t => (hzp t).1) hnw
  let W := u 0*r 0-v 0*z 0
  have hW : W≠0 := hw 0
  have hcz' : ∀ t, |z t|≤D*Real.exp (a*t) := by
    intro t
    simpa only [neg_mul,neg_neg] using hcz t
  refine ⟨u,v,z,r,W,a,C*D/|W|,hu,hz,hW,ha,div_nonneg (mul_nonneg hC hDb) (abs_nonneg _),?_,?_⟩
  · intro t
    exact (hill_wronskian hu hz 0 t).symm
  · exact hill_green_kernel_bound hW hcu hcz'
end SAP

#print axioms SAP.hill_bloch_weight_bound
#print axioms SAP.hill_bloch_rate
#print axioms SAP.hill_green_kernel_symmetric
#print axioms SAP.hill_green_product_bound
#print axioms SAP.hill_green_kernel_bound
#print axioms SAP.hill_hyperbolic_global_kernel
