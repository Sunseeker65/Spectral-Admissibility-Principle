module
public import SAPWeyl
@[expose] public section
open Set Filter MeasureTheory
open scoped Topology MeasureTheory
namespace SAP

/-! S010: Green identity and lower form bound on regular test functions.
The real differential expression acts on representatives; the closed
self-adjoint L² realization is not asserted by these results. -/
def HillJet2 (u v w : ℝ → ℝ) : Prop :=
  (∀ t, HasDerivAt u (v t) t) ∧ (∀ t, HasDerivAt v (w t) t) ∧ Continuous w

theorem hill_jet2_expression {u v w : ℝ → ℝ} (h : HillJet2 u v w)
    (q : ℝ → ℝ) (t : ℝ) : hillDifferential q u t= -w t-q t*u t := by
  have he : deriv u=v := funext fun t => (h.1 t).deriv
  unfold hillDifferential
  rw [he,(h.2.1 t).deriv]

theorem hill_green_deriv {u v w f g j : ℝ → ℝ}
    (hu : HillJet2 u v w) (hf : HillJet2 f g j) (q : ℝ → ℝ) (t : ℝ) :
    HasDerivAt (fun s => v s*f s-u s*g s)
      (u t*hillDifferential q f t-hillDifferential q u t*f t) t := by
  rw [hill_jet2_expression hu q t,hill_jet2_expression hf q t]
  exact (((hu.2.1 t).mul (hf.1 t)).sub ((hu.1 t).mul (hf.2.1 t))).congr_deriv (by ring)

theorem hill_green_identity {u v w f g j : ℝ → ℝ}
    (hu : HillJet2 u v w) (hf : HillJet2 f g j) {q : ℝ → ℝ}
    (hq : Continuous q) (a b : ℝ) :
    (∫ t in a..b, u t*hillDifferential q f t-hillDifferential q u t*f t)=
      (v b*f b-u b*g b)-(v a*f a-u a*g a) := by
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun t => (hu.1 t).continuousAt
  have hd : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf.1 t).continuousAt
  have h1 : Continuous (hillDifferential q u) := by
    have he : hillDifferential q u=fun t => -w t-q t*u t := funext (hill_jet2_expression hu q)
    rw [he]
    exact hu.2.2.neg.sub (hq.mul hc)
  have h2 : Continuous (hillDifferential q f) := by
    have he : hillDifferential q f=fun t => -j t-q t*f t := funext (hill_jet2_expression hf q)
    rw [he]
    exact hf.2.2.neg.sub (hq.mul hd)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hill_green_deriv hu hf q t) (((hc.mul h2).sub (h1.mul hd)).intervalIntegrable _ _)

theorem hill_form_symmetric {u v w f g j : ℝ → ℝ}
    (hu : HillJet2 u v w) (hf : HillJet2 f g j) {q : ℝ → ℝ}
    (hq : Continuous q) (a b : ℝ) (hua : u a=0) (hub : u b=0)
    (hfa : f a=0) (hfb : f b=0) :
    (∫ t in a..b, u t*hillDifferential q f t-hillDifferential q u t*f t)=0 := by
  rw [hill_green_identity hu hf hq a b,hua,hub,hfa,hfb]
  ring

theorem hill_energy_form_identity {u v w : ℝ → ℝ} (hu : HillJet2 u v w)
    {q : ℝ → ℝ} (hq : Continuous q) (a b : ℝ) (ha : u a=0) (hb : u b=0) :
    (∫ t in a..b, u t*hillDifferential q u t) = ∫ t in a..b, (v t)^2-q t*(u t)^2 := by
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun t => (hu.1 t).continuousAt
  have hv : Continuous v := continuous_iff_continuousAt.mpr fun t => (hu.2.1 t).continuousAt
  have hd : Continuous (hillDifferential q u) := by
    have he : hillDifferential q u=fun t => -w t-q t*u t := funext (hill_jet2_expression hu q)
    rw [he]
    exact hu.2.2.neg.sub (hq.mul hc)
  have h1 : Continuous (fun t => (v t)^2-q t*(u t)^2) := (hv.pow 2).sub (hq.mul (hc.pow 2))
  have h2 : Continuous (fun t => u t*hillDifferential q u t) := hc.mul hd
  have hder (t : ℝ) : HasDerivAt (fun t => u t*v t)
      ((v t)^2-q t*(u t)^2-u t*hillDifferential q u t) t := by
    rw [hill_jet2_expression hu q t]
    exact ((hu.1 t).mul (hu.2.1 t)).congr_deriv (by ring)
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=b)
    (fun t _ => hder t) ((h1.sub h2).intervalIntegrable a b)
  rw [intervalIntegral.integral_sub (h1.intervalIntegrable a b) (h2.intervalIntegrable a b),ha,hb] at hh
  linarith

theorem hill_energy_form_lower {u v w : ℝ → ℝ} (hu : HillJet2 u v w)
    {q : ℝ → ℝ} (hq : Continuous q) {a b Q : ℝ} (hab : a≤b)
    (ha : u a=0) (hb : u b=0) (hQ : ∀ t, q t≤Q) :
    (∫ t in a..b, -Q*(u t)^2) ≤ ∫ t in a..b, u t*hillDifferential q u t := by
  rw [hill_energy_form_identity hu hq a b ha hb]
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun t => (hu.1 t).continuousAt
  have hv : Continuous v := continuous_iff_continuousAt.mpr fun t => (hu.2.1 t).continuousAt
  apply intervalIntegral.integral_mono_on hab ((continuous_const.mul (hc.pow 2)).intervalIntegrable a b)
    (((hv.pow 2).sub (hq.mul (hc.pow 2))).intervalIntegrable a b)
  intro t _
  change -Q * (u t)^2 ≤ (v t)^2 - q t * (u t)^2
  nlinarith [mul_nonneg (sub_nonneg.mpr (hQ t)) (sq_nonneg (u t)),sq_nonneg (v t)]

/-- The form bound holds uniformly for a continuous periodic potential. -/
theorem hill_periodic_energy_form_lower (q : ℝ → ℝ) (L : ℝ) (hL : L≠0)
    (hq : Continuous q) (hp : Function.Periodic q L) :
    ∃ Q : ℝ, 0≤Q ∧ ∀ u v w : ℝ → ℝ, HillJet2 u v w →
      ∀ a b : ℝ, a≤b → u a=0 → u b=0 →
      (∫ t in a..b, -Q*(u t)^2) ≤ ∫ t in a..b, u t*hillDifferential q u t := by
  obtain ⟨Q,hQ,hbound⟩ := hill_periodic_potential_bound q L hL hq hp
  exact ⟨Q,hQ,fun u v w h a b hab ha hb =>
    hill_energy_form_lower h hq hab ha hb (fun t => (le_abs_self _).trans (hbound t))⟩

/-- A normalized approximate eigenvector rules out a bounded left inverse
on a normed space. No claim of self-adjointness is needed. -/
theorem hill_approximate_inverse_obstruction {X : Type*} [NormedAddCommGroup X]
    (T : X → X) (x : ℕ → X) (hunit : ∀ n, ‖x n‖=1)
    (hres : Tendsto (fun n => ‖T (x n)‖) atTop (𝓝 0)) :
    ¬ ∃ C : ℝ, 0≤C ∧ ∀ n, ‖x n‖≤C*‖T (x n)‖ := by
  rintro ⟨C,hC,hb⟩
  have ht : Tendsto (fun n => C*‖T (x n)‖) atTop (𝓝 (C*0)) := tendsto_const_nhds.mul hres
  have hh : (1:ℝ)≤C*0 := ge_of_tendsto ht (Eventually.of_forall fun n => by
    calc
      (1:ℝ) = ‖x n‖ := (hunit n).symm
      _ ≤ C * ‖T (x n)‖ := hb n)
  exact (not_le_of_gt (show (0 : ℝ) < 1 by norm_num)) (by simpa only [mul_zero] using hh)

end SAP

#print axioms SAP.hill_jet2_expression
#print axioms SAP.hill_green_deriv
#print axioms SAP.hill_green_identity
#print axioms SAP.hill_form_symmetric
#print axioms SAP.hill_energy_form_identity
#print axioms SAP.hill_energy_form_lower
#print axioms SAP.hill_periodic_energy_form_lower
#print axioms SAP.hill_approximate_inverse_obstruction
