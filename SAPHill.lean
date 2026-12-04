module

public import SAPSpectral

@[expose] public section

open Filter MeasureTheory
open scoped Topology MeasureTheory
namespace SAP

/-! S005. Actual Hill solutions and transfer matrices. Global existence of
normalized frames and continuous dependence on energy remain explicit open
obligations. No identification with the operator spectrum is assumed proved. -/

def HillSolution (q : ℝ → ℝ) (E : ℝ) (y p : ℝ → ℝ) : Prop :=
  (∀ t, HasDerivAt y (p t) t) ∧
  (∀ t, HasDerivAt p (-(E+q t)*y t) t)

structure HillFrame (q : ℝ → ℝ) (E : ℝ) where
  y : ℝ → ℝ
  p : ℝ → ℝ
  z : ℝ → ℝ
  r : ℝ → ℝ
  first : HillSolution q E y p
  second : HillSolution q E z r
  y0 : y 0 = 1
  p0 : p 0 = 0
  z0 : z 0 = 0
  r0 : r 0 = 1

theorem hill_wronskian {q : ℝ → ℝ} {E : ℝ} {y p z r : ℝ → ℝ}
    (h : HillSolution q E y p) (g : HillSolution q E z r) (s t : ℝ) :
    y s*r s-p s*z s=y t*r t-p t*z t := by
  have hd (x : ℝ) : HasDerivAt (fun x => y x*r x-p x*z x) 0 x := by
    exact (((h.1 x).mul (g.2 x)).sub ((h.2 x).mul (g.1 x))).congr_deriv (by ring)
  exact is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) s t

theorem hill_frame_det {q : ℝ → ℝ} {E : ℝ} (F : HillFrame q E) (t : ℝ) :
    F.y t*F.r t-F.z t*F.p t=1 := by
  have h := hill_wronskian F.first F.second 0 t
  rw [F.y0,F.p0,F.z0,F.r0] at h
  linarith

theorem hill_solution_coordinates {q : ℝ → ℝ} {E : ℝ} (F : HillFrame q E)
    {y p : ℝ → ℝ} (h : HillSolution q E y p) (t : ℝ) :
    y t=y 0*F.y t+p 0*F.z t ∧ p t=y 0*F.p t+p 0*F.r t := by
  have hA := hill_wronskian h F.second 0 t
  have hB := hill_wronskian F.first h 0 t
  rw [F.z0,F.r0] at hA
  rw [F.y0,F.p0] at hB
  have ha : y 0=y t*F.r t-p t*F.z t := by linarith
  have hb : p 0=F.y t*p t-F.p t*y t := by linarith
  rw [ha,hb]
  constructor
  · linear_combination -y t*(hill_frame_det F t)
  · linear_combination -p t*(hill_frame_det F t)

theorem hill_solution_unique {q : ℝ → ℝ} {E : ℝ} (F : HillFrame q E)
    {y p z r : ℝ → ℝ} (h : HillSolution q E y p) (g : HillSolution q E z r)
    (hy : y 0=z 0) (hp : p 0=r 0) : y=z ∧ p=r := by
  constructor
  · funext t
    rw [(hill_solution_coordinates F h t).1,(hill_solution_coordinates F g t).1,hy,hp]
  · funext t
    rw [(hill_solution_coordinates F h t).2,(hill_solution_coordinates F g t).2,hy,hp]

theorem hill_linear_solution {q : ℝ → ℝ} {E : ℝ} {y p z r : ℝ → ℝ}
    (h : HillSolution q E y p) (g : HillSolution q E z r) (A B : ℝ) :
    HillSolution q E (fun t => A*y t+B*z t) (fun t => A*p t+B*r t) := by
  constructor
  · intro t
    exact ((h.1 t).const_mul A).add ((g.1 t).const_mul B)
  · intro t
    exact (((h.2 t).const_mul A).add ((g.2 t).const_mul B)).congr_deriv (by ring)

theorem hill_shift_solution {q : ℝ → ℝ} {E L : ℝ} {y p : ℝ → ℝ}
    (hq : ∀ t, q (t+L)=q t) (h : HillSolution q E y p) :
    HillSolution q E (fun t => y (t+L)) (fun t => p (t+L)) := by
  constructor
  · intro t
    simpa [Function.comp_def] using (h.1 (t+L)).comp t ((hasDerivAt_id t).add_const L)
  · intro t
    simpa [Function.comp_def, hq t] using (h.2 (t+L)).comp t ((hasDerivAt_id t).add_const L)

theorem hill_period_transfer {q : ℝ → ℝ} {E L : ℝ} (F : HillFrame q E)
    (hq : ∀ t, q (t+L)=q t) {y p : ℝ → ℝ} (h : HillSolution q E y p) (t : ℝ) :
    y (t+L)=y L*F.y t+p L*F.z t ∧
    p (t+L)=y L*F.p t+p L*F.r t := by
  simpa only [zero_add] using hill_solution_coordinates F (hill_shift_solution hq h) t

theorem hill_frame_period {q : ℝ → ℝ} {E L : ℝ} (F : HillFrame q E)
    (hq : ∀ t, q (t+L)=q t) (t : ℝ) :
    F.y (t+L)=F.y t*F.y L+F.z t*F.p L ∧
    F.z (t+L)=F.y t*F.z L+F.z t*F.r L ∧
    F.p (t+L)=F.p t*F.y L+F.r t*F.p L ∧
    F.r (t+L)=F.p t*F.z L+F.r t*F.r L := by
  obtain ⟨h1,h2⟩ := hill_period_transfer F hq F.first t
  obtain ⟨h3,h4⟩ := hill_period_transfer F hq F.second t
  exact ⟨by linear_combination h1,by linear_combination h3,
    by linear_combination h2,by linear_combination h4⟩

theorem hill_monodromy_covariance_iff {q : ℝ → ℝ} {E : ℝ}
    (F : HillFrame q E) (L : ℝ) :
    (∃ u v w, QuantumCovariance (F.y L) (F.z L) (F.p L) (F.r L) u v w) ↔
    (F.y L+F.r L)^2<4 ∨
    (F.y L=1 ∧ F.z L=0 ∧ F.p L=0 ∧ F.r L=1) ∨
    (F.y L= -1 ∧ F.z L=0 ∧ F.p L=0 ∧ F.r L= -1) := by
  exact uncertainty_covariance_admissible_iff _ _ _ _ (hill_frame_det F L)

theorem hill_hyperbolic_no_covariance {q : ℝ → ℝ} {E : ℝ}
    (F : HillFrame q E) (L : ℝ) (h : 4<(F.y L+F.r L)^2) :
    ¬ ∃ u v w, QuantumCovariance (F.y L) (F.z L) (F.p L) (F.r L) u v w := by
  intro hc
  rcases (hill_monodromy_covariance_iff F L).mp hc with ht | ⟨ha,_,_,hd⟩ | ⟨ha,_,_,hd⟩
  · linarith
  · rw [ha,hd] at h
    norm_num at h
  · rw [ha,hd] at h
    norm_num at h

/-- No gap at nonnegative energy, conditional on continuous dependence of
normalized Hill frames and extraction of a.e. covariances from a field state. -/
theorem hill_nonnegative_discriminant (q : ℝ → ℝ) (F : ∀ E : ℝ, HillFrame q E)
    (L : ℝ) (ha : Continuous (fun E => (F E).y L))
    (hd : Continuous (fun E => (F E).r L))
    (hcov : ∀ᵐ E ∂(volume : Measure ℝ), 0<E → ∃ u v w,
      QuantumCovariance ((F E).y L) ((F E).z L) ((F E).p L) ((F E).r L) u v w) :
    ∀ E, 0≤E → ((F E).y L+(F E).r L)^2≤4 := by
  apply spectral_nonnegative_energy_bound _ _ ha hd
  exact spectral_positive_energy_ae _ _ _ _ ha hd (fun E => hill_frame_det (F E) L) hcov

/-- Actual normalized Hill frames agree, without any choice of coordinates. -/
theorem hill_frames_agree {q : ℝ → ℝ} {E : ℝ} (F G : HillFrame q E) :
    F.y=G.y ∧ F.p=G.p ∧ F.z=G.z ∧ F.r=G.r := by
  obtain ⟨h1,h2⟩ := hill_solution_unique F F.first G.first (F.y0.trans G.y0.symm) (F.p0.trans G.p0.symm)
  obtain ⟨h3,h4⟩ := hill_solution_unique F F.second G.second (F.z0.trans G.z0.symm) (F.r0.trans G.r0.symm)
  exact ⟨h1,h2,h3,h4⟩

end SAP

#print axioms SAP.hill_wronskian
#print axioms SAP.hill_frame_det
#print axioms SAP.hill_solution_coordinates
#print axioms SAP.hill_solution_unique
#print axioms SAP.hill_linear_solution
#print axioms SAP.hill_shift_solution
#print axioms SAP.hill_period_transfer
#print axioms SAP.hill_frame_period
#print axioms SAP.hill_monodromy_covariance_iff
#print axioms SAP.hill_hyperbolic_no_covariance
#print axioms SAP.hill_nonnegative_discriminant
#print axioms SAP.hill_frames_agree
