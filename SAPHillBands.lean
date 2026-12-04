module

public import SAPHillExistence

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology MeasureTheory
namespace SAP

/-! S007: Floquet multipliers and the quasi-periodic differential boundary
problem. The identification with the spectrum of a closed self-adjoint L²
operator is a separate obligation, not part of the definitions below. -/

def HillEigenvector {𝕜 : Type*} [Field 𝕜] (a b c d m x y : 𝕜) : Prop :=
  (x ≠ 0 ∨ y ≠ 0) ∧ a*x+b*y=m*x ∧ c*x+d*y=m*y

theorem hill_eigenvector_characteristic {𝕜 : Type*} [Field 𝕜]
    {a b c d m x y : 𝕜} (h : HillEigenvector a b c d m x y) :
    m^2-(a+d)*m+(a*d-b*c)=0 := by
  obtain ⟨hn,hx,hy⟩ := h
  have h1 : (m^2-(a+d)*m+(a*d-b*c))*x=0 := by
    linear_combination (d-m)*hx-b*hy
  have h2 : (m^2-(a+d)*m+(a*d-b*c))*y=0 := by
    linear_combination (a-m)*hy-c*hx
  rcases hn with hn | hn
  · exact (mul_eq_zero.mp h1).resolve_right hn
  · exact (mul_eq_zero.mp h2).resolve_right hn

theorem hill_characteristic_eigenvector {𝕜 : Type*} [Field 𝕜]
    {a b c d m : 𝕜} (h : m^2-(a+d)*m+(a*d-b*c)=0) :
    ∃ x y, HillEigenvector a b c d m x y := by
  by_cases hb : b=0
  · by_cases hc : c=0
    · have hfac : (m-a)*(m-d)=0 := by rw [hb,hc] at h; linear_combination h
      rcases mul_eq_zero.mp hfac with ha | hd
      · have hm : m=a := sub_eq_zero.mp ha
        exact ⟨1,0,Or.inl one_ne_zero,by simp [hm],by simp [hc]⟩
      · have hm : m=d := sub_eq_zero.mp hd
        exact ⟨0,1,Or.inr one_ne_zero,by simp [hb],by simp [hm]⟩
    · refine ⟨m-d,c,Or.inr hc,?_,?_⟩
      · linear_combination -h
      · ring
  · refine ⟨b,m-a,Or.inl hb,?_,?_⟩
    · ring
    · linear_combination -h

theorem hill_real_multiplier_iff {a b c d m : ℝ} (hd : a*d-b*c=1) :
    (∃ x y, HillEigenvector a b c d m x y) ↔ m^2-(a+d)*m+1=0 := by
  constructor
  · rintro ⟨x,y,h⟩
    simpa only [hd] using hill_eigenvector_characteristic h
  · intro h
    apply hill_characteristic_eigenvector
    simpa only [hd] using h

theorem hill_complex_multiplier_iff {a b c d : ℝ} (hd : a*d-b*c=1) (m : ℂ) :
    (∃ x y : ℂ, HillEigenvector (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ) m x y) ↔
      m^2-((a+d : ℝ) : ℂ)*m+1=0 := by
  have hc : (a : ℂ)*(d : ℂ)-(b : ℂ)*(c : ℂ)=1 := by exact_mod_cast hd
  constructor
  · rintro ⟨x,y,h⟩
    simpa only [hc,Complex.ofReal_add] using hill_eigenvector_characteristic h
  · intro h
    apply hill_characteristic_eigenvector
    simpa only [hc,Complex.ofReal_add] using h

/-- Unit modulus is expressed through real and imaginary components. -/
def HillUnitMultiplier (m : ℂ) : Prop := m.re^2+m.im^2=1

theorem hill_multiplier_real_imag (D : ℝ) (m : ℂ) :
    m^2-(D : ℂ)*m+1=0 ↔
      m.re^2-m.im^2-D*m.re+1=0 ∧ (2*m.re-D)*m.im=0 := by
  constructor
  · intro h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    simp [pow_two,Complex.mul_re] at hr
    simp [pow_two,Complex.mul_im] at hi
    exact ⟨by linear_combination hr,by linear_combination hi⟩
  · rintro ⟨hr,hi⟩
    apply Complex.ext
    · simp [pow_two,Complex.mul_re]
      linear_combination hr
    · simp [pow_two,Complex.mul_im]
      linear_combination hi

theorem hill_unit_multiplier_trace {D : ℝ} {m : ℂ}
    (h : m^2-(D : ℂ)*m+1=0) (hu : HillUnitMultiplier m) : D=2*m.re := by
  obtain ⟨hr,hi⟩ := (hill_multiplier_real_imag D m).mp h
  unfold HillUnitMultiplier at hu
  rcases mul_eq_zero.mp hi with he | he
  · linarith
  · have hs : m.re^2=1 := by rw [he] at hu; nlinarith
    have hn : m.re≠0 := by intro hz; rw [hz] at hs; norm_num at hs
    have hh : (D-2*m.re)*m.re=0 := by rw [he] at hr; nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hn)

theorem hill_unit_root_iff (D : ℝ) :
    (∃ m : ℂ, HillUnitMultiplier m ∧ m^2-(D : ℂ)*m+1=0) ↔ D^2≤4 := by
  constructor
  · rintro ⟨m,hu,h⟩
    rw [hill_unit_multiplier_trace h hu]
    unfold HillUnitMultiplier at hu
    nlinarith [sq_nonneg m.im]
  · intro h
    have hrad : 0≤1-(D/2)^2 := by nlinarith
    let m : ℂ := ⟨D/2, Real.sqrt (1-(D/2)^2)⟩
    have hs := Real.sq_sqrt hrad
    refine ⟨m,?_,(hill_multiplier_real_imag D m).mpr ⟨?_,?_⟩⟩
    · change (D/2)^2+(Real.sqrt (1-(D/2)^2))^2=1
      linarith
    · change (D/2)^2-(Real.sqrt (1-(D/2)^2))^2-D*(D/2)+1=0
      nlinarith
    · change (2*(D/2)-D)*Real.sqrt (1-(D/2)^2)=0
      ring

theorem hill_real_root_iff (D : ℝ) :
    (∃ m : ℝ, m^2-D*m+1=0) ↔ 4≤D^2 := by
  constructor
  · rintro ⟨m,h⟩
    nlinarith [sq_nonneg (2*m-D)]
  · intro h
    have hr : 0≤D^2-4 := by linarith
    refine ⟨(D+Real.sqrt (D^2-4))/2,?_⟩
    nlinarith [Real.sq_sqrt hr]

theorem hill_hyperbolic_real_roots (D : ℝ) (h : 4<D^2) :
    ∃ m n : ℝ, m^2-D*m+1=0 ∧ n^2-D*n+1=0 ∧ m*n=1 ∧ m≠n := by
  have hr : 0<D^2-4 := by linarith
  have hs := Real.sq_sqrt hr.le
  have hp := Real.sqrt_pos.2 hr
  refine ⟨(D+Real.sqrt (D^2-4))/2,(D-Real.sqrt (D^2-4))/2,?_,?_,?_,?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · intro he
    linarith

theorem hill_edge_root {D m : ℝ} (hD : D^2=4) (hm : m^2-D*m+1=0) :
    m=D/2 := by
  have hs : (2*m-D)^2=0 := by nlinarith
  have hz : 2*m-D=0 := by
    rw [pow_two] at hs
    exact (mul_eq_zero.mp hs).elim id id
  linarith

/-- Complex solutions are represented by their two actual real solutions. -/
def HillComplexSolution (q : ℝ → ℝ) (E : ℝ) (u v : ℝ → ℂ) : Prop :=
  HillSolution q E (fun t => (u t).re) (fun t => (v t).re) ∧
  HillSolution q E (fun t => (u t).im) (fun t => (v t).im)

def HillBlochSolution (q : ℝ → ℝ) (E L : ℝ) (m : ℂ) : Prop :=
  ∃ u v : ℝ → ℂ, HillComplexSolution q E u v ∧
    (u 0≠0 ∨ v 0≠0) ∧ ∀ t, u (t+L)=m*u t ∧ v (t+L)=m*v t

theorem hill_complex_coordinates {q : ℝ → ℝ} {E : ℝ} (F : HillFrame q E)
    {u v : ℝ → ℂ} (h : HillComplexSolution q E u v) (t : ℝ) :
    u t=u 0*(F.y t : ℂ)+v 0*(F.z t : ℂ) ∧
    v t=u 0*(F.p t : ℂ)+v 0*(F.r t : ℂ) := by
  obtain ⟨hy,hp⟩ := hill_solution_coordinates F h.1 t
  obtain ⟨hz,hr⟩ := hill_solution_coordinates F h.2 t
  constructor <;> apply Complex.ext
  · simpa [Complex.add_re,Complex.mul_re] using hy
  · simpa [Complex.add_im,Complex.mul_im] using hz
  · simpa [Complex.add_re,Complex.mul_re] using hp
  · simpa [Complex.add_im,Complex.mul_im] using hr

theorem hill_complex_linear_solution {q : ℝ → ℝ} {E : ℝ} (F : HillFrame q E) (x y : ℂ) :
    HillComplexSolution q E (fun t => x*(F.y t : ℂ)+y*(F.z t : ℂ))
      (fun t => x*(F.p t : ℂ)+y*(F.r t : ℂ)) := by
  constructor
  · simpa [Complex.add_re,Complex.mul_re] using hill_linear_solution F.first F.second x.re y.re
  · simpa [Complex.add_im,Complex.mul_im] using hill_linear_solution F.first F.second x.im y.im

theorem hill_bloch_multiplier_iff {q : ℝ → ℝ} {E L : ℝ} (F : HillFrame q E)
    (hq : Function.Periodic q L) (m : ℂ) :
    HillBlochSolution q E L m ↔ m^2-((F.y L+F.r L : ℝ) : ℂ)*m+1=0 := by
  rw [← hill_complex_multiplier_iff (hill_frame_det F L) m]
  constructor
  · rintro ⟨u,v,h,hn,hp⟩
    obtain ⟨hu,hv⟩ := hill_complex_coordinates F h L
    obtain ⟨hu',hv'⟩ := hp 0
    rw [zero_add] at hu' hv'
    exact ⟨u 0,v 0,hn,by linear_combination hu'-hu,by linear_combination hv'-hv⟩
  · rintro ⟨x,y,hn,hx,hy⟩
    refine ⟨fun t => x*(F.y t : ℂ)+y*(F.z t : ℂ),
      fun t => x*(F.p t : ℂ)+y*(F.r t : ℂ),hill_complex_linear_solution F x y,?_,?_⟩
    · simpa [F.y0,F.z0,F.p0,F.r0] using hn
    · intro t
      obtain ⟨h1,h2,h3,h4⟩ := hill_frame_period F hq t
      constructor
      · dsimp only
        rw [h1,h2]
        push_cast
        linear_combination (F.y t : ℂ)*hx+(F.z t : ℂ)*hy
      · dsimp only
        rw [h3,h4]
        push_cast
        linear_combination (F.p t : ℂ)*hx+(F.r t : ℂ)*hy

/-- This is the union of unit-Floquet differential boundary eigenvalues,
not yet the spectrum of an operator on L²(ℝ). -/
def HillBlochBand (q : ℝ → ℝ) (L E : ℝ) : Prop :=
  ∃ m : ℂ, HillUnitMultiplier m ∧ HillBlochSolution q E L m

theorem hill_bloch_band_iff {q : ℝ → ℝ} {E L : ℝ} (F : HillFrame q E)
    (hq : Function.Periodic q L) : HillBlochBand q L E ↔ (F.y L+F.r L)^2≤4 := by
  unfold HillBlochBand
  simpa only [hill_bloch_multiplier_iff F hq] using hill_unit_root_iff (F.y L+F.r L)

theorem hill_periodic_boundary_iff {q : ℝ → ℝ} {E L : ℝ} (F : HillFrame q E)
    (hq : Function.Periodic q L) : HillBlochSolution q E L 1 ↔ F.y L+F.r L=2 := by
  rw [hill_bloch_multiplier_iff F hq]
  constructor
  · intro h
    have hr := ((hill_multiplier_real_imag (F.y L+F.r L) _).mp h).1
    norm_num at hr
    linarith
  · intro h
    rw [h]
    norm_num

theorem hill_antiperiodic_boundary_iff {q : ℝ → ℝ} {E L : ℝ} (F : HillFrame q E)
    (hq : Function.Periodic q L) : HillBlochSolution q E L (-1) ↔ F.y L+F.r L= -2 := by
  rw [hill_bloch_multiplier_iff F hq]
  constructor
  · intro h
    have hr := ((hill_multiplier_real_imag (F.y L+F.r L) _).mp h).1
    norm_num at hr
    linarith
  · intro h
    rw [h]
    norm_num

/-- Two independent eigenvectors with the same multiplier force scalar
monodromy. Thus a non-scalar edge cannot have a two-dimensional eigenspace. -/
theorem hill_two_eigenvectors_scalar {𝕜 : Type*} [Field 𝕜]
    {a b c d m x y z w : 𝕜} (h : HillEigenvector a b c d m x y)
    (g : HillEigenvector a b c d m z w) (hi : x*w-y*z≠0) :
    a=m ∧ b=0 ∧ c=0 ∧ d=m := by
  obtain ⟨_,h1,h2⟩ := h
  obtain ⟨_,g1,g2⟩ := g
  have ha : (a-m)*(x*w-y*z)=0 := by linear_combination w*h1-y*g1
  have hb : b*(x*w-y*z)=0 := by linear_combination x*g1-z*h1
  have hc : c*(x*w-y*z)=0 := by linear_combination w*h2-y*g2
  have hd : (d-m)*(x*w-y*z)=0 := by linear_combination x*g2-z*h2
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_right hi),
    (mul_eq_zero.mp hb).resolve_right hi,(mul_eq_zero.mp hc).resolve_right hi,
    sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right hi)⟩

theorem hill_scalar_two_eigenvectors {𝕜 : Type*} [Field 𝕜]
    {a b c d m : 𝕜} (h : a=m ∧ b=0 ∧ c=0 ∧ d=m) :
    ∃ x y z w, HillEigenvector a b c d m x y ∧ HillEigenvector a b c d m z w ∧ x*w-y*z≠0 := by
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h
  exact ⟨1,0,0,1,⟨Or.inl one_ne_zero,by simp,by simp⟩,
    ⟨Or.inr one_ne_zero,by simp,by simp⟩,by simp⟩

theorem hill_bloch_band_closed (q : ℝ → ℝ) (L : ℝ) (hL : L≠0)
    (hq : Continuous q) (hp : Function.Periodic q L) : IsClosed {E | HillBlochBand q L E} := by
  obtain ⟨hy,_,_,hr⟩ := hill_periodic_family_joint q L hL hq hp
  have he : Continuous (fun E : ℝ => (E,L)) := continuous_id.prodMk continuous_const
  have ht : Continuous (fun E => ((hillPeriodicFrame q E L hL hq hp).y L+
      (hillPeriodicFrame q E L hL hq hp).r L)^2) := ((hy.comp he).add (hr.comp he)).pow 2
  have hs : {E | HillBlochBand q L E} = {E | ((hillPeriodicFrame q E L hL hq hp).y L+
      (hillPeriodicFrame q E L hL hq hp).r L)^2≤4} := by
    ext E
    exact hill_bloch_band_iff (hillPeriodicFrame q E L hL hq hp) hp
  rw [hs]
  exact isClosed_le ht continuous_const

theorem hill_covariance_forces_bloch_halfline (q : ℝ → ℝ) (L : ℝ) (hL : L≠0)
    (hq : Continuous q) (hp : Function.Periodic q L)
    (hcov : ∀ᵐ E ∂(volume : Measure ℝ), 0<E →
      ∃ u v w, QuantumCovariance ((hillPeriodicFrame q E L hL hq hp).y L)
        ((hillPeriodicFrame q E L hL hq hp).z L) ((hillPeriodicFrame q E L hL hq hp).p L)
        ((hillPeriodicFrame q E L hL hq hp).r L) u v w) :
    ∀ E, 0≤E → HillBlochBand q L E := by
  intro E hE
  exact (hill_bloch_band_iff (hillPeriodicFrame q E L hL hq hp) hp).mpr
    (hill_periodic_nonnegative_discriminant q L hL hq hp hcov E hE)


/-- Global periodic solutions are exactly the global solutions satisfying the
quasi-periodic Cauchy boundary conditions on one period. No operator domain
or spectral theorem is assumed. -/
theorem hill_complex_endpoint_transfer {q : ℝ → ℝ} {E L : ℝ} (F : HillFrame q E)
    (hq : Function.Periodic q L) {u v : ℝ → ℂ} (h : HillComplexSolution q E u v)
    (m : ℂ) (hu : u L=m*u 0) (hv : v L=m*v 0) :
    ∀ t, u (t+L)=m*u t ∧ v (t+L)=m*v t := by
  intro t
  obtain ⟨h1,h2,h3,h4⟩ := hill_frame_period F hq t
  obtain ⟨h5,h6⟩ := hill_complex_coordinates F h L
  obtain ⟨h7,h8⟩ := hill_complex_coordinates F h t
  obtain ⟨h9,h10⟩ := hill_complex_coordinates F h (t+L)
  constructor
  · rw [h9,h7,h1,h2]
    push_cast
    linear_combination (F.y t : ℂ)*(hu-h5)+(F.z t : ℂ)*(hv-h6)
  · rw [h10,h8,h3,h4]
    push_cast
    linear_combination (F.p t : ℂ)*(hu-h5)+(F.r t : ℂ)*(hv-h6)

theorem hill_bloch_endpoint_iff {q : ℝ → ℝ} {E L : ℝ} (F : HillFrame q E)
    (hq : Function.Periodic q L) (m : ℂ) : HillBlochSolution q E L m ↔
    ∃ u v : ℝ → ℂ, HillComplexSolution q E u v ∧ (u 0≠0 ∨ v 0≠0) ∧
      u L=m*u 0 ∧ v L=m*v 0 := by
  constructor
  · rintro ⟨u,v,h,hn,hp⟩
    exact ⟨u,v,h,hn,by simpa only [zero_add] using hp 0⟩
  · rintro ⟨u,v,h,hn,hu,hv⟩
    exact ⟨u,v,h,hn,hill_complex_endpoint_transfer F hq h m hu hv⟩

def hillCauchyNormSq (u v : ℝ → ℂ) (t : ℝ) : ℝ :=
  (u t).re^2+(u t).im^2+(v t).re^2+(v t).im^2

theorem hill_unit_bloch_norm_periodic {u v : ℝ → ℂ} {L : ℝ} {m : ℂ}
    (hm : HillUnitMultiplier m) (hp : ∀ t, u (t+L)=m*u t ∧ v (t+L)=m*v t) :
    Function.Periodic (hillCauchyNormSq u v) L := by
  intro t
  obtain ⟨hu,hv⟩ := hp t
  unfold hillCauchyNormSq
  rw [hu,hv]
  simp only [Complex.mul_re,Complex.mul_im]
  unfold HillUnitMultiplier at hm
  linear_combination ((u t).re^2+(u t).im^2+(v t).re^2+(v t).im^2)*hm

/-- A unit-Floquet state supplies a nonzero globally bounded Cauchy solution,
a necessary ingredient for a Weyl-sequence construction. -/
theorem hill_bloch_band_bounded_solution {q : ℝ → ℝ} {E L : ℝ} (hL : L≠0)
    (h : HillBlochBand q L E) :
    ∃ u v : ℝ → ℂ, HillComplexSolution q E u v ∧ (u 0≠0 ∨ v 0≠0) ∧
      ∃ Q : ℝ, 0≤Q ∧ ∀ t, hillCauchyNormSq u v t≤Q := by
  obtain ⟨m,hm,u,v,hs,hn,hp⟩ := h
  have h1 : Continuous (fun t => (u t).re) := continuous_iff_continuousAt.mpr (fun t => (hs.1.1 t).continuousAt)
  have h2 : Continuous (fun t => (u t).im) := continuous_iff_continuousAt.mpr (fun t => (hs.2.1 t).continuousAt)
  have h3 : Continuous (fun t => (v t).re) := continuous_iff_continuousAt.mpr (fun t => (hs.1.2 t).continuousAt)
  have h4 : Continuous (fun t => (v t).im) := continuous_iff_continuousAt.mpr (fun t => (hs.2.2 t).continuousAt)
  have hc : Continuous (hillCauchyNormSq u v) := (((h1.pow 2).add (h2.pow 2)).add (h3.pow 2)).add (h4.pow 2)
  obtain ⟨Q,hQ,hb⟩ := hill_periodic_potential_bound (hillCauchyNormSq u v) L hL hc (hill_unit_bloch_norm_periodic hm hp)
  exact ⟨u,v,hs,hn,Q,hQ,fun t => (le_abs_self _).trans (hb t)⟩

end SAP

#print axioms SAP.hill_eigenvector_characteristic
#print axioms SAP.hill_characteristic_eigenvector
#print axioms SAP.hill_real_multiplier_iff
#print axioms SAP.hill_complex_multiplier_iff
#print axioms SAP.hill_multiplier_real_imag
#print axioms SAP.hill_unit_multiplier_trace
#print axioms SAP.hill_unit_root_iff
#print axioms SAP.hill_real_root_iff
#print axioms SAP.hill_hyperbolic_real_roots
#print axioms SAP.hill_edge_root
#print axioms SAP.hill_complex_coordinates
#print axioms SAP.hill_complex_linear_solution
#print axioms SAP.hill_bloch_multiplier_iff
#print axioms SAP.hill_bloch_band_iff
#print axioms SAP.hill_periodic_boundary_iff
#print axioms SAP.hill_antiperiodic_boundary_iff
#print axioms SAP.hill_two_eigenvectors_scalar
#print axioms SAP.hill_scalar_two_eigenvectors
#print axioms SAP.hill_bloch_band_closed
#print axioms SAP.hill_covariance_forces_bloch_halfline
#print axioms SAP.hill_complex_endpoint_transfer
#print axioms SAP.hill_bloch_endpoint_iff
#print axioms SAP.hill_unit_bloch_norm_periodic
#print axioms SAP.hill_bloch_band_bounded_solution
