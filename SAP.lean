module

public import Lemniscatic

@[expose] public section

/-! SAP S001. Positive invariant quadratic forms on real Cauchy data.
The form is the precision form (inverse covariance), not the covariance itself.
No field-level CCR, Hadamard or singular-metric extension is asserted. -/
namespace SAP

noncomputable def quad (u v w x y : ℝ) : ℝ := u*x^2+2*v*x*y+w*y^2

def PositiveForm (u v w : ℝ) : Prop := 0<u ∧ 0<u*w-v^2

def InvariantForm (a b c d u v w : ℝ) : Prop :=
  ∀ x y : ℝ, quad u v w (a*x+b*y) (c*x+d*y) = quad u v w x y

theorem complete_square (u v w x y : ℝ) :
    u*quad u v w x y=(u*x+v*y)^2+(u*w-v^2)*y^2 := by
  unfold quad
  ring

theorem complete_square_other (u v w x y : ℝ) :
    w*quad u v w x y=(w*y+v*x)^2+(u*w-v^2)*x^2 := by
  unfold quad
  ring

theorem positive_second {u v w : ℝ} (h : PositiveForm u v w) : 0<w := by
  have hu : 0<u := h.1
  have hd : 0<u*w-v^2 := h.2
  by_contra! hw
  have hm := mul_nonpos_of_nonneg_of_nonpos hu.le hw
  nlinarith [sq_nonneg v]

theorem quad_positive {u v w x y : ℝ} (h : PositiveForm u v w)
    (hn : x ≠ 0 ∨ y ≠ 0) : 0<quad u v w x y := by
  have hu : 0<u := h.1
  have hd : 0<u*w-v^2 := h.2
  have he := complete_square u v w x y
  have hp : 0<u*quad u v w x y := by
    rw [he]
    rcases eq_or_ne y 0 with hy | hy
    · have hx : x ≠ 0 := by
        rcases hn with hx | hny
        · exact hx
        · exact False.elim (hny hy)
      rw [hy]
      simpa using sq_pos_of_ne_zero (mul_ne_zero (ne_of_gt hu) hx)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero hy))
  by_contra! hq
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hu.le hq)) hp

theorem quad_coercive_x (u v w x y : ℝ) :
    (u*w-v^2)*x^2 ≤ w*quad u v w x y := by
  rw [complete_square_other]
  linarith [sq_nonneg (w*y+v*x)]

theorem quad_scale (r u v w x y : ℝ) :
    quad u v w (r*x) (r*y)=r^2*quad u v w x y := by
  unfold quad
  ring

theorem invariant_eigenvalue_square {a b c d u v w r x y : ℝ}
    (h : PositiveForm u v w) (hi : InvariantForm a b c d u v w)
    (hx : a*x+b*y=r*x) (hy : c*x+d*y=r*y) (hn : x ≠ 0 ∨ y ≠ 0) : r^2=1 := by
  have hp := quad_positive h hn
  have he := hi x y
  rw [hx,hy,quad_scale] at he
  have hprod : (r^2-1)*quad u v w x y=0 := by linear_combination he
  rcases mul_eq_zero.mp hprod with hz | hz
  · linarith
  · exact False.elim ((ne_of_gt hp) hz)

theorem expanding_eigenvalue_obstruction {a b c d r x y : ℝ}
    (hr : 1<r^2) (hx : a*x+b*y=r*x) (hy : c*x+d*y=r*y)
    (hn : x ≠ 0 ∨ y ≠ 0) :
    ¬ ∃ u v w : ℝ, PositiveForm u v w ∧ InvariantForm a b c d u v w := by
  rintro ⟨u,v,w,h,hi⟩
  exact (ne_of_gt hr) (invariant_eigenvalue_square h hi hx hy hn)

theorem shear_obstruction (r : ℝ) (hr : r ≠ 0) :
    ¬ ∃ u v w : ℝ, PositiveForm u v w ∧ InvariantForm 1 r 0 1 u v w := by
  rintro ⟨u,v,w,h,hi⟩
  have h0 := hi 0 1
  have h1 := hi 1 1
  simp [quad] at h0 h1
  have hp : 2*u*r=0 := by linear_combination h1-h0
  exact (mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt h.1)) hr) hp

theorem identity_invariant (u v w : ℝ) : InvariantForm 1 0 0 1 u v w := by
  intro x y
  simp

theorem minus_identity_invariant (u v w : ℝ) : InvariantForm (-1) 0 0 (-1) u v w := by
  intro x y
  unfold quad
  ring

theorem rotation_invariant (c s : ℝ) (h : c^2+s^2=1) :
    InvariantForm c s (-s) c 1 0 1 := by
  intro x y
  unfold quad
  linear_combination (x^2+y^2)*h

/-- The canonical quadratic form of an SL(2,R) matrix is invariant. -/
theorem canonical_invariant (a b c d : ℝ) (h : a*d-b*c=1) :
    InvariantForm a b c d (-c) ((a-d)/2) b := by
  intro x y
  unfold quad
  linear_combination (-c*x^2+(a-d)*x*y+b*y^2)*h

theorem canonical_discriminant (a b c d : ℝ) (h : a*d-b*c=1) :
    (-c)*b-((a-d)/2)^2=1-((a+d)/2)^2 := by
  linear_combination h

theorem negative_form_invariant {a b c d u v w : ℝ}
    (h : InvariantForm a b c d u v w) : InvariantForm a b c d (-u) (-v) (-w) := by
  intro x y
  have hh := h x y
  unfold quad at hh ⊢
  linear_combination -hh

theorem elliptic_invariant_exists (a b c d : ℝ) (h : a*d-b*c=1)
    (ht : (a+d)^2<4) :
    ∃ u v w : ℝ, PositiveForm u v w ∧ InvariantForm a b c d u v w := by
  have he := canonical_discriminant a b c d h
  have hd : 0<(-c)*b-((a-d)/2)^2 := by nlinarith [he]
  have hc : c ≠ 0 := by
    intro hz
    rw [hz] at hd
    nlinarith [sq_nonneg ((a-d)/2)]
  rcases lt_or_gt_of_ne hc with hn | hp
  · exact ⟨-c,(a-d)/2,b,⟨by linarith,hd⟩,canonical_invariant a b c d h⟩
  · refine ⟨-(-c),-((a-d)/2),-b,⟨by linarith,?_⟩,negative_form_invariant (canonical_invariant a b c d h)⟩
    nlinarith [hd]

/-- A determinant-one precision form can be scaled to the pure one-mode convention. -/
theorem normalize_form {u v w : ℝ} (h : PositiveForm u v w) :
    ∃ r : ℝ, 0<r ∧ PositiveForm (r*u) (r*v) (r*w) ∧ (r*u)*(r*w)-(r*v)^2=1 := by
  let z := Real.sqrt (u*w-v^2)
  have hz : 0<z := Real.sqrt_pos.2 h.2
  have hz2 : z^2=u*w-v^2 := Real.sq_sqrt h.2.le
  have he : (z⁻¹*u)*(z⁻¹*w)-(z⁻¹*v)^2=1 := by
    field_simp [ne_of_gt hz]; nlinarith [hz2]
  exact ⟨z⁻¹,inv_pos.mpr hz,⟨mul_pos (inv_pos.mpr hz) h.1,by rw [he]; norm_num⟩,he⟩

theorem scaled_form_invariant {a b c d u v w : ℝ}
    (h : InvariantForm a b c d u v w) (r : ℝ) :
    InvariantForm a b c d (r*u) (r*v) (r*w) := by
  intro x y
  have hh := h x y
  unfold quad at hh ⊢
  linear_combination r*hh

/-- If G is the invariant precision matrix with determinant one, its inverse
    is [[w,-v],[-v,u]]. Dividing by two gives the pure CCR normalization. -/
theorem inverse_covariance_identity (u v w : ℝ) (h : u*w-v^2=1) :
    u*w+v*(-v)=1 ∧ u*(-v)+v*u=0 ∧ v*w+w*(-v)=0 ∧ v*(-v)+w*u=1 := by
  constructor
  · nlinarith
  constructor
  · ring
  constructor
  · ring
  · nlinarith

open LemScalar

/-- Coercive stroboscopic precision forms at each initial phase, tested on
    the actual GLT Cauchy solutions. This is not yet a global field state. -/
def PhaseAdmissible {C K lam : ℝ} (b : RadiationCycle C K lam) (T : ℝ) : Prop :=
  ∀ s : ℝ, ∃ u v w : ℝ, PositiveForm u v w ∧
    ∀ y z : ℝ → ℝ, IsTensorSolution b.a lam T y z → ∀ n : ℕ,
      quad u v w (y (s+(n:ℝ)*b.L)) (z (s+(n:ℝ)*b.L))=quad u v w (y s) (z s)

theorem phase_admissible_bound {C K lam : ℝ} {b : RadiationCycle C K lam} {T : ℝ}
    (h : PhaseAdmissible b T) (s : ℝ) (y z : ℝ → ℝ) (hy : IsTensorSolution b.a lam T y z) :
    ∃ B : ℝ, ∀ n : ℕ, |y (s+(n:ℝ)*b.L)| ≤ B := by
  obtain ⟨u,v,w,hp,hi⟩ := h s
  let R := w*quad u v w (y s) (z s)/(u*w-v^2)
  have hb (n : ℕ) : (y (s+(n:ℝ)*b.L))^2 ≤ R := by
    apply (le_div_iff₀ hp.2).2
    have hh := quad_coercive_x u v w (y (s+(n:ℝ)*b.L)) (z (s+(n:ℝ)*b.L))
    rw [hi y z hy n] at hh
    simpa [mul_comm] using hh
  have hR : 0≤R := le_trans (sq_nonneg _) (hb 0)
  refine ⟨Real.sqrt R,?_⟩
  intro n
  by_contra! hn
  have ha : 0 ≤ |y (s+(n:ℝ)*b.L)| := abs_nonneg _
  have hs : 0 < |y (s+(n:ℝ)*b.L)| + Real.sqrt R := by
    linarith [Real.sqrt_nonneg R]
  have hpos := mul_pos (sub_pos.mpr hn) hs
  nlinarith [Real.sq_sqrt hR,sq_abs (y (s+(n:ℝ)*b.L)),hb n]

theorem glt_gap_obstruction {C K lam : ℝ} (b : RadiationCycle C K lam) (T : ℝ)
    (hK : 0≤K) (hlo : K<T) (hhi : T<K+lam*b.M) : ¬ PhaseAdmissible b T := by
  intro h
  obtain ⟨y,z,m,_,hy,_,_,hg⟩ := cycle_tensor_gap_unbounded b T hK hlo hhi
  obtain ⟨B,hB⟩ := phase_admissible_bound h 0 y z hy
  obtain ⟨n,hn⟩ := hg B
  have hh : |y ((n:ℝ)*b.L)| ≤ B := by simpa using hB n
  exact (not_lt_of_ge hh) hn

theorem glt_upper_edge_obstruction {C K lam : ℝ} (b : RadiationCycle C K lam) :
    ¬ PhaseAdmissible b (K+lam*b.M) := by
  intro h
  obtain ⟨y,z,hy,hg⟩ := cycle_tensor_upper_unbounded b
  obtain ⟨B,hB⟩ := phase_admissible_bound h 0 y z hy
  obtain ⟨n,hn⟩ := hg B
  have hh : |y ((n:ℝ)*b.L)| ≤ B := by simpa using hB n
  exact (not_lt_of_ge hh) hn

theorem glt_lower_edge_obstruction {C K lam : ℝ} (b : RadiationCycle C K lam) :
    ¬ PhaseAdmissible b K := by
  intro h
  obtain ⟨y,z,t,_,hy,hg⟩ := cycle_tensor_lower_unbounded b
  obtain ⟨B,hB⟩ := phase_admissible_bound h t y z hy
  obtain ⟨n,hn⟩ := hg B
  exact (not_lt_of_ge (hB n)) hn

/-- The exact GLT conserved energy is a positive precision form. -/
theorem energy_precision (N D d y z : ℝ) (hD : 0<D) :
    quad ((N+d^2/4)/D) (-d/2) D y z=regularEnergy N D y (D*z-d*y/2) := by
  unfold quad regularEnergy
  field_simp [ne_of_gt hD]; ring

theorem energy_precision_positive (N D d : ℝ) (hN : 0<N) (hD : 0<D) :
    PositiveForm ((N+d^2/4)/D) (-d/2) D := by
  constructor
  · exact div_pos (by nlinarith [sq_nonneg d]) hD
  · have he : ((N+d^2/4)/D)*D-(-d/2)^2=N := by
      field_simp [ne_of_gt hD]; ring
    rw [he]
    exact hN

/-- Actual all-curvature upper-band construction, using the imported GLT
    conserved energy. The amplitude and its first derivative repeat. -/
theorem glt_upper_band_admissible {C K lam : ℝ} (b : RadiationCycle C K lam) (x : ℝ)
    (hx : lam*b.M<x) : PhaseAdmissible b (x+K) := by
  let D := fun t => tensorD (b.a t) K lam (x+K)
  let d := fun t => tensorD1 (b.a t) (b.v t) lam
  let N := tensorN C K lam (x+K)
  obtain ⟨hx0,_,ho,hnu,_⟩ := h1_positive_isogeny_parameters b x hx
  have hN : 0<N := by
    change 0<tensorN C K lam (x+K)
    apply Real.sqrt_pos.mp
    rw [hnu]
    exact mul_pos hx0 ho
  have hD (t : ℝ) : 0<D t := by
    unfold D tensorD
    linarith [mul_le_mul_of_nonneg_left (b.bound t) b.lam_pos.le]
  have hd (t : ℝ) : HasDerivAt D (d t) t := tensorD_deriv b.a b.v K lam (x+K) t (b.da t)
  have hDp (t : ℝ) : D (t+b.L)=D t := by
    simp [D,tensorD,b.anti t]
  have hdp (t : ℝ) : d (t+b.L)=d t := by
    simp [d,tensorD1,b.anti t,background_velocity_flip b.a b.v b.L t b.da b.anti]
  have hperiod (s : ℝ) (n : ℕ) : D (s+(n:ℝ)*b.L)=D s ∧ d (s+(n:ℝ)*b.L)=d s := by
    induction n with
    | zero => simp
    | succ n ih =>
      have he : s+((n+1:ℕ):ℝ)*b.L=(s+(n:ℝ)*b.L)+b.L := by push_cast; ring
      rw [he,hDp,hdp]
      exact ih
  intro s
  refine ⟨(N+(d s)^2/4)/D s,-d s/2,D s,energy_precision_positive N (D s) (d s) hN (hD s),?_⟩
  intro y z hy n
  let p := fun t => D t*z t-d t*y t/2
  have hq (t : ℝ) : HasDerivAt y (d t/(2*D t)*y t+(fun _ : ℝ => (1:ℝ)) t^2/D t*p t) t := by
    have hh := (tensor_to_regular b.a b.v y z C K lam (x+K) t (ne_of_gt (hD t)) (b.friedmann t) (b.da t) (b.dv t) (hy.1 t) (hy.2 t)).1
    simpa [D,d,p,div_eq_mul_inv,mul_comm] using hh
  have hp (t : ℝ) : HasDerivAt p (d t/(2*D t)*p t-N*(fun _ : ℝ => (1:ℝ)) t^2/D t*y t) t := by
    have hh := (tensor_to_regular b.a b.v y z C K lam (x+K) t (ne_of_gt (hD t)) (b.friedmann t) (b.da t) (b.dv t) (hy.1 t) (hy.2 t)).2
    simpa [D,d,p,N] using hh
  have he := regularEnergy_constant D (fun _ => 1) y p d N hD hd hq hp (s+(n:ℝ)*b.L) s
  dsimp [p] at he
  rw [(hperiod s n).1,(hperiod s n).2] at he
  rw [energy_precision N (D s) (d s) (y (s+(n:ℝ)*b.L)) (z (s+(n:ℝ)*b.L)) (hD s),
      energy_precision N (D s) (d s) (y s) (z s) (hD s)]
  exact he

/-- Exact flat one-gap classification of positive stroboscopic forms,
    including the two Jordan edges; no continuum state claim. -/
theorem glt_flat_admissible_iff {C lam : ℝ} (b : RadiationCycle C 0 lam) (T : ℝ) (hT : 0≤T) :
    PhaseAdmissible b T ↔ lam*b.M<T := by
  constructor
  · intro h
    by_contra! hn
    rcases eq_or_lt_of_le hT with h0 | h0
    · rw [← h0] at h
      exact glt_lower_edge_obstruction b h
    · rcases eq_or_lt_of_le hn with he | he
      · rw [he] at h
        exact glt_upper_edge_obstruction b (by simpa using h)
      · exact glt_gap_obstruction b T (by norm_num) h0 (by simpa using he) h
  · intro ht
    simpa using glt_upper_band_admissible b T ht

end SAP

#print axioms SAP.complete_square
#print axioms SAP.complete_square_other
#print axioms SAP.positive_second
#print axioms SAP.quad_positive
#print axioms SAP.quad_coercive_x
#print axioms SAP.quad_scale
#print axioms SAP.invariant_eigenvalue_square
#print axioms SAP.expanding_eigenvalue_obstruction
#print axioms SAP.shear_obstruction
#print axioms SAP.identity_invariant
#print axioms SAP.minus_identity_invariant
#print axioms SAP.rotation_invariant
#print axioms SAP.canonical_invariant
#print axioms SAP.canonical_discriminant
#print axioms SAP.negative_form_invariant
#print axioms SAP.elliptic_invariant_exists
#print axioms SAP.normalize_form
#print axioms SAP.scaled_form_invariant
#print axioms SAP.inverse_covariance_identity
#print axioms SAP.phase_admissible_bound
#print axioms SAP.glt_gap_obstruction
#print axioms SAP.glt_upper_edge_obstruction
#print axioms SAP.glt_lower_edge_obstruction
#print axioms SAP.energy_precision
#print axioms SAP.energy_precision_positive
#print axioms SAP.glt_upper_band_admissible
#print axioms SAP.glt_flat_admissible_iff
