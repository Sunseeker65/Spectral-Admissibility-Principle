module

public import SAP

@[expose] public section

namespace SAP

/-- Coefficients of Mᵀ G M = G, for G represented by (u,v,w). -/
theorem invariant_coefficients {a b c d u v w : ℝ}
    (hi : InvariantForm a b c d u v w) :
    u*a^2+2*v*a*c+w*c^2-u=0 ∧
    u*a*b+v*(a*d+b*c)+w*c*d-v=0 ∧
    u*b^2+2*v*b*d+w*d^2-w=0 := by
  have hx := hi 1 0
  have hy := hi 0 1
  have hz := hi 1 1
  unfold quad at hx hy hz
  norm_num at hx hy hz
  constructor
  · linear_combination hx
  constructor
  · linear_combination (hz-hx-hy)/2
  · linear_combination hy

/-- The linear intertwining equations G M = M⁻ᵀ G. -/
theorem invariant_intertwining {a b c d u v w : ℝ}
    (hd : a*d-b*c=1) (hi : InvariantForm a b c d u v w) :
    (a-d)*u+2*c*v=0 ∧ b*u+c*w=0 ∧ 2*b*v+(d-a)*w=0 := by
  obtain ⟨hA,hB,hC⟩ := invariant_coefficients hi
  constructor
  · linear_combination d*hA-c*hB-(u*a+v*c)*hd
  constructor
  · linear_combination -b*hA+a*hB-(v*a+w*c)*hd
  · linear_combination -b*hB+a*hC-(v*b+w*d)*hd

/-- Exact determinant/trace identity, valid even at the resonances. -/
theorem invariant_trace_identity {a b c d u v w : ℝ}
    (hd : a*d-b*c=1) (hi : InvariantForm a b c d u v w) :
    c^2*(u*w-v^2)=u^2*(1-((a+d)/2)^2) := by
  obtain ⟨h1,h2,_⟩ := invariant_intertwining hd hi
  have hD := canonical_discriminant a b c d hd
  linear_combination c*u*h2+((a-d)*u-2*c*v)/4*h1+u^2*hD

/-- A positive invariant form for a triangular SL(2,R) matrix forces ±I. -/
theorem triangular_admissible_scalar {a b c d u v w : ℝ}
    (hd : a*d-b*c=1) (hp : PositiveForm u v w)
    (hi : InvariantForm a b c d u v w) (hc : c=0) :
    (a=1 ∧ b=0 ∧ c=0 ∧ d=1) ∨ (a=-1 ∧ b=0 ∧ c=0 ∧ d=-1) := by
  obtain ⟨h1,h2,_⟩ := invariant_intertwining hd hi
  have hu : u ≠ 0 := ne_of_gt hp.1
  have had : (a-d)*u=0 := by simpa [hc] using h1
  have hb : b*u=0 := by simpa [hc] using h2
  have he : a-d=0 := (mul_eq_zero.mp had).resolve_right hu
  have hb0 : b=0 := (mul_eq_zero.mp hb).resolve_right hu
  have hda : d=a := by linarith
  have ha : (a-1)*(a+1)=0 := by
    rw [hc,hda] at hd
    nlinarith [hd]
  rcases mul_eq_zero.mp ha with h | h
  · left
    exact ⟨by linarith,hb0,hc,by linarith⟩
  · right
    exact ⟨by linarith,hb0,hc,by linarith⟩

/-- Nonzero lower off-diagonal entry and positive invariant form force ellipticity. -/
theorem invariant_nonscalar_elliptic {a b c d u v w : ℝ}
    (hd : a*d-b*c=1) (hp : PositiveForm u v w)
    (hi : InvariantForm a b c d u v w) (hc : c ≠ 0) : (a+d)^2<4 := by
  have he := invariant_trace_identity hd hi
  have hl : 0<c^2*(u*w-v^2) := mul_pos (sq_pos_of_ne_zero hc) hp.2
  have hr : 0<u^2*(1-((a+d)/2)^2) := by rw [← he]; exact hl
  have hpos : 0<1-((a+d)/2)^2 := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg u) hn)) hr
  nlinarith

/-- Complete algebraic classification; no diagonalizability hypothesis. -/
theorem monodromy_admissible_iff (a b c d : ℝ) (hd : a*d-b*c=1) :
    (∃ u v w : ℝ, PositiveForm u v w ∧ InvariantForm a b c d u v w) ↔
      (a+d)^2<4 ∨ (a=1 ∧ b=0 ∧ c=0 ∧ d=1) ∨
        (a=-1 ∧ b=0 ∧ c=0 ∧ d=-1) := by
  constructor
  · rintro ⟨u,v,w,hp,hi⟩
    rcases eq_or_ne c 0 with hc | hc
    · exact Or.inr (triangular_admissible_scalar hd hp hi hc)
    · exact Or.inl (invariant_nonscalar_elliptic hd hp hi hc)
  · rintro (ht | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩)
    · exact elliptic_invariant_exists a b c d hd ht
    · exact ⟨1,0,1,by norm_num [PositiveForm],identity_invariant 1 0 1⟩
    · exact ⟨1,0,1,by norm_num [PositiveForm],minus_identity_invariant 1 0 1⟩

/-- Hyperbolic matrices are excluded without constructing eigenvectors. -/
theorem hyperbolic_trace_obstruction (a b c d : ℝ) (hd : a*d-b*c=1)
    (ht : 4<(a+d)^2) :
    ¬ ∃ u v w : ℝ, PositiveForm u v w ∧ InvariantForm a b c d u v w := by
  intro h
  rcases (monodromy_admissible_iff a b c d hd).mp h with h | ⟨ha,_,_,he⟩ | ⟨ha,_,_,he⟩
  · linarith
  · rw [ha,he] at ht
    norm_num at ht
  · rw [ha,he] at ht
    norm_num at ht

/-- Every nontrivial parabolic SL(2,R) matrix is excluded, in any basis. -/
theorem parabolic_admissible_iff (a b c d : ℝ) (hd : a*d-b*c=1)
    (ht : (a+d)^2=4) :
    (∃ u v w : ℝ, PositiveForm u v w ∧ InvariantForm a b c d u v w) ↔
      (a=1 ∧ b=0 ∧ c=0 ∧ d=1) ∨ (a=-1 ∧ b=0 ∧ c=0 ∧ d=-1) := by
  rw [monodromy_admissible_iff a b c d hd,ht]
  norm_num

/-- In the elliptic regime c cannot vanish. -/
theorem elliptic_offdiag_ne {a b c d : ℝ} (hd : a*d-b*c=1) (ht : (a+d)^2<4) : c ≠ 0 := by
  intro hc
  rw [hc] at hd
  nlinarith [sq_nonneg (a-d)]

/-- Every invariant form is proportional to the canonical form if c ≠ 0. -/
theorem invariant_canonical_ray {a b c d u v w : ℝ}
    (hd : a*d-b*c=1) (hi : InvariantForm a b c d u v w) (hc : c ≠ 0) :
    v=u/(-c)*((a-d)/2) ∧ w=u/(-c)*b := by
  obtain ⟨h1,h2,_⟩ := invariant_intertwining hd hi
  have hc' : -c ≠ 0 := neg_ne_zero.mpr hc
  constructor
  · calc
      v = (u*((a-d)/2))/(-c) := (eq_div_iff hc').2 (by linear_combination -h1/2)
      _ = u/(-c)*((a-d)/2) := by ring
  · calc
      w = (u*b)/(-c) := (eq_div_iff hc').2 (by linear_combination -h2)
      _ = u/(-c)*b := by ring

/-- Uniqueness of the determinant-one positive invariant form away from ±I. -/
theorem elliptic_normalized_unique {a b c d u v w U V W : ℝ}
    (hd : a*d-b*c=1) (ht : (a+d)^2<4)
    (hp : PositiveForm u v w) (hP : PositiveForm U V W)
    (hi : InvariantForm a b c d u v w) (hI : InvariantForm a b c d U V W)
    (hn : u*w-v^2=1) (hN : U*W-V^2=1) : u=U ∧ v=V ∧ w=W := by
  have hc := elliptic_offdiag_ne hd ht
  have hD : 0<1-((a+d)/2)^2 := by nlinarith
  have he := invariant_trace_identity hd hi
  have hE := invariant_trace_identity hd hI
  rw [hn,mul_one] at he
  rw [hN,mul_one] at hE
  have hprod : (u^2-U^2)*(1-((a+d)/2)^2)=0 := by linear_combination hE-he
  have hs := (mul_eq_zero.mp hprod).resolve_right (ne_of_gt hD)
  have hf : (u-U)*(u+U)=0 := by linear_combination hs
  have hu : u-U=0 := (mul_eq_zero.mp hf).resolve_right (ne_of_gt (add_pos hp.1 hP.1))
  have hEq : u=U := by linarith
  obtain ⟨hv,hw⟩ := invariant_canonical_ray hd hi hc
  obtain ⟨hV,hW⟩ := invariant_canonical_ray hd hI hc
  exact ⟨hEq,by rw [hv,hV,hEq],by rw [hw,hW,hEq]⟩

/-- Existence of a determinant-one positive invariant precision form. -/
theorem admissible_normalized_iff (a b c d : ℝ) :
    (∃ u v w : ℝ, PositiveForm u v w ∧ InvariantForm a b c d u v w) ↔
    (∃ u v w : ℝ, PositiveForm u v w ∧ InvariantForm a b c d u v w ∧ u*w-v^2=1) := by
  constructor
  · rintro ⟨u,v,w,hp,hi⟩
    obtain ⟨r,_,hpr,hn⟩ := normalize_form hp
    exact ⟨r*u,r*v,r*w,hpr,scaled_form_invariant hi r,hn⟩
  · rintro ⟨u,v,w,hp,hi,_⟩
    exact ⟨u,v,w,hp,hi⟩

/-- The adjugate of an invariant precision is an invariant covariance:
    M G^adj Mᵀ = G^adj. The transpose is deliberate. -/
theorem adjugate_covariance_invariant {a b c d u v w : ℝ}
    (hd : a*d-b*c=1) (hi : InvariantForm a b c d u v w) :
    InvariantForm a c b d w (-v) u := by
  intro x y
  have h1 : a*(-(b*x+d*y))+b*(a*x+c*y) = -y := by linear_combination -y*hd
  have h2 : c*(-(b*x+d*y))+d*(a*x+c*y) = x := by linear_combination x*hd
  have hh := hi (-(b*x+d*y)) (a*x+c*y)
  rw [h1,h2] at hh
  unfold quad at hh ⊢
  linear_combination -hh

/-- Determinant-one precision produces a positive covariance of determinant 1/4. -/
theorem pure_covariance_normalization {u v w : ℝ} (hp : PositiveForm u v w)
    (hn : u*w-v^2=1) : PositiveForm (w/2) (-v/2) (u/2) ∧
      (w/2)*(u/2)-(-v/2)^2=1/4 := by
  have he : (w/2)*(u/2)-(-v/2)^2=1/4 := by linear_combination hn/4
  exact ⟨⟨by linarith [positive_second hp],by rw [he]; norm_num⟩,he⟩

/-- Exact algebraic pure one-mode covariance existence criterion.
    This is not yet a representation of the infinite-dimensional CCR algebra. -/
theorem pure_covariance_admissible_iff (a b c d : ℝ) (hd : a*d-b*c=1) :
    (∃ u v w : ℝ, PositiveForm u v w ∧ InvariantForm a c b d u v w ∧ u*w-v^2=1/4) ↔
      (a+d)^2<4 ∨ (a=1 ∧ b=0 ∧ c=0 ∧ d=1) ∨ (a=-1 ∧ b=0 ∧ c=0 ∧ d=-1) := by
  constructor
  · rintro ⟨u,v,w,hp,hi,_⟩
    have hdt : a*d-c*b=1 := by linear_combination hd
    have h := (monodromy_admissible_iff a c b d hdt).mp ⟨u,v,w,hp,hi⟩
    rcases h with h | ⟨ha,hc,hb,he⟩ | ⟨ha,hc,hb,he⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨ha,hb,hc,he⟩)
    · exact Or.inr (Or.inr ⟨ha,hb,hc,he⟩)
  · intro h
    obtain ⟨u,v,w,hp,hi,hn⟩ := (admissible_normalized_iff a b c d).mp
      ((monodromy_admissible_iff a b c d hd).mpr h)
    obtain ⟨hpos,hdet⟩ := pure_covariance_normalization hp hn
    have hcov := scaled_form_invariant (adjugate_covariance_invariant hd hi) (1/2)
    refine ⟨w/2,-v/2,u/2,hpos,?_,hdet⟩
    have h1 : (1:ℝ)/2*w=w/2 := by ring
    have h2 : (1:ℝ)/2*(-v)=-v/2 := by ring
    have h3 : (1:ℝ)/2*u=u/2 := by ring
    rw [h1,h2,h3] at hcov
    exact hcov


/-- Positive scaling preserves positivity. -/
theorem positive_scaled_form {u v w : ℝ} (hp : PositiveForm u v w) {r : ℝ} (hr : 0<r) :
    PositiveForm (r*u) (r*v) (r*w) := by
  constructor
  · exact mul_pos hr hp.1
  · have he : (r*u)*(r*w)-(r*v)^2=r^2*(u*w-v^2) := by ring
    rw [he]
    exact mul_pos (sq_pos_of_ne_zero (ne_of_gt hr)) hp.2

/-- Elliptic covariances of determinant 1/4 are unique. -/
theorem elliptic_pure_covariance_unique {a b c d u v w U V W : ℝ}
    (hd : a*d-b*c=1) (ht : (a+d)^2<4)
    (hp : PositiveForm u v w) (hP : PositiveForm U V W)
    (hi : InvariantForm a c b d u v w) (hI : InvariantForm a c b d U V W)
    (hn : u*w-v^2=1/4) (hN : U*W-V^2=1/4) : u=U ∧ v=V ∧ w=W := by
  have hdt : a*d-c*b=1 := by linear_combination hd
  have h2 : (0:ℝ)<2 := by norm_num
  have hnd : (2*u)*(2*w)-(2*v)^2=1 := by linear_combination 4*hn
  have hND : (2*U)*(2*W)-(2*V)^2=1 := by linear_combination 4*hN
  obtain ⟨hu,hv,hw⟩ := elliptic_normalized_unique hdt ht
    (positive_scaled_form hp h2) (positive_scaled_form hP h2)
    (scaled_form_invariant hi 2) (scaled_form_invariant hI 2) hnd hND
  exact ⟨by linarith,by linarith,by linarith⟩

/-- The algebraic uncertainty threshold does not alter the existence criterion.
    Strict inequality is the mixed Gaussian covariance regime. -/
theorem uncertainty_covariance_admissible_iff (a b c d : ℝ) (hd : a*d-b*c=1) :
    (∃ u v w : ℝ, PositiveForm u v w ∧ InvariantForm a c b d u v w ∧ 1/4≤u*w-v^2) ↔
      (a+d)^2<4 ∨ (a=1 ∧ b=0 ∧ c=0 ∧ d=1) ∨ (a=-1 ∧ b=0 ∧ c=0 ∧ d=-1) := by
  constructor
  · rintro ⟨u,v,w,hp,hi,_⟩
    have hdt : a*d-c*b=1 := by linear_combination hd
    have h := (monodromy_admissible_iff a c b d hdt).mp ⟨u,v,w,hp,hi⟩
    rcases h with h | ⟨ha,hc,hb,he⟩ | ⟨ha,hc,hb,he⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨ha,hb,hc,he⟩)
    · exact Or.inr (Or.inr ⟨ha,hb,hc,he⟩)
  · intro h
    obtain ⟨u,v,w,hp,hi,hn⟩ := (pure_covariance_admissible_iff a b c d hd).mpr h
    exact ⟨u,v,w,hp,hi,le_of_eq hn.symm⟩

end SAP

#print axioms SAP.invariant_coefficients
#print axioms SAP.invariant_intertwining
#print axioms SAP.invariant_trace_identity
#print axioms SAP.triangular_admissible_scalar
#print axioms SAP.invariant_nonscalar_elliptic
#print axioms SAP.monodromy_admissible_iff
#print axioms SAP.hyperbolic_trace_obstruction
#print axioms SAP.parabolic_admissible_iff
#print axioms SAP.elliptic_offdiag_ne
#print axioms SAP.invariant_canonical_ray
#print axioms SAP.elliptic_normalized_unique
#print axioms SAP.admissible_normalized_iff
#print axioms SAP.adjugate_covariance_invariant
#print axioms SAP.pure_covariance_normalization
#print axioms SAP.pure_covariance_admissible_iff
#print axioms SAP.positive_scaled_form
#print axioms SAP.elliptic_pure_covariance_unique
#print axioms SAP.uncertainty_covariance_admissible_iff
