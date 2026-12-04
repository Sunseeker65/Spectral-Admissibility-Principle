module

public import SAPMonodromy

@[expose] public section

namespace SAP

/-! S003: complete one-mode Gaussian covariance parameterization, compatible
complex structures, and quantitative spectral-edge obstruction. No claim of
CCR representation, global field-state existence or Hadamard regularity. -/

def QuantumCovariance (a b c d u v w : ℝ) : Prop :=
  PositiveForm u v w ∧ InvariantForm a c b d u v w ∧ 1/4 ≤ u*w-v^2

theorem covariance_scale_det (r u v w : ℝ) :
    (r*u)*(r*w)-(r*v)^2=r^2*(u*w-v^2) := by ring

/-- Every allowed covariance is a positive multiple of a pure covariance. -/
theorem covariance_pure_factor {a b c d u v w : ℝ}
    (h : QuantumCovariance a b c d u v w) :
    ∃ r U V W : ℝ, 1 ≤ r ∧ PositiveForm U V W ∧
      InvariantForm a c b d U V W ∧ U*W-V^2=1/4 ∧
      u=r*U ∧ v=r*V ∧ w=r*W := by
  obtain ⟨hp,hi,hu⟩ := h
  let z := Real.sqrt (u*w-v^2)
  have hz : 0<z := Real.sqrt_pos.2 hp.2
  have hz2 : z^2=u*w-v^2 := Real.sq_sqrt hp.2.le
  have hzlo : 1/2≤z := by
    by_contra! hh
    nlinarith [mul_pos (sub_pos.mpr hh) (show 0<z+1/2 by linarith)]
  let r := 2*z
  have hr : 0<r := by dsimp [r]; positivity
  have hri : 0<r⁻¹ := inv_pos.mpr hr
  have hr2 : r^2=4*(u*w-v^2) := by dsimp [r]; nlinarith [hz2]
  have hdet : (r⁻¹*u)*(r⁻¹*w)-(r⁻¹*v)^2=1/4 := by
    field_simp [ne_of_gt hr]
    nlinarith [hr2]
  refine ⟨r,r⁻¹*u,r⁻¹*v,r⁻¹*w,?_,positive_scaled_form hp hri,
    scaled_form_invariant hi r⁻¹,hdet,?_,?_,?_⟩
  · dsimp [r]; linarith
  · field_simp [ne_of_gt hr]
  · field_simp [ne_of_gt hr]
  · field_simp [ne_of_gt hr]

/-- Conversely every factor r ≥ 1 of a pure covariance is allowed. -/
theorem pure_factor_covariance {a b c d U V W r : ℝ}
    (hp : PositiveForm U V W) (hi : InvariantForm a c b d U V W)
    (hd : U*W-V^2=1/4) (hr : 1≤r) :
    QuantumCovariance a b c d (r*U) (r*V) (r*W) := by
  refine ⟨positive_scaled_form hp (by linarith),scaled_form_invariant hi r,?_⟩
  rw [covariance_scale_det,hd]
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0≤r+1 by linarith)]

/-- At elliptic monodromy every covariance lies on the unique pure ray. -/
theorem elliptic_covariance_ray {a b c d u v w U V W : ℝ}
    (hd : a*d-b*c=1) (ht : (a+d)^2<4)
    (hp : PositiveForm U V W) (hi : InvariantForm a c b d U V W)
    (hn : U*W-V^2=1/4) :
    QuantumCovariance a b c d u v w ↔
      ∃ r : ℝ, 1≤r ∧ u=r*U ∧ v=r*V ∧ w=r*W := by
  constructor
  · intro h
    obtain ⟨r,X,Y,Z,hr,hp',hi',hn',hu,hv,hw⟩ := covariance_pure_factor h
    obtain ⟨hX,hY,hZ⟩ := elliptic_pure_covariance_unique hd ht hp' hp hi' hi hn' hn
    exact ⟨r,hr,by rw [hu,hX],by rw [hv,hY],by rw [hw,hZ]⟩
  · rintro ⟨r,hr,rfl,rfl,rfl⟩
    exact pure_factor_covariance hp hi hn hr

/-- The scale is fixed by the determinant. -/
theorem covariance_ray_scale_unique {r s U V W : ℝ}
    (hp : PositiveForm U V W) (hr : r*U=s*U) : r=s := by
  have h : (r-s)*U=0 := by linear_combination hr
  have hh := (mul_eq_zero.mp h).resolve_right (ne_of_gt hp.1)
  linarith

theorem covariance_mixed_threshold {r U V W : ℝ}
    (hn : U*W-V^2=1/4) (hr : 1≤r) :
    (1/4<(r*U)*(r*W)-(r*V)^2) ↔ 1<r := by
  rw [covariance_scale_det,hn]
  constructor
  · intro h
    by_contra! hle
    have he : r=1 := le_antisymm hle hr
    rw [he] at h
    norm_num at h
  · intro h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0<r+1 by linarith)]

theorem covariance_identity_iff (u v w : ℝ) :
    QuantumCovariance 1 0 0 1 u v w ↔ PositiveForm u v w ∧ 1/4≤u*w-v^2 := by
  constructor
  · intro h; exact ⟨h.1,h.2.2⟩
  · intro h; exact ⟨h.1,identity_invariant u v w,h.2⟩

theorem covariance_minus_identity_iff (u v w : ℝ) :
    QuantumCovariance (-1) 0 0 (-1) u v w ↔ PositiveForm u v w ∧ 1/4≤u*w-v^2 := by
  constructor
  · intro h; exact ⟨h.1,h.2.2⟩
  · intro h; exact ⟨h.1,minus_identity_invariant u v w,h.2⟩

/-- All positive pure covariances at resonance are explicitly parameterized. -/
theorem pure_resonance_parameterization (u v w : ℝ) :
    (PositiveForm u v w ∧ u*w-v^2=1/4) ↔ 0<u ∧ w=(v^2+1/4)/u := by
  constructor
  · rintro ⟨hp,hd⟩
    refine ⟨hp.1,(eq_div_iff (ne_of_gt hp.1)).2 ?_⟩
    linear_combination hd
  · rintro ⟨hu,hw⟩
    have hd : u*w-v^2=1/4 := by
      rw [hw]
      field_simp [ne_of_gt hu]; ring
    exact ⟨⟨hu,by rw [hd]; norm_num⟩,hd⟩

/-- J=-2ΣΩ is a complex structure when det Σ=1/4. -/
theorem pure_complex_structure_square {u v w : ℝ} (h : u*w-v^2=1/4) :
    (2*v)*(2*v)+(-2*u)*(2*w) = -1 ∧
    (2*v)*(-2*u)+(-2*u)*(-2*v)=0 ∧
    (2*w)*(2*v)+(-2*v)*(2*w)=0 ∧
    (2*w)*(-2*u)+(-2*v)*(-2*v) = -1 := by
  constructor
  · linear_combination -4*h
  constructor
  · ring
  constructor
  · ring
  · linear_combination -4*h

/-- Ω(X,JX) is strictly positive on nonzero phase vectors. -/
theorem pure_complex_structure_positive {u v w x y : ℝ}
    (hp : PositiveForm u v w) (hn : x≠0 ∨ y≠0) :
    0<x*(2*w*x-2*v*y)-y*(2*v*x-2*u*y) := by
  have hP : PositiveForm w (-v) u := by
    refine ⟨positive_second hp,?_⟩
    nlinarith [hp.2]
  have hq := quad_positive hP hn
  unfold quad at hq
  nlinarith

/-- J commutes with the period map when Σ is invariant. -/
theorem invariant_complex_structure_commutes {a b c d u v w : ℝ}
    (hd : a*d-b*c=1) (hi : InvariantForm a c b d u v w) :
    a*(2*v)+b*(2*w)=(2*v)*a+(-2*u)*c ∧
    a*(-2*u)+b*(-2*v)=(2*v)*b+(-2*u)*d ∧
    c*(2*v)+d*(2*w)=(2*w)*a+(-2*v)*c ∧
    c*(-2*u)+d*(-2*v)=(2*w)*b+(-2*v)*d := by
  have hdt : a*d-c*b=1 := by linear_combination hd
  obtain ⟨h1,h2,h3⟩ := invariant_intertwining hdt hi
  constructor
  · linear_combination 2*h2
  constructor
  · linear_combination -2*h1
  constructor
  · linear_combination 2*h3
  · linear_combination -2*h2

/-- Real and imaginary parts of a Wronskian-normalized complex mode
    produce a pure covariance. f=x+i y, f'=r+i s. -/
theorem normalized_mode_covariance {x y r s : ℝ} (h : 2*(y*r-x*s)=1) :
    PositiveForm (x^2+y^2) (x*r+y*s) (r^2+s^2) ∧
      (x^2+y^2)*(r^2+s^2)-(x*r+y*s)^2=1/4 := by
  have hdet : (x^2+y^2)*(r^2+s^2)-(x*r+y*s)^2=1/4 := by
    linear_combination (2*(y*r-x*s)+1)/4*h
  have hx : 0<x^2+y^2 := by
    by_contra! hh
    have hx0 : x=0 := by
      by_contra hn
      have hhx := sq_pos_of_ne_zero hn
      linarith [sq_nonneg y]
    have hy0 : y=0 := by
      by_contra hn
      have hhy := sq_pos_of_ne_zero hn
      linarith [sq_nonneg x]
    simp [hx0,hy0] at h
  exact ⟨⟨hx,by rw [hdet]; norm_num⟩,hdet⟩

/-- Explicit phase-fixed complex Cauchy data for every pure covariance. -/
theorem pure_covariance_mode_exists {u v w : ℝ} (hp : PositiveForm u v w)
    (hd : u*w-v^2=1/4) :
    ∃ x y r s : ℝ, 2*(y*r-x*s)=1 ∧
      u=x^2+y^2 ∧ v=x*r+y*s ∧ w=r^2+s^2 := by
  let x := Real.sqrt u
  have hx : 0<x := Real.sqrt_pos.2 hp.1
  have hx2 : x^2=u := Real.sq_sqrt hp.1.le
  refine ⟨x,0,v/x,-1/(2*x),?_,?_,?_,?_⟩
  · field_simp [ne_of_gt hx]; ring
  · simpa using hx2.symm
  · field_simp [ne_of_gt hx]; ring
  · field_simp [ne_of_gt hx]
    nlinarith [hx2,hd,show w*x^2=w*u by rw [hx2]]

/-- Symplectic coordinate changes preserve the covariance Gram determinant. -/
theorem symplectic_gram_det (a b c d u v w : ℝ) (hd : a*d-b*c=1) :
    (a^2*u+2*a*b*v+b^2*w)*(c^2*u+2*c*d*v+d^2*w)-
      (a*c*u+(a*d+b*c)*v+b*d*w)^2=u*w-v^2 := by
  linear_combination (a*d-b*c+1)*(u*w-v^2)*hd

/-- Exact off-diagonal/trace law for pure covariance. -/
theorem pure_covariance_edge_identity {a b c d u v w : ℝ}
    (hd : a*d-b*c=1) (hi : InvariantForm a c b d u v w)
    (hn : u*w-v^2=1/4) : b^2=4*u^2*(1-((a+d)/2)^2) := by
  have hdt : a*d-c*b=1 := by linear_combination hd
  have h := invariant_trace_identity hdt hi
  rw [hn] at h
  linear_combination 4*h

/-- If a normalized covariance component is bounded by R, a nonzero
    off-diagonal monodromy entry cannot remain fixed as the gap closes. -/
theorem pure_covariance_edge_bound {a b c d u v w R : ℝ}
    (hd : a*d-b*c=1) (ht : (a+d)^2<4)
    (hp : PositiveForm u v w) (hi : InvariantForm a c b d u v w)
    (hn : u*w-v^2=1/4) (hR : u≤R) :
    b^2≤4*R^2*(1-((a+d)/2)^2) := by
  have he := pure_covariance_edge_identity hd hi hn
  have hδ : 0≤1-((a+d)/2)^2 := by nlinarith
  have hsq : u^2≤R^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hR) (show 0≤R+u by linarith [hp.1])]
  rw [he]
  exact mul_le_mul_of_nonneg_right (by linarith) hδ

/-- Pointwise exclusion throughout any open hyperbolic energy interval. -/
theorem hyperbolic_interval_no_covariance (a b c d : ℝ → ℝ) (l h : ℝ)
    (hdet : ∀ E, a E*d E-b E*c E=1)
    (hgap : ∀ E, l<E → E<h → 4<(a E+d E)^2) :
    ∀ E, l<E → E<h → ¬ ∃ u v w, QuantumCovariance (a E) (b E) (c E) (d E) u v w := by
  intro E hl hh hc
  have he := (uncertainty_covariance_admissible_iff (a E) (b E) (c E) (d E) (hdet E)).mp hc
  have hg := hgap E hl hh
  rcases he with he | ⟨ha,_,_,hd⟩ | ⟨ha,_,_,hd⟩
  · linarith
  · rw [ha,hd] at hg
    norm_num at hg
  · rw [ha,hd] at hg
    norm_num at hg


/-- The second diagonal has the analogous exact edge law. -/
theorem pure_covariance_edge_identity_second {a b c d u v w : ℝ}
    (hd : a*d-b*c=1) (hi : InvariantForm a c b d u v w)
    (hn : u*w-v^2=1/4) : c^2=4*w^2*(1-((a+d)/2)^2) := by
  have hd' : d*a-c*b=1 := by linear_combination hd
  have hi' : InvariantForm d b c a w v u := by
    intro x y
    have hh := hi y x
    unfold quad at hh ⊢
    linear_combination hh
  have hn' : w*u-v^2=1/4 := by linear_combination hn
  have he := pure_covariance_edge_identity hd' hi' hn'
  linear_combination he

/-- Quantitative divergence criterion for either nonvanishing shear entry.
    No assumption that the limiting monodromy is diagonalizable. -/
theorem pure_covariance_edge_escape {a b c d u v w R : ℝ}
    (hd : a*d-b*c=1) (ht : (a+d)^2<4)
    (hp : PositiveForm u v w) (hi : InvariantForm a c b d u v w)
    (hn : u*w-v^2=1/4)
    (h : 4*R^2*(1-((a+d)/2)^2)<b^2 ∨
      4*R^2*(1-((a+d)/2)^2)<c^2) : R<u ∨ R<w := by
  rcases h with h | h
  · left
    by_contra! hR
    exact (not_lt_of_ge (pure_covariance_edge_bound hd ht hp hi hn hR)) h
  · right
    by_contra! hR
    have hd' : d*a-c*b=1 := by linear_combination hd
    have ht' : (d+a)^2<4 := by simpa [add_comm] using ht
    have hp' : PositiveForm w v u := by
      exact ⟨positive_second hp,by nlinarith [hp.2]⟩
    have hi' : InvariantForm d b c a w v u := by
      intro x y
      have hh := hi y x
      unfold quad at hh ⊢
      linear_combination hh
    have hn' : w*u-v^2=1/4 := by linear_combination hn
    have hb := pure_covariance_edge_bound hd' ht' hp' hi' hn' hR
    rw [add_comm d a] at hb
    exact (not_lt_of_ge hb) h

/-- Closed trace bound on a dense set extends to every energy.
    This does not yet construct a field covariance or prove the a.e. bridge. -/
theorem dense_covariance_trace_bound (a b c d : ℝ → ℝ) (S : Set ℝ)
    (ha : Continuous a) (hd : Continuous d)
    (hdet : ∀ E, a E*d E-b E*c E=1)
    (hS : closure S = Set.univ)
    (hcov : ∀ E ∈ S, ∃ u v w, QuantumCovariance (a E) (b E) (c E) (d E) u v w) :
    ∀ E, (a E+d E)^2≤4 := by
  let A : Set ℝ := {E | (a E+d E)^2≤4}
  have hclosed : IsClosed A := isClosed_le ((ha.add hd).pow 2) continuous_const
  have hsub : S ⊆ A := by
    intro E hE
    have he := (uncertainty_covariance_admissible_iff (a E) (b E) (c E) (d E) (hdet E)).mp (hcov E hE)
    change (a E+d E)^2≤4
    rcases he with he | ⟨h1,_,_,h2⟩ | ⟨h1,_,_,h2⟩
    · exact le_of_lt he
    · rw [h1,h2]; norm_num
    · rw [h1,h2]; norm_num
  have hc : closure S ⊆ A := closure_minimal hsub hclosed
  rw [hS] at hc
  intro E
  exact hc (Set.mem_univ E)

end SAP

#print axioms SAP.covariance_scale_det
#print axioms SAP.covariance_pure_factor
#print axioms SAP.pure_factor_covariance
#print axioms SAP.elliptic_covariance_ray
#print axioms SAP.covariance_ray_scale_unique
#print axioms SAP.covariance_mixed_threshold
#print axioms SAP.covariance_identity_iff
#print axioms SAP.covariance_minus_identity_iff
#print axioms SAP.pure_resonance_parameterization
#print axioms SAP.pure_complex_structure_square
#print axioms SAP.pure_complex_structure_positive
#print axioms SAP.invariant_complex_structure_commutes
#print axioms SAP.normalized_mode_covariance
#print axioms SAP.pure_covariance_mode_exists
#print axioms SAP.symplectic_gram_det
#print axioms SAP.pure_covariance_edge_identity
#print axioms SAP.pure_covariance_edge_bound
#print axioms SAP.hyperbolic_interval_no_covariance
#print axioms SAP.pure_covariance_edge_identity_second
#print axioms SAP.pure_covariance_edge_escape
#print axioms SAP.dense_covariance_trace_bound
