module
public import SAPHillForms
@[expose] public section
open Set Filter MeasureTheory
open scoped Topology MeasureTheory
namespace SAP

/-! S011: independent hyperbolic Bloch modes, discrete exponential
separation and variation of constants. The full-line L² Green operator
and its bounded inverse property are separate open obligations. -/

theorem hill_distinct_eigenvectors_independent {a b c d m n x y z w : ℝ}
    (h : HillEigenvector a b c d m x y) (g : HillEigenvector a b c d n z w)
    (hm : m≠n) : x*w-y*z≠0 := by
  obtain ⟨hx,h1,h2⟩ := h
  obtain ⟨hz,g1,g2⟩ := g
  intro hd
  have h3 : (m-n)*x*z=0 := by linear_combination -z*h1+x*g1-b*hd
  have h4 : (m-n)*y*w=0 := by linear_combination -w*h2+y*g2+c*hd
  rw [mul_assoc] at h3 h4
  have h5 : x*z=0 := (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hm)
  have h6 : y*w=0 := (mul_eq_zero.mp h4).resolve_left (sub_ne_zero.mpr hm)
  rcases hx with hx | hy
  · have hz0 : z=0 := (mul_eq_zero.mp h5).resolve_left hx
    have hw0 : w=0 := by
      rw [hz0,mul_zero,sub_zero] at hd
      exact (mul_eq_zero.mp hd).resolve_left hx
    exact hz.elim (fun hh => hh hz0) (fun hh => hh hw0)
  · have hw0 : w=0 := (mul_eq_zero.mp h6).resolve_left hy
    have hz0 : z=0 := by
      rw [hw0,mul_zero,zero_sub,neg_eq_zero] at hd
      exact (mul_eq_zero.mp hd).resolve_left hy
    exact hz.elim (fun hh => hh hz0) (fun hh => hh hw0)

theorem hill_hyperbolic_root_separation (D : ℝ) (hD : 4<D^2) :
    ∃ m n : ℝ, m^2-D*m+1=0 ∧ n^2-D*n+1=0 ∧ m*n=1 ∧
      0 < |m| ∧ |m|<1 ∧ 1 < |n| := by
  obtain ⟨m,n,hm,hn,hmn,hne⟩ := hill_hyperbolic_real_roots D hD
  have hm0 : m≠0 := by intro h; simp [h] at hmn
  have hn0 : n≠0 := by intro h; simp [h] at hmn
  have ha : |m| * |n|=1 := by rw [← abs_mul,hmn,abs_one]
  have hm1 : |m|≠1 := by
    intro hh
    have hs : m^2=1 := by rw [← sq_abs,hh]; norm_num
    have he : m*(m-n)=0 := by nlinarith
    exact hne (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hm0))
  rcases lt_or_gt_of_ne hm1 with hlt | hgt
  · have hgt' : 1 < |n| := by
      by_contra! hh
      have hle := mul_le_mul_of_nonneg_left hh (abs_nonneg m)
      linarith
    exact ⟨m,n,hm,hn,hmn,abs_pos.mpr hm0,hlt,hgt'⟩
  · have hlt' : |n|<1 := by
      by_contra! hh
      have hle := mul_le_mul_of_nonneg_left hh (abs_nonneg m)
      linarith
    exact ⟨n,m,hn,hm,by simpa [mul_comm] using hmn,abs_pos.mpr hn0,hlt',hgt⟩

theorem hill_real_bloch_from_eigenvector {q : ℝ → ℝ} {E L m x y : ℝ}
    (F : HillFrame q E) (hq : Function.Periodic q L)
    (h : HillEigenvector (F.y L) (F.z L) (F.p L) (F.r L) m x y) :
    ∃ u v : ℝ → ℝ, HillSolution q E u v ∧ u 0=x ∧ v 0=y ∧
      ∀ t, u (t+L)=m*u t ∧ v (t+L)=m*v t := by
  let u := fun t => x*F.y t+y*F.z t
  let v := fun t => x*F.p t+y*F.r t
  have hs : HillSolution q E u v := hill_linear_solution F.first F.second x y
  have hu : u 0=x := by simp [u,F.y0,F.z0]
  have hv : v 0=y := by simp [v,F.p0,F.r0]
  have huL : u L=m*x := by unfold u; linear_combination h.2.1
  have hvL : v L=m*y := by unfold v; linear_combination h.2.2
  refine ⟨u,v,hs,hu,hv,fun t => ?_⟩
  obtain ⟨h1,h2⟩ := hill_period_transfer F hq hs t
  constructor
  · rw [h1,huL,hvL]
    unfold u
    ring
  · rw [h2,huL,hvL]
    unfold v
    ring

theorem hill_hyperbolic_fundamental_pair {q : ℝ → ℝ} {E L : ℝ}
    (F : HillFrame q E) (hq : Function.Periodic q L) (hD : 4<(F.y L+F.r L)^2) :
    ∃ m n : ℝ, m*n=1 ∧ 0 < |m| ∧ |m|<1 ∧ 1 < |n| ∧
      ∃ u v z r : ℝ → ℝ, HillSolution q E u v ∧ HillSolution q E z r ∧
        (∀ t, u (t+L)=m*u t ∧ v (t+L)=m*v t) ∧
        (∀ t, z (t+L)=n*z t ∧ r (t+L)=n*r t) ∧
        (∀ t, u t*r t-v t*z t≠0) := by
  obtain ⟨m,n,hm,hn,hmn,hm0,hm1,hn1⟩ := hill_hyperbolic_root_separation _ hD
  obtain ⟨x,y,hx⟩ := (hill_real_multiplier_iff (hill_frame_det F L)).mpr hm
  obtain ⟨a,b,ha⟩ := (hill_real_multiplier_iff (hill_frame_det F L)).mpr hn
  have hne : m≠n := by intro he; rw [he] at hm1; linarith
  have hi := hill_distinct_eigenvectors_independent hx ha hne
  obtain ⟨u,v,hu,hu0,hv0,hup⟩ := hill_real_bloch_from_eigenvector F hq hx
  obtain ⟨z,r,hz,hz0,hr0,hzp⟩ := hill_real_bloch_from_eigenvector F hq ha
  refine ⟨m,n,hmn,hm0,hm1,hn1,u,v,z,r,hu,hz,hup,hzp,fun t => ?_⟩
  rw [← hill_wronskian hu hz 0 t,hu0,hv0,hz0,hr0]
  exact hi

theorem hill_bloch_forward_iterates {u : ℝ → ℝ} {m L : ℝ}
    (hp : ∀ t, u (t+L)=m*u t) (t : ℝ) (k : ℕ) :
    u (t+(k:ℝ)*L)=m^k*u t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,show t+((k:ℝ)+1)*L=(t+(k:ℝ)*L)+L by ring,hp,ih,pow_succ]
    ring

theorem hill_bloch_backward_iterates {u : ℝ → ℝ} {m L : ℝ}
    (hm : m≠0) (hp : ∀ t, u (t+L)=m*u t) (t : ℝ) (k : ℕ) :
    u (t-(k:ℝ)*L)=(m⁻¹)^k*u t := by
  have hb (s : ℝ) : u (s-L)=m⁻¹*u s := by
    have hh := hp (s-L)
    rw [sub_add_cancel] at hh
    rw [hh,← mul_assoc,inv_mul_cancel₀ hm,one_mul]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,show t-((k:ℝ)+1)*L=(t-(k:ℝ)*L)-L by ring,hb,ih,pow_succ]
    ring

theorem hill_bloch_forward_decay {u : ℝ → ℝ} {m L : ℝ}
    (hm : |m|<1) (hp : ∀ t, u (t+L)=m*u t) (t : ℝ) :
    Tendsto (fun k : ℕ => u (t+(k:ℝ)*L)) atTop (𝓝 0) := by
  have ht : Tendsto (fun k : ℕ => m^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hm
  have hh := ht.mul (tendsto_const_nhds (x:=u t))
  have he : (fun k : ℕ => u (t+(k:ℝ)*L)) = fun k => m^k*u t := funext (hill_bloch_forward_iterates hp t)
  rw [he]
  simpa only [zero_mul] using hh

/-- Variation-of-constants coefficients, with a fixed initial base point. -/
noncomputable def hillGreenA (z f : ℝ → ℝ) (W t : ℝ) : ℝ :=
  hillCellPrimitive (fun s => z s*f s/W) t
noncomputable def hillGreenB (u f : ℝ → ℝ) (W t : ℝ) : ℝ :=
  hillCellPrimitive (fun s => -u s*f s/W) t

/-- For (H-E)y=f, the inhomogeneous velocity equation has forcing -f.
The sign in these coefficients is fixed by that convention. -/
theorem hill_green_variation {q f u v z r : ℝ → ℝ} {E W : ℝ}
    (hu : HillSolution q E u v) (hz : HillSolution q E z r)
    (hf : Continuous f) (hW : W≠0) (hw : ∀ t, u t*r t-v t*z t=W) :
    let y := fun t => hillGreenA z f W t*u t+hillGreenB u f W t*z t
    let p := fun t => hillGreenA z f W t*v t+hillGreenB u f W t*r t
    (∀ t, HasDerivAt y (p t) t) ∧
    (∀ t, HasDerivAt p (-(E+q t)*y t-f t) t) := by
  dsimp only
  have huc : Continuous u := continuous_iff_continuousAt.mpr fun t => (hu.1 t).continuousAt
  have hzc : Continuous z := continuous_iff_continuousAt.mpr fun t => (hz.1 t).continuousAt
  have hA (t : ℝ) : HasDerivAt (hillGreenA z f W) (z t*f t/W) t :=
    hill_cell_primitive_deriv _ ((hzc.mul hf).div_const W) t
  have hB (t : ℝ) : HasDerivAt (hillGreenB u f W) (-u t*f t/W) t :=
    hill_cell_primitive_deriv _ ((huc.neg.mul hf).div_const W) t
  constructor
  · intro t
    exact (((hA t).mul (hu.1 t)).add ((hB t).mul (hz.1 t))).congr_deriv (by ring)
  · intro t
    apply (((hA t).mul (hu.2 t)).add ((hB t).mul (hz.2 t))).congr_deriv
    field_simp [hW]
    linear_combination -f t*(hw t)

/-- The derivative jump of the candidate Green kernel is -1, as required
for the leading differential term -d²/dt². The kernel uses z decaying to
negative infinity and u decaying to positive infinity. -/
theorem hill_green_kernel_jump (u v z r W : ℝ) (hW : W≠0)
    (hw : u*r-v*z=W) : v*z/W-u*r/W= -1 := by
  field_simp [hW]
  linarith
end SAP

#print axioms SAP.hill_distinct_eigenvectors_independent
#print axioms SAP.hill_hyperbolic_root_separation
#print axioms SAP.hill_real_bloch_from_eigenvector
#print axioms SAP.hill_hyperbolic_fundamental_pair
#print axioms SAP.hill_bloch_forward_iterates
#print axioms SAP.hill_bloch_backward_iterates
#print axioms SAP.hill_bloch_forward_decay
#print axioms SAP.hill_green_variation
#print axioms SAP.hill_green_kernel_jump
