module

public import SAPHillBands

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology MeasureTheory
namespace SAP

/-! S008: Differential expression, cell mass and cutoff residual estimates.
The differential expression below is not yet an unbounded operator on L².
No identification of its spectrum with the Bloch bands is assumed. -/

noncomputable def hillDifferential (q u : ℝ → ℝ) (t : ℝ) : ℝ :=
  -deriv (deriv u) t - q t * u t

theorem hill_differential_eigen {q : ℝ → ℝ} {E : ℝ} {u v : ℝ → ℝ}
    (h : HillSolution q E u v) (t : ℝ) : hillDifferential q u t = E * u t := by
  have he : deriv u = v := funext fun x => (h.1 x).deriv
  unfold hillDifferential
  rw [he, (h.2 t).deriv]
  ring

/-- The exact differential residual for a real cutoff. -/
theorem hill_cutoff_residual {q : ℝ → ℝ} {E : ℝ} {u v c d e : ℝ → ℝ}
    (h : HillSolution q E u v) (hc : ∀ t, HasDerivAt c (d t) t)
    (hd : ∀ t, HasDerivAt d (e t) t) (t : ℝ) :
    hillDifferential q (fun s => c s * u s) t - E * (c t * u t) =
      -e t * u t - 2 * d t * v t := by
  have hfirst : deriv (fun s => c s * u s) = fun s => d s * u s + c s * v s := by
    funext s
    exact ((hc s).mul (h.1 s)).deriv
  have hsecond := (((hd t).mul (h.1 t)).add ((hc t).mul (h.2 t))).deriv
  unfold hillDifferential
  rw [hfirst]
  change -deriv (d * u + c * v) t - q t * (c t * u t) - E * (c t * u t) =
    -e t * u t - 2 * d t * v t
  rw [hsecond]
  ring

/-- A pointwise residual bound with explicit constants, independent of energy. -/
theorem hill_cutoff_residual_bound (u v d e Q A B : ℝ)
    (hQ : u^2+v^2 ≤ Q) (hd : d^2 ≤ A) (he : e^2 ≤ B) :
    (-e*u-2*d*v)^2 ≤ (2*B+8*A)*Q := by
  have hu : u^2 ≤ Q := by nlinarith [sq_nonneg v]
  have hv : v^2 ≤ Q := by nlinarith [sq_nonneg u]
  have hA : 0 ≤ A := (sq_nonneg d).trans hd
  have hB : 0 ≤ B := (sq_nonneg e).trans he
  have h1 := mul_le_mul he hu (sq_nonneg u) hB
  have h2 := mul_le_mul hd hv (sq_nonneg v) hA
  nlinarith [sq_nonneg (e*u-2*d*v)]

def hillCellDensity (u : ℝ → ℂ) (t : ℝ) : ℝ := (u t).re^2+(u t).im^2

theorem hill_cell_density_nonnegative (u : ℝ → ℂ) (t : ℝ) : 0 ≤ hillCellDensity u t := by
  unfold hillCellDensity
  positivity

theorem hill_cell_density_continuous {q : ℝ → ℝ} {E : ℝ} {u v : ℝ → ℂ}
    (h : HillComplexSolution q E u v) : Continuous (hillCellDensity u) := by
  have hr : Continuous (fun t => (u t).re) := continuous_iff_continuousAt.mpr (fun t => (h.1.1 t).continuousAt)
  have hi : Continuous (fun t => (u t).im) := continuous_iff_continuousAt.mpr (fun t => (h.2.1 t).continuousAt)
  exact (hr.pow 2).add (hi.pow 2)

theorem hill_cell_density_periodic {u : ℝ → ℂ} {L : ℝ} {m : ℂ}
    (hm : HillUnitMultiplier m) (hp : ∀ t, u (t+L)=m*u t) :
    Function.Periodic (hillCellDensity u) L := by
  intro t
  unfold hillCellDensity
  rw [hp t]
  simp only [Complex.mul_re, Complex.mul_im]
  unfold HillUnitMultiplier at hm
  linear_combination ((u t).re^2+(u t).im^2)*hm

noncomputable def hillCellPrimitive (f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ x in (0:ℝ)..t, f x

theorem hill_cell_primitive_deriv (f : ℝ → ℝ) (hc : Continuous f) (t : ℝ) :
    HasDerivAt (hillCellPrimitive f) (f t) t := by
  exact (intervalIntegral.integral_hasStrictDerivAt_right
    (hc.intervalIntegrable (μ := volume) 0 t) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).hasDerivAt

theorem hill_cell_primitive_period (f : ℝ → ℝ) (L t : ℝ) (hc : Continuous f)
    (hp : Function.Periodic f L) :
    hillCellPrimitive f (t+L)=hillCellPrimitive f t+hillCellPrimitive f L := by
  let P := hillCellPrimitive f
  have hd (x : ℝ) : HasDerivAt (fun y => P (y+L)-P y) 0 x := by
    apply (((hill_cell_primitive_deriv f hc (x+L)).comp x ((hasDerivAt_id x).add_const L)).sub
      (hill_cell_primitive_deriv f hc x)).congr_deriv
    simp [hp x]
  have hh := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) t 0
  have h0 : P 0=0 := by simp [P,hillCellPrimitive]
  change P (t+L)-P t=P (0+L)-P 0 at hh
  rw [zero_add,h0,sub_zero] at hh
  change P (t+L)=P t+P L
  linarith

theorem hill_cell_primitive_nat (f : ℝ → ℝ) (L : ℝ) (hc : Continuous f)
    (hp : Function.Periodic f L) (n : ℕ) :
    hillCellPrimitive f ((n:ℝ)*L)=(n:ℝ)*hillCellPrimitive f L := by
  induction n with
  | zero => simp [hillCellPrimitive]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, hill_cell_primitive_period f L ((n:ℝ)*L) hc hp, ih, add_mul, one_mul]

/-- A nonzero Cauchy state cannot have its position component identically
zero in a neighborhood of the initial time. -/
theorem hill_position_nonzero_near_zero {q : ℝ → ℝ} {E : ℝ} {u v : ℝ → ℂ}
    (h : HillComplexSolution q E u v) (hn : u 0≠0 ∨ v 0≠0) {L : ℝ} (hL : 0<L) :
    ∃ t ∈ Icc (-L) L, 0 < hillCellDensity u t := by
  by_contra hno
  push Not at hno
  have hz (t : ℝ) (ht : t ∈ Icc (-L) L) : (u t).re=0 ∧ (u t).im=0 := by
    have hh := hno t ht
    unfold hillCellDensity at hh
    constructor <;> nlinarith [sq_nonneg (u t).re, sq_nonneg (u t).im]
  have hzr : (fun t : ℝ => (u t).re) =ᶠ[𝓝 (0:ℝ)] (fun _ => 0) := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hL) hL] with t ht
    exact (hz t ⟨ht.1.le, ht.2.le⟩).1
  have hzi : (fun t : ℝ => (u t).im) =ᶠ[𝓝 (0:ℝ)] (fun _ => 0) := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hL) hL] with t ht
    exact (hz t ⟨ht.1.le, ht.2.le⟩).2
  have hr := ((h.1.1 0).congr_of_eventuallyEq hzr.symm).unique (hasDerivAt_const (0:ℝ) (0:ℝ))
  have hi := ((h.2.1 0).congr_of_eventuallyEq hzi.symm).unique (hasDerivAt_const (0:ℝ) (0:ℝ))
  have hu0 : u 0=0 := Complex.ext (by simpa using (hz 0 ⟨(neg_lt_zero.mpr hL).le,hL.le⟩).1) (by simpa using (hz 0 ⟨(neg_lt_zero.mpr hL).le,hL.le⟩).2)
  have hv0 : v 0=0 := Complex.ext (by simpa using hr) (by simpa using hi)
  exact hn.elim (fun hh => hh hu0) (fun hh => hh hv0)

/-- Strictly positive mass in one period, even if the position vanishes at
zero and only its derivative is nonzero there. -/
theorem hill_bloch_cell_mass_pos {q : ℝ → ℝ} {E L : ℝ} {u v : ℝ → ℂ} {m : ℂ}
    (h : HillComplexSolution q E u v) (hn : u 0≠0 ∨ v 0≠0) (hL : 0<L)
    (hm : HillUnitMultiplier m) (hp : ∀ t, u (t+L)=m*u t ∧ v (t+L)=m*v t) :
    0 < hillCellPrimitive (hillCellDensity u) L := by
  have hc := hill_cell_density_continuous h
  have hper := hill_cell_density_periodic hm (fun t => (hp t).1)
  obtain ⟨t,ht,htp⟩ := hill_position_nonzero_near_zero h hn hL
  unfold hillCellPrimitive
  apply intervalIntegral.integral_pos hL hc.continuousOn
  · intro x _
    exact hill_cell_density_nonnegative u x
  · by_cases ht0 : 0≤t
    · exact ⟨t,⟨ht0,ht.2⟩,htp⟩
    · refine ⟨t+L,⟨by linarith [ht.1],by linarith⟩,?_⟩
      rw [hper t]
      exact htp

/-- Positive mass grows exactly linearly over an integer number of cells. -/
theorem hill_bloch_cell_mass_growth {q : ℝ → ℝ} {E L : ℝ} (hL : 0<L)
    (h : HillBlochBand q L E) :
    ∃ u v : ℝ → ℂ, HillComplexSolution q E u v ∧ (u 0≠0 ∨ v 0≠0) ∧
      ∃ M : ℝ, 0<M ∧ ∀ n : ℕ, hillCellPrimitive (hillCellDensity u) ((n:ℝ)*L)=(n:ℝ)*M := by
  obtain ⟨m,hm,u,v,hs,hn,hp⟩ := h
  exact ⟨u,v,hs,hn,hillCellPrimitive (hillCellDensity u) L,
    hill_bloch_cell_mass_pos hs hn hL hm hp,fun n => hill_cell_primitive_nat _ L
      (hill_cell_density_continuous hs) (hill_cell_density_periodic hm (fun t => (hp t).1)) n⟩

end SAP

#print axioms SAP.hill_differential_eigen
#print axioms SAP.hill_cutoff_residual
#print axioms SAP.hill_cutoff_residual_bound
#print axioms SAP.hill_cell_density_nonnegative
#print axioms SAP.hill_cell_density_continuous
#print axioms SAP.hill_cell_density_periodic
#print axioms SAP.hill_cell_primitive_deriv
#print axioms SAP.hill_cell_primitive_period
#print axioms SAP.hill_cell_primitive_nat
#print axioms SAP.hill_position_nonzero_near_zero
#print axioms SAP.hill_bloch_cell_mass_pos
#print axioms SAP.hill_bloch_cell_mass_growth
