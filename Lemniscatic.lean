module

public import Mathlib
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass

@[expose] public section

/-!
# The Gauss–Lamé Theorem — consolidated Lean certificate

Companion to S. U. Breu, *The Gauss–Lamé Theorem*, working paper v2,
4 December 2026. Lean and Mathlib v4.36.0.

Background: radiation, Λ = -3 lam, C > 0, lam > 0, real curvature K,
and signed conformal-time scale factor satisfying a'^2 = C - K a² - lam a⁴.
The reduced scalar and tensor perturbation equations are the physical inputs.

Certificate scope:
* Constructive periodic background, regular all-energy scalar Cauchy system,
  canonical crossing at real zeros and positive-energy amplitude–phase stability.
* Exact Floquet monodromy, repeated-multiplier resonances, negative-energy
  exception criterion and zero-energy drift classification.
* Tensor stability gap and secular band-edge growth, including flat and
  closed physical-mode boundedness criteria.
* Stationary KdV identities, Lax commutation, algebraic spectral isogeny,
  exact phase transfer and the flat Gaussian analytic isogeny.
* Global meromorphic background, classical Mathlib Weierstrass identification,
  actual period lattices and lattice invariants.
* Independent classical zeta and sigma definitions and local identities,
  locally uniform convergence, entire sigma and zeta' = -wp off the lattice.

The archived dependency audit at commit
75a1eebc857da0398fee78b992f39f9870100b8f accepted all 405 theorem reports,
using only propext, Classical.choice and Quot.sound. The executable source is unchanged in this documentation revision.

Scope limits: no end-to-end derivation of the perturbation equations from
Einstein's equations, nonlinear stability, physical metric regularity at zero,
full complex-energy Picard theorem, or complete classical sigma–zeta–Hermite
comparison. The latter includes sigma nonvanishing off the lattice, its
logarithmic derivative, global primitive identification and quasiperiodicity.
-/

namespace LemScalar

open Complex

/-- Weierstrass invariants of the scalar curve. -/
noncomputable def g2 (C K lam : ℝ) : ℝ := 4 * K ^ 2 / 3 - 16 * C * lam

/-- Weierstrass invariants of the scalar curve. -/
noncomputable def g3 (C K lam : ℝ) : ℝ := 32 * C * K * lam / 3 + 8 * K ^ 3 / 27

/-- The Hubble identity `(H²)'² = 4 H² ((H² + K)² + 4 C lam)` written in the scale factor,
with `(H²)' = (-2C/a³ - 2 lam a) a'` and `a'² = C - K a² - lam a⁴`. -/
theorem hubble_identity (C K lam a : ℝ) (ha : a ≠ 0) :
    (-2 * C / a ^ 3 - 2 * lam * a) ^ 2 * (C - K * a ^ 2 - lam * a ^ 4)
      = 4 * ((C - K * a ^ 2 - lam * a ^ 4) / a ^ 2) *
        (((C - K * a ^ 2 - lam * a ^ 4) / a ^ 2 + K) ^ 2 + 4 * C * lam) := by
  field_simp
  ring

/-- Factorisation of the Weierstrass cubic. -/
theorem cubic_factor (C K lam e : ℝ) :
    4 * e ^ 3 - g2 C K lam * e - g3 C K lam
      = 4 * (e - 2 * K / 3) * ((e + K / 3) ^ 2 + 4 * C * lam) := by
  simp only [g2, g3]
  ring

/-- `P = C/a² - lam a² - K/3 = H² + 2K/3` satisfies the Weierstrass relation pointwise. -/
theorem weierstrass_form (C K lam a : ℝ) (ha : a ≠ 0) :
    (-2 * C / a ^ 3 - 2 * lam * a) ^ 2 * (C - K * a ^ 2 - lam * a ^ 4)
      = 4 * (C / a ^ 2 - lam * a ^ 2 - K / 3) ^ 3
        - g2 C K lam * (C / a ^ 2 - lam * a ^ 2 - K / 3) - g3 C K lam := by
  simp only [g2, g3]
  field_simp
  ring

/-- The Bardeen potential of `u = a² Φ` is `2C/a² - 2 lam a² = 2 P + 2K/3`. -/
theorem bardeen_potential (C K lam a : ℝ) (ha : a ≠ 0) :
    2 * C / a ^ 2 - 2 * lam * a ^ 2
      = 2 * ((C - K * a ^ 2 - lam * a ^ 4) / a ^ 2 + 2 * K / 3) + 2 * K / 3 := by
  field_simp
  ring

/-- Differential form: along any solution of `a'² = C - K a² - lam a⁴` with `a ≠ 0`, the function
`P = C a⁻² - lam a² - K/3` has derivative `(-2C/a³ - 2 lam a) a'` and satisfies
`P'² = 4P³ - g2 P - g3`. -/
theorem hubble_weierstrass (C K lam : ℝ) (a : ℝ → ℝ) (v t : ℝ) (ha : a t ≠ 0)
    (hd : HasDerivAt a v t) (hF : v ^ 2 = C - K * a t ^ 2 - lam * a t ^ 4) :
    HasDerivAt (fun s => C * (a s ^ 2)⁻¹ - lam * a s ^ 2 - K / 3)
        ((-2 * C / a t ^ 3 - 2 * lam * a t) * v) t ∧
      ((-2 * C / a t ^ 3 - 2 * lam * a t) * v) ^ 2
        = 4 * (C * (a t ^ 2)⁻¹ - lam * a t ^ 2 - K / 3) ^ 3
          - g2 C K lam * (C * (a t ^ 2)⁻¹ - lam * a t ^ 2 - K / 3) - g3 C K lam := by
  constructor
  · have h2 : HasDerivAt (fun s => a s ^ 2) (2 * a t * v) t := by
      have hfun : (fun s => a s ^ 2) = (fun y => a y * a y) := by
        funext s
        ring
      rw [hfun]
      exact (hd.mul hd).congr_deriv (by ring)
    have hinv := h2.inv (pow_ne_zero 2 ha)
    have htot := ((hinv.const_mul C).sub (h2.const_mul lam)).sub_const (K / 3)
    refine htot.congr_deriv ?_
    field_simp
  · rw [mul_pow, hF]
    simp only [g2, g3]
    field_simp
    ring

/-- Flat case `C = lam = 1`: `H' = a''/a - H² = -(1 + a⁴)/a²` with `a'' = -2a³`. -/
theorem hp_flat (a : ℝ) (ha : a ≠ 0) :
    -2 * a ^ 3 / a - (1 - a ^ 4) / a ^ 2 = -(1 + a ^ 4) / a ^ 2 := by
  field_simp
  ring

/-- Flat case: the Mukhanov potential `2(H'/H)² - 2H²` equals `8a²/(1 - a⁴)`. -/
theorem mukhanov_flat (a : ℝ) (ha : a ≠ 0) (h1 : 1 - a ^ 4 ≠ 0) :
    2 * (-(1 + a ^ 4) / a ^ 2) ^ 2 / ((1 - a ^ 4) / a ^ 2) - 2 * ((1 - a ^ 4) / a ^ 2)
      = 8 * a ^ 2 / (1 - a ^ 4) := by
  field_simp
  ring

/-- The quadratic factor over `ℂ`. -/
theorem edge_factor (C K lam s : ℝ) (hs : s ^ 2 = C * lam) (e : ℂ) :
    (e + (K : ℂ) / 3) ^ 2 + 4 * (C : ℂ) * (lam : ℂ)
      = (e + (K : ℂ) / 3 - 2 * I * (s : ℂ)) * (e + (K : ℂ) / 3 + 2 * I * (s : ℂ)) := by
  have h2 : (C : ℂ) * (lam : ℂ) = (s : ℂ) ^ 2 := by exact_mod_cast hs.symm
  have hI : I ^ 2 = (-1 : ℂ) := I_sq
  linear_combination 4 * h2 + 4 * (s : ℂ) ^ 2 * hI

/-- The Weierstrass cubic over `ℂ` has the roots `2K/3` and `-K/3 ± 2i√(C lam)`. -/
theorem cubic_factor_complex (C K lam s : ℝ) (hs : s ^ 2 = C * lam) (e : ℂ) :
    4 * e ^ 3 - (g2 C K lam : ℂ) * e - (g3 C K lam : ℂ)
      = 4 * (e - 2 * (K : ℂ) / 3) * (e - (-(K : ℂ) / 3 + 2 * I * (s : ℂ)))
        * (e - (-(K : ℂ) / 3 - 2 * I * (s : ℂ))) := by
  have h2 : (C : ℂ) * (lam : ℂ) = (s : ℂ) ^ 2 := by exact_mod_cast hs.symm
  have hI : I ^ 2 = (-1 : ℂ) := I_sq
  simp only [g2, g3]
  push_cast
  linear_combination 16 * (e - 2 * (K : ℂ) / 3) * h2
    + 16 * (e - 2 * (K : ℂ) / 3) * (s : ℂ) ^ 2 * hI

/-- Band edges `E = 2K/3 - e` belonging to the three roots. -/
theorem band_edges (K s : ℝ) :
    2 * (K : ℂ) / 3 - 2 * (K : ℂ) / 3 = 0 ∧
    2 * (K : ℂ) / 3 - (-(K : ℂ) / 3 + 2 * I * (s : ℂ)) = (K : ℂ) - 2 * I * (s : ℂ) ∧
    2 * (K : ℂ) / 3 - (-(K : ℂ) / 3 - 2 * I * (s : ℂ)) = (K : ℂ) + 2 * I * (s : ℂ) := by
  refine ⟨by ring, by ring, by ring⟩

/-- Flat scalar invariants `g2 = -16`, `g3 = 0` (units `C = lam = 1`). -/
theorem g2_flat : g2 1 0 1 = -16 := by
  norm_num [g2]

/-- Flat scalar invariants `g2 = -16`, `g3 = 0` (units `C = lam = 1`). -/
theorem g3_flat : g3 1 0 1 = 0 := by
  norm_num [g3]

/-- `((1 + i)/2)⁴ = -1/4`: multiplication by `1 + i` in `ℤ[i]`. -/
theorem gauss_root : ((1 + I) / 2 : ℂ) ^ 4 = -1 / 4 := by
  have hI : I ^ 2 = (-1 : ℂ) := I_sq
  linear_combination ((I ^ 2 + 4 * I + 5) / 16) * hI

/-- The rescaling `μ = (1 + i)/2` sends the lemniscatic invariant `g2 = 4` to `μ⁻⁴ · 4 = -16`. -/
theorem gauss_g2 : (((1 + I) / 2 : ℂ)⁻¹) ^ 4 * 4 = -16 := by
  rw [inv_pow, gauss_root]
  norm_num

/-- Homogeneity of the Weierstrass equation with `g3 = 0`: if `p'² = 4p³ - g p`, then
`q(z) = μ⁻² p(z/μ)` satisfies `q'² = 4q³ - (μ⁻⁴ g) q`. -/
theorem weierstrass_scaling (p p' : ℂ → ℂ) (g μ : ℂ)
    (hd : ∀ z, HasDerivAt p (p' z) z) (hode : ∀ z, p' z ^ 2 = 4 * p z ^ 3 - g * p z) (z : ℂ) :
    HasDerivAt (fun w => μ⁻¹ ^ 2 * p (w / μ)) (μ⁻¹ ^ 3 * p' (z / μ)) z ∧
      (μ⁻¹ ^ 3 * p' (z / μ)) ^ 2
        = 4 * (μ⁻¹ ^ 2 * p (z / μ)) ^ 3 - (μ⁻¹ ^ 4 * g) * (μ⁻¹ ^ 2 * p (z / μ)) := by
  constructor
  · have h1 : HasDerivAt (fun w : ℂ => w / μ) (1 / μ) z := (hasDerivAt_id' z).div_const μ
    have h2 := ((hd (z / μ)).comp z h1).const_mul (μ⁻¹ ^ 2)
    exact h2.congr_deriv (by ring)
  · rw [mul_pow, hode (z / μ)]
    ring

/-- Tensor band edge `h = 1 + m`: `sn'' + (1 + m - 2m sn²) sn = 0` for any Jacobi system. -/
theorem lame_sn (m : ℝ) (sn cn dn : ℝ → ℝ)
    (hc : ∀ u, HasDerivAt cn (-(sn u * dn u)) u)
    (hd : ∀ u, HasDerivAt dn (-(m * (sn u * cn u))) u)
    (h1 : ∀ u, sn u ^ 2 + cn u ^ 2 = 1) (h2 : ∀ u, dn u ^ 2 + m * sn u ^ 2 = 1) (u : ℝ) :
    HasDerivAt (fun x => cn x * dn x) (-((1 + m) - 2 * m * sn u ^ 2) * sn u) u :=
  ((hc u).mul (hd u)).congr_deriv
    (by linear_combination (-sn u) * h2 u + (-m * sn u) * h1 u)

/-- Tensor band edge `h = 1`: `cn'' + (1 - 2m sn²) cn = 0` for any Jacobi system. -/
theorem lame_cn (m : ℝ) (sn cn dn : ℝ → ℝ)
    (hs : ∀ u, HasDerivAt sn (cn u * dn u) u)
    (hd : ∀ u, HasDerivAt dn (-(m * (sn u * cn u))) u)
    (h2 : ∀ u, dn u ^ 2 + m * sn u ^ 2 = 1) (u : ℝ) :
    HasDerivAt (fun x => -(sn x * dn x)) (-(1 - 2 * m * sn u ^ 2) * cn u) u :=
  ((hs u).mul (hd u)).neg.congr_deriv (by linear_combination (-cn u) * h2 u)

/-- Tensor band edge `h = m`: `dn'' + (m - 2m sn²) dn = 0` for any Jacobi system. -/
theorem lame_dn (m : ℝ) (sn cn dn : ℝ → ℝ)
    (hs : ∀ u, HasDerivAt sn (cn u * dn u) u)
    (hc : ∀ u, HasDerivAt cn (-(sn u * dn u)) u)
    (h1 : ∀ u, sn u ^ 2 + cn u ^ 2 = 1) (u : ℝ) :
    HasDerivAt (fun x => -(m * (sn x * cn x))) (-(m - 2 * m * sn u ^ 2) * dn u) u :=
  (((hs u).mul (hc u)).const_mul m).neg.congr_deriv (by linear_combination (-m * dn u) * h1 u)

/-- The closed background: if `c'² = (1 - c²)(1 - m + m c²)` (the cn equation), then `A ω c'`
and `A c` satisfy `a'² = C - a² - lam a⁴` with `ω² = 1 + 2 lam A²`, `m ω² = lam A²`,
`C = A²(1 + lam A²)`. -/
theorem cn_friedmann (A ω m lam C c c' : ℝ) (hω : ω ^ 2 = 1 + 2 * lam * A ^ 2)
    (hm : m * ω ^ 2 = lam * A ^ 2) (hC : C = A ^ 2 * (1 + lam * A ^ 2))
    (hc : c' ^ 2 = (1 - c ^ 2) * (1 - m + m * c ^ 2)) :
    (A * ω * c') ^ 2 = C - (A * c) ^ 2 - lam * (A * c) ^ 4 := by
  linear_combination A ^ 2 * ω ^ 2 * hc + A ^ 2 * (1 - c ^ 2) * hω
    - A ^ 2 * (1 - c ^ 2) ^ 2 * hm - hC

end LemScalar

#print axioms LemScalar.hubble_identity
#print axioms LemScalar.cubic_factor
#print axioms LemScalar.weierstrass_form
#print axioms LemScalar.bardeen_potential
#print axioms LemScalar.hubble_weierstrass
#print axioms LemScalar.hp_flat
#print axioms LemScalar.mukhanov_flat
#print axioms LemScalar.edge_factor
#print axioms LemScalar.cubic_factor_complex
#print axioms LemScalar.band_edges
#print axioms LemScalar.g2_flat
#print axioms LemScalar.g3_flat
#print axioms LemScalar.gauss_root
#print axioms LemScalar.gauss_g2
#print axioms LemScalar.weierstrass_scaling
#print axioms LemScalar.lame_sn
#print axioms LemScalar.lame_cn
#print axioms LemScalar.lame_dn
#print axioms LemScalar.cn_friedmann

namespace LemScalar

/-! ## Package B: constructive amplitude and regular first-order system
The scalar variable is q = a*u. The auxiliary variable p is normalized so that
q' = (D'/2D) q + (a²/D) p, p' = (D'/2D) p - (N a²/D) q.
Here D = v² + E a² and N = E ((E-K)² + 4 C lam).
No analytic continuation or global existence is assumed in the algebraic lemmas.
-/

noncomputable def ampSq (a v E : ℝ) : ℝ := v^2 + E*a^2
noncomputable def phaseSq (C K lam E : ℝ) : ℝ := E*((E-K)^2+4*C*lam)
noncomputable def ampJet (a v E K lam : ℝ) : ℝ :=
  2*a*v*(E-K-2*lam*a^2)
noncomputable def ampJet2 (a v E K lam : ℝ) : ℝ :=
  2*(v^2+a*(-K*a-2*lam*a^3))*(E-K-2*lam*a^2)-8*lam*a^2*v^2

/-- Strict positivity, including at a zero or a turnaround. -/
theorem ampSq_pos (a v C K lam E : ℝ) (hC : 0 < C) (hE : 0 < E)
    (hF : v^2 = C-K*a^2-lam*a^4) : 0 < ampSq a v E := by
  unfold ampSq
  by_cases ha : a = 0
  · subst a
    have hv : v^2 = C := by simpa using hF
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
    rw [hv]
    exact hC
  · have h : 0 < a^2 := sq_pos_of_ne_zero ha
    nlinarith [mul_pos hE h, sq_nonneg v]

/-- The squared phase speed constant is strictly positive. -/
theorem phaseSq_pos (C K lam E : ℝ) (hC : 0 < C) (hl : 0 < lam)
    (hE : 0 < E) : 0 < phaseSq C K lam E := by
  unfold phaseSq
  apply mul_pos hE
  nlinarith [sq_nonneg (E-K), mul_pos hC hl]

/-- The first amplitude jet follows from the background ODE. -/
theorem ampSq_deriv (a v : ℝ → ℝ) (E K lam t : ℝ)
    (ha : HasDerivAt a (v t) t)
    (hv : HasDerivAt v (-K*a t-2*lam*a t^3) t) :
    HasDerivAt (fun s => ampSq (a s) (v s) E)
      (ampJet (a t) (v t) E K lam) t := by
  unfold ampSq ampJet
  exact ((hv.pow 2).add ((ha.pow 2).const_mul E)).congr_deriv (by ring)

/-- The second amplitude jet follows by the product rule. -/
theorem ampJet_deriv (a v : ℝ → ℝ) (E K lam t : ℝ)
    (ha : HasDerivAt a (v t) t)
    (hv : HasDerivAt v (-K*a t-2*lam*a t^3) t) :
    HasDerivAt (fun s => ampJet (a s) (v s) E K lam)
      (ampJet2 (a t) (v t) E K lam) t := by
  unfold ampJet ampJet2
  have hc : HasDerivAt (fun s => E-K-2*lam*a s^2)
      (- (2*lam*(2*a t*v t))) t := by
    exact ((hasDerivAt_const t (E-K)).sub ((ha.pow 2).const_mul (2*lam))).congr_deriv (by ring)
  have hb := ((ha.const_mul (2:ℝ)).mul hv).mul hc
  exact hb.congr_deriv (by
    simp only [Pi.mul_apply]
    ring)

/-- The denominator-free amplitude identity.  This is the key cancellation in
    the constructive proof and holds at the zeros as well. -/
theorem amplitude_identity (a v C K lam E : ℝ)
    (hF : v^2 = C-K*a^2-lam*a^4) :
    a*(2*ampSq a v E*ampJet2 a v E K lam - (ampJet a v E K lam)^2
      +4*(E-K+2*lam*a^2)*(ampSq a v E)^2-4*phaseSq C K lam E*a^4)
      -4*v*ampSq a v E*ampJet a v E K lam = 0 := by
  unfold ampSq ampJet ampJet2 phaseSq
  linear_combination (16*E*a^5*lam)*hF

/-- The coefficient of q in the transformed scalar ODE. -/
theorem rescaled_potential (a v C K lam E : ℝ) (ha : a ≠ 0)
    (hF : v^2 = C-K*a^2-lam*a^4) :
    2*v^2/a^2-(-K*a-2*lam*a^3)/a-(2*C/a^2-2*lam*a^2)+E
      = E-K+2*lam*a^2 := by
  rw [hF]
  field_simp
  ring

/-- Pointwise algebra for the conserved energy of the regular first-order system. -/
theorem regular_energy_identity (D d a N q p : ℝ) (hD : D ≠ 0) :
    (2*N*q*(d/(2*D)*q+a^2/D*p)+2*p*(d/(2*D)*p-N*a^2/D*q))*D
      -(N*q^2+p^2)*d = 0 := by
  field_simp
  ring

/-- A positive quadratic invariant bounds the rescaled scalar variable. -/
theorem regular_energy_bound (D N q p J : ℝ) (hN : 0 < N)
    (hJ : N*q^2+p^2 = J*D) : q^2 ≤ J*D/N := by
  apply (le_div_iff₀ hN).2
  nlinarith [sq_nonneg p]

end LemScalar

#print axioms LemScalar.ampSq_pos
#print axioms LemScalar.phaseSq_pos
#print axioms LemScalar.ampSq_deriv
#print axioms LemScalar.ampJet_deriv
#print axioms LemScalar.amplitude_identity
#print axioms LemScalar.rescaled_potential
#print axioms LemScalar.regular_energy_identity
#print axioms LemScalar.regular_energy_bound

namespace LemScalar

/-! ## Package C: global conservation and uniqueness of the regular system.
The independent coefficient D is positive along the complete trajectory.
The identification with the singular scalar ODE is established in Package D
and the later all-energy and canonical-crossing results.
-/

noncomputable def regularEnergy (N D q p : ℝ) : ℝ := (N*q^2+p^2)/D

/-- Actual differentiation of the invariant, not just a polynomial identity. -/
theorem regularEnergy_deriv (D a q p : ℝ → ℝ) (N d t : ℝ)
    (hD : D t ≠ 0) (hd : HasDerivAt D d t)
    (hq : HasDerivAt q (d/(2*D t)*q t+(a t)^2/D t*p t) t)
    (hp : HasDerivAt p (d/(2*D t)*p t-N*(a t)^2/D t*q t) t) :
    HasDerivAt (fun s => regularEnergy N (D s) (q s) (p s)) 0 t := by
  unfold regularEnergy
  have hn := ((hq.pow 2).const_mul N).add (hp.pow 2)
  apply (hn.div hd hD).congr_deriv
  simp only [Pi.add_apply, Pi.pow_apply]
  have he := regular_energy_identity (D t) d (a t) N (q t) (p t) hD
  apply (div_eq_iff (pow_ne_zero 2 hD)).2
  linear_combination he

/-- Global conservation along every differentiable trajectory of the system. -/
theorem regularEnergy_constant (D a q p d : ℝ → ℝ) (N : ℝ)
    (hD : ∀ t, 0 < D t) (hd : ∀ t, HasDerivAt D (d t) t)
    (hq : ∀ t, HasDerivAt q (d t/(2*D t)*q t+(a t)^2/D t*p t) t)
    (hp : ∀ t, HasDerivAt p (d t/(2*D t)*p t-N*(a t)^2/D t*q t) t)
    (s t : ℝ) : regularEnergy N (D s) (q s) (p s) =
      regularEnergy N (D t) (q t) (p t) := by
  have h (x : ℝ) := regularEnergy_deriv D a q p N (d x) x (ne_of_gt (hD x)) (hd x) (hq x) (hp x)
  exact is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt) (fun x => (h x).deriv) s t

/-- A uniform upper bound on D gives a uniform bound on both solution coordinates. -/
theorem regularEnergy_uniform_bound (N D q p J B : ℝ)
    (hN : 0 < N) (hD : 0 < D) (hB : D ≤ B)
    (hJ : regularEnergy N D q p = J) :
    q^2 ≤ J*B/N ∧ p^2 ≤ J*B := by
  unfold regularEnergy at hJ
  have he := (div_eq_iff (ne_of_gt hD)).mp hJ
  have hj : 0 ≤ J := by
    rw [← hJ]
    exact div_nonneg (add_nonneg (mul_nonneg hN.le (sq_nonneg q)) (sq_nonneg p)) hD.le
  have hb := mul_le_mul_of_nonneg_left hB hj
  constructor
  · apply (le_div_iff₀ hN).2
    nlinarith [sq_nonneg p]
  · nlinarith [mul_nonneg hN.le (sq_nonneg q)]

/-- A zero invariant forces the whole regular state to vanish. -/
theorem regularEnergy_zero (N D q p : ℝ) (hN : 0 < N) (hD : 0 < D)
    (h : regularEnergy N D q p = 0) : q = 0 ∧ p = 0 := by
  unfold regularEnergy at h
  have he := (div_eq_iff (ne_of_gt hD)).mp h
  have hq : q^2 = 0 := by
    by_contra hn
    have hpos : 0 < q^2 := lt_of_le_of_ne (sq_nonneg q) (Ne.symm hn)
    nlinarith [mul_pos hN hpos, sq_nonneg p]
  have hp : p^2 = 0 := by nlinarith
  exact ⟨sq_eq_zero_iff.mp hq, sq_eq_zero_iff.mp hp⟩

/-- Uniqueness of a global regular trajectory with zero initial data. -/
theorem regularSystem_zero_unique (D a q p d : ℝ → ℝ) (N s : ℝ)
    (hN : 0 < N) (hD : ∀ t, 0 < D t)
    (hd : ∀ t, HasDerivAt D (d t) t)
    (hq : ∀ t, HasDerivAt q (d t/(2*D t)*q t+(a t)^2/D t*p t) t)
    (hp : ∀ t, HasDerivAt p (d t/(2*D t)*p t-N*(a t)^2/D t*q t) t)
    (hqs : q s = 0) (hps : p s = 0) (t : ℝ) : q t = 0 ∧ p t = 0 := by
  apply regularEnergy_zero N (D t) (q t) (p t) hN (hD t)
  rw [regularEnergy_constant D a q p d N hD hd hq hp t s]
  simp [regularEnergy, hqs, hps]

/-- Uniqueness for arbitrary common initial data, by linearity and the positive invariant. -/
theorem regularSystem_unique (D a q₁ p₁ q₂ p₂ d : ℝ → ℝ) (N s : ℝ)
    (hN : 0 < N) (hD : ∀ t, 0 < D t)
    (hd : ∀ t, HasDerivAt D (d t) t)
    (hq₁ : ∀ t, HasDerivAt q₁ (d t/(2*D t)*q₁ t+(a t)^2/D t*p₁ t) t)
    (hp₁ : ∀ t, HasDerivAt p₁ (d t/(2*D t)*p₁ t-N*(a t)^2/D t*q₁ t) t)
    (hq₂ : ∀ t, HasDerivAt q₂ (d t/(2*D t)*q₂ t+(a t)^2/D t*p₂ t) t)
    (hp₂ : ∀ t, HasDerivAt p₂ (d t/(2*D t)*p₂ t-N*(a t)^2/D t*q₂ t) t)
    (hqs : q₁ s = q₂ s) (hps : p₁ s = p₂ s) (t : ℝ) : q₁ t = q₂ t ∧ p₁ t = p₂ t := by
  have hq (x : ℝ) : HasDerivAt (fun y => q₁ y-q₂ y)
      (d x/(2*D x)*(q₁ x-q₂ x)+(a x)^2/D x*(p₁ x-p₂ x)) x :=
    ((hq₁ x).sub (hq₂ x)).congr_deriv (by ring)
  have hp (x : ℝ) : HasDerivAt (fun y => p₁ y-p₂ y)
      (d x/(2*D x)*(p₁ x-p₂ x)-N*(a x)^2/D x*(q₁ x-q₂ x)) x :=
    ((hp₁ x).sub (hp₂ x)).congr_deriv (by ring)
  have hh := regularSystem_zero_unique D a (fun y => q₁ y-q₂ y) (fun y => p₁ y-p₂ y) d N s
    hN hD hd hq hp (sub_eq_zero.mpr hqs) (sub_eq_zero.mpr hps) t
  exact ⟨sub_eq_zero.mp hh.1, sub_eq_zero.mp hh.2⟩

end LemScalar

#print axioms LemScalar.regularEnergy_deriv
#print axioms LemScalar.regularEnergy_constant
#print axioms LemScalar.regularEnergy_uniform_bound
#print axioms LemScalar.regularEnergy_zero
#print axioms LemScalar.regularSystem_zero_unique
#print axioms LemScalar.regularSystem_unique

namespace LemScalar

/-! ## Package D: the invertible scalar/regular state transformation.
All identities below use a ≠ 0 only in the scalar coordinates. The regular
coordinates themselves have no pole. The matching class is defined by a global
solution of the regular system; identification with complex meromorphic germs
is a separate analytic assertion, not a consequence of differentiability. -/

noncomputable def scalarV (C lam E a : ℝ) : ℝ := 2*C/a^2-2*lam*a^2-E
noncomputable def scalarP (a v C lam D u w : ℝ) : ℝ :=
  (a*D*w+v*(C+lam*a^4)*u)/a^2
noncomputable def scalarW (a v C lam D q p : ℝ) : ℝ :=
  (a^3*p-v*(C+lam*a^4)*q)/(a^2*D)

/-- The two state maps are inverses at every regular point. -/
theorem scalar_frame_inverse (a v C lam D u w q p : ℝ)
    (ha : a ≠ 0) (hD : D ≠ 0) :
    (a*u)/a = u ∧ scalarW a v C lam D (a*u) (scalarP a v C lam D u w) = w ∧
    a*(q/a) = q ∧ scalarP a v C lam D (q/a) (scalarW a v C lam D q p) = p := by
  unfold scalarW scalarP
  constructor
  · field_simp [ha]
  constructor
  · field_simp [ha, hD]; ring
  constructor
  · field_simp [ha]
  · field_simp [ha, hD]; ring

/-- First scalar equation under the inverse state map. -/
theorem scalar_frame_q (a v C K lam E u w : ℝ) (ha : a ≠ 0)
    (hD : ampSq a v E ≠ 0) (hF : v^2 = C-K*a^2-lam*a^4) :
    v*u+a*w = ampJet a v E K lam/(2*ampSq a v E)*(a*u)
       +a^2/ampSq a v E*scalarP a v C lam (ampSq a v E) u w := by
  have hC : C = v^2+K*a^2+lam*a^4 := by linarith
  unfold scalarP
  field_simp [ha, hD]
  rw [hC]
  unfold ampSq ampJet
  ring

set_option maxHeartbeats 2000000 in
/-- Second scalar equation under the inverse state map, including all coefficient jets. -/
theorem scalar_frame_p (a v C K lam E u w : ℝ) (ha : a ≠ 0)
    (hD : ampSq a v E ≠ 0) (hF : v^2 = C-K*a^2-lam*a^4) :
    (((v*ampSq a v E+a*ampJet a v E K lam)*w+a*ampSq a v E*(scalarV C lam E a*u)
      +((-K*a-2*lam*a^3)*(C+lam*a^4)+v*(4*lam*a^3*v))*u
      +v*(C+lam*a^4)*w)*a^2
      -(a*ampSq a v E*w+v*(C+lam*a^4)*u)*(2*a*v))/(a^2)^2
      = ampJet a v E K lam/(2*ampSq a v E)*scalarP a v C lam (ampSq a v E) u w
        -phaseSq C K lam E*a^2/ampSq a v E*(a*u) := by
  have hC : C = v^2+K*a^2+lam*a^4 := by linarith
  unfold scalarP scalarV
  field_simp [ha, hD]
  rw [hC]
  unfold ampSq ampJet phaseSq
  ring

/-- Actual differential map: any scalar solution yields a regular-system solution
    at each point where the scalar equation is defined. -/
theorem scalar_to_regular (a v u w : ℝ → ℝ) (C K lam E t : ℝ)
    (ha0 : a t ≠ 0) (hD : ampSq (a t) (v t) E ≠ 0)
    (hF : (v t)^2 = C-K*(a t)^2-lam*(a t)^4)
    (ha : HasDerivAt a (v t) t)
    (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t)
    (hu : HasDerivAt u (w t) t)
    (hw : HasDerivAt w (scalarV C lam E (a t)*u t) t) :
    HasDerivAt (fun s => a s*u s)
      (ampJet (a t) (v t) E K lam/(2*ampSq (a t) (v t) E)*(a t*u t)
       +(a t)^2/ampSq (a t) (v t) E*scalarP (a t) (v t) C lam (ampSq (a t) (v t) E) (u t) (w t)) t ∧
    HasDerivAt (fun s => scalarP (a s) (v s) C lam (ampSq (a s) (v s) E) (u s) (w s))
      (ampJet (a t) (v t) E K lam/(2*ampSq (a t) (v t) E)*scalarP (a t) (v t) C lam (ampSq (a t) (v t) E) (u t) (w t)
       -phaseSq C K lam E*(a t)^2/ampSq (a t) (v t) E*(a t*u t)) t := by
  have hd := ampSq_deriv a v E K lam t ha hv
  have hb : HasDerivAt (fun s => C+lam*(a s)^4) (4*lam*(a t)^3*v t) t :=
    ((hasDerivAt_const t C).add ((ha.pow 4).const_mul lam)).congr_deriv (by ring)
  have hnum := ((ha.mul hd).mul hw).add ((hv.mul hb).mul hu)
  constructor
  · exact (ha.mul hu).congr_deriv (scalar_frame_q (a t) (v t) C K lam E (u t) (w t) ha0 hD hF)
  · unfold scalarP
    apply (hnum.div (ha.pow 2) (pow_ne_zero 2 ha0)).congr_deriv
    have hh := scalar_frame_p (a t) (v t) C K lam E (u t) (w t) ha0 hD hF
    simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply] at *
    unfold scalarP at hh
    (convert hh using 1); norm_num; ring

/-- First scalar equation under the forward state map. -/
theorem regular_frame_u (a v C K lam E q p : ℝ) (ha : a ≠ 0)
    (hD : ampSq a v E ≠ 0) (hF : v^2 = C-K*a^2-lam*a^4) :
    ((ampJet a v E K lam/(2*ampSq a v E)*q+a^2/ampSq a v E*p)*a-q*v)/a^2
      = scalarW a v C lam (ampSq a v E) q p := by
  have hC : C = v^2+K*a^2+lam*a^4 := by linarith
  unfold scalarW
  field_simp [ha, hD]
  rw [hC]
  unfold ampSq ampJet
  ring

set_option maxHeartbeats 2000000 in
/-- Second scalar equation under the forward state map. -/
theorem regular_frame_w (a v C K lam E q p : ℝ) (ha : a ≠ 0)
    (hD : ampSq a v E ≠ 0) (hF : v^2 = C-K*a^2-lam*a^4) :
    let D := ampSq a v E
    let d := ampJet a v E K lam
    let N := phaseSq C K lam E
    let Q := d/(2*D)*q+a^2/D*p
    let P := d/(2*D)*p-N*a^2/D*q
    (((3*a^2*v)*p+a^3*P-(((-K*a-2*lam*a^3)*(C+lam*a^4)+v*(4*lam*a^3*v))*q+v*(C+lam*a^4)*Q))*(a^2*D)
       -(a^3*p-v*(C+lam*a^4)*q)*(2*a*v*D+a^2*d))/(a^2*D)^2
      = scalarV C lam E a*(q/a) := by
  dsimp only
  have hC : C = v^2+K*a^2+lam*a^4 := by linarith
  unfold scalarV
  field_simp [ha, hD]
  rw [hC]
  unfold ampSq ampJet phaseSq
  ring

/-- Actual differential map from the global regular state to the scalar ODE. -/
theorem regular_to_scalar (a v q p : ℝ → ℝ) (C K lam E t : ℝ)
    (ha0 : a t ≠ 0) (hD : ampSq (a t) (v t) E ≠ 0)
    (hF : (v t)^2 = C-K*(a t)^2-lam*(a t)^4)
    (ha : HasDerivAt a (v t) t)
    (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t)
    (hq : HasDerivAt q (ampJet (a t) (v t) E K lam/(2*ampSq (a t) (v t) E)*q t
       +(a t)^2/ampSq (a t) (v t) E*p t) t)
    (hp : HasDerivAt p (ampJet (a t) (v t) E K lam/(2*ampSq (a t) (v t) E)*p t
       -phaseSq C K lam E*(a t)^2/ampSq (a t) (v t) E*q t) t) :
    HasDerivAt (fun s => q s/a s) (scalarW (a t) (v t) C lam (ampSq (a t) (v t) E) (q t) (p t)) t ∧
    HasDerivAt (fun s => scalarW (a s) (v s) C lam (ampSq (a s) (v s) E) (q s) (p s))
      (scalarV C lam E (a t)*(q t/a t)) t := by
  have hd := ampSq_deriv a v E K lam t ha hv
  have hb : HasDerivAt (fun s => C+lam*(a s)^4) (4*lam*(a t)^3*v t) t :=
    ((hasDerivAt_const t C).add ((ha.pow 4).const_mul lam)).congr_deriv (by ring)
  have hn := ((ha.pow 3).mul hp).sub ((hv.mul hb).mul hq)
  have ht := (ha.pow 2).mul hd
  constructor
  · exact (hq.div ha ha0).congr_deriv (regular_frame_u (a t) (v t) C K lam E (q t) (p t) ha0 hD hF)
  · unfold scalarW
    apply (hn.div ht (mul_ne_zero (pow_ne_zero 2 ha0) hD)).congr_deriv
    have hh := regular_frame_w (a t) (v t) C K lam E (q t) (p t) ha0 hD hF
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply] at *
    convert hh using 1; ring

/-- No division at a crossing: a zero is simple and D is exactly C. -/
theorem crossing_frame_data (a v C K lam E : ℝ) (hC : 0 < C)
    (hF : v^2 = C-K*a^2-lam*a^4) (ha : a = 0) :
    v ≠ 0 ∧ ampSq a v E = C ∧ ampJet a v E K lam = 0 := by
  subst a
  have hv : v^2 = C := by simpa using hF
  have hv0 : v ≠ 0 := by
    intro h
    rw [h] at hv
    norm_num at hv
    linarith
  exact ⟨hv0, by simpa [ampSq] using hv, by simp [ampJet]⟩

/-- The scalar state map is antisymmetric under a half-cycle background flip. -/
theorem scalar_frame_flip (a v C lam D q p : ℝ) :
    q/(-a) = -(q/a) ∧ scalarW (-a) (-v) C lam D q p = -scalarW a v C lam D q p := by
  constructor
  · exact div_neg q
  · unfold scalarW
    simp only [neg_sq]
    rw [show (-a)^3 = -(a^3) by ring]
    ring

/-- Symplectic determinant of the scalar frame (q,p) -> (u,u'). -/
theorem scalar_frame_det (a D : ℝ) (ha : a ≠ 0) (hD : D ≠ 0) :
    (1/a)*(a^3/(a^2*D)) = 1/D := by
  rw [show a^3 = a*a^2 by ring]
  field_simp [ha, hD]

end LemScalar

#print axioms LemScalar.scalar_frame_inverse
#print axioms LemScalar.scalar_frame_q
#print axioms LemScalar.scalar_frame_p
#print axioms LemScalar.scalar_to_regular
#print axioms LemScalar.regular_frame_u
#print axioms LemScalar.regular_frame_w
#print axioms LemScalar.regular_to_scalar
#print axioms LemScalar.crossing_frame_data
#print axioms LemScalar.scalar_frame_flip
#print axioms LemScalar.scalar_frame_det

namespace LemScalar

/-! ## Package E: explicit globally defined flow and exact monodromy.
The regular state uses a positive scale D and positive constant ν, with N=ν².
The angle is the actual integral, not an assumed Floquet multiplier. -/

open MeasureTheory
open scoped Matrix

noncomputable def cycleAngle (D a : ℝ → ℝ) (nu s t : ℝ) : ℝ :=
  ∫ x in s..t, nu*(a x)^2/D x

/-- The phase is constructed by integrating a continuous coefficient. -/
theorem cycleAngle_deriv (D a : ℝ → ℝ) (nu s t : ℝ)
    (hD : ∀ x, 0 < D x) (hcD : Continuous D) (hca : Continuous a) :
    HasDerivAt (cycleAngle D a nu s) (nu*(a t)^2/D t) t := by
  have hc : Continuous (fun x => nu*(a x)^2/D x) :=
    (continuous_const.mul (hca.pow 2)).div hcD (fun x => ne_of_gt (hD x))
  exact (intervalIntegral.integral_hasStrictDerivAt_right
    (hc.intervalIntegrable s t) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).hasDerivAt

/-- Construct a global trajectory from the amplitude and angle, for arbitrary coefficients. -/
theorem regular_trig_solution (D a d theta : ℝ → ℝ) (nu A B : ℝ)
    (hD : ∀ t, 0 < D t) (hd : ∀ t, HasDerivAt D (d t) t)
    (htheta : ∀ t, HasDerivAt theta (nu*(a t)^2/D t) t) (t : ℝ) :
    let q := fun x => Real.sqrt (D x)*(A*Real.cos (theta x)+B*Real.sin (theta x))
    let p := fun x => nu*Real.sqrt (D x)*(B*Real.cos (theta x)-A*Real.sin (theta x))
    HasDerivAt q (d t/(2*D t)*q t+(a t)^2/D t*p t) t ∧
    HasDerivAt p (d t/(2*D t)*p t-nu^2*(a t)^2/D t*q t) t := by
  dsimp only
  have hr := (hd t).sqrt (ne_of_gt (hD t))
  have hcos := (Real.hasDerivAt_cos (theta t)).comp t (htheta t)
  have hsin := (Real.hasDerivAt_sin (theta t)).comp t (htheta t)
  have hs : (Real.sqrt (D t))^2 = D t := Real.sq_sqrt (hD t).le
  have hs0 : Real.sqrt (D t) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (hD t))
  constructor
  · apply (hr.mul ((hcos.const_mul A).add (hsin.const_mul B))).congr_deriv
    simp only [Pi.add_apply, Function.comp_apply]
    generalize hR : Real.sqrt (D t) = R at hs hs0 ⊢
    rw [← hs]
    field_simp [hs0]
    ring
  · apply ((hr.const_mul nu).mul ((hcos.const_mul B).sub (hsin.const_mul A))).congr_deriv
    simp only [Pi.sub_apply, Function.comp_apply]
    generalize hR : Real.sqrt (D t) = R at hs hs0 ⊢
    rw [← hs]
    field_simp [hs0]
    ring

/-- Global existence with arbitrary regular initial data, not only uniqueness. -/
theorem regularFlow_exists (D a d : ℝ → ℝ) (nu s q0 p0 : ℝ)
    (hnu : 0 < nu) (hD : ∀ t, 0 < D t) (hd : ∀ t, HasDerivAt D (d t) t)
    (hca : Continuous a) :
    ∃ q p : ℝ → ℝ, q s = q0 ∧ p s = p0 ∧
      (∀ t, HasDerivAt q (d t/(2*D t)*q t+(a t)^2/D t*p t) t) ∧
      (∀ t, HasDerivAt p (d t/(2*D t)*p t-nu^2*(a t)^2/D t*q t) t) := by
  have hcD : Continuous D := continuous_iff_continuousAt.2 (fun t => (hd t).continuousAt)
  let theta := cycleAngle D a nu s
  let A := q0/Real.sqrt (D s)
  let B := p0/(nu*Real.sqrt (D s))
  let q := fun t => Real.sqrt (D t)*(A*Real.cos (theta t)+B*Real.sin (theta t))
  let p := fun t => nu*Real.sqrt (D t)*(B*Real.cos (theta t)-A*Real.sin (theta t))
  have hs0 : Real.sqrt (D s) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (hD s))
  have ht0 : theta s = 0 := by simp [theta, cycleAngle]
  have ht (t : ℝ) := cycleAngle_deriv D a nu s t hD hcD hca
  refine ⟨q,p,?_,?_,?_,?_⟩
  · dsimp only [q]
    rw [ht0, Real.cos_zero, Real.sin_zero]
    dsimp only [A, B]
    field_simp [hs0, ne_of_gt hnu]
    ring
  · dsimp only [p]
    rw [ht0, Real.cos_zero, Real.sin_zero]
    dsimp only [A, B]
    field_simp [hs0, ne_of_gt hnu]
    ring
  · intro t
    exact (regular_trig_solution D a d theta nu A B hD hd ht t).1
  · intro t
    exact (regular_trig_solution D a d theta nu A B hD hd ht t).2

/-- Every global regular solution is the explicit flow. This uses the uniqueness
    theorem of Package C and has no Floquet or spectral hypothesis. -/
theorem regularFlow_formula (D a d q p : ℝ → ℝ) (nu s t : ℝ)
    (hnu : 0 < nu) (hD : ∀ x, 0 < D x) (hd : ∀ x, HasDerivAt D (d x) x)
    (hca : Continuous a)
    (hq : ∀ x, HasDerivAt q (d x/(2*D x)*q x+(a x)^2/D x*p x) x)
    (hp : ∀ x, HasDerivAt p (d x/(2*D x)*p x-nu^2*(a x)^2/D x*q x) x) :
    q t = Real.sqrt (D t)*(q s/Real.sqrt (D s)*Real.cos (cycleAngle D a nu s t)
      +p s/(nu*Real.sqrt (D s))*Real.sin (cycleAngle D a nu s t)) ∧
    p t = nu*Real.sqrt (D t)*(p s/(nu*Real.sqrt (D s))*Real.cos (cycleAngle D a nu s t)
      -q s/Real.sqrt (D s)*Real.sin (cycleAngle D a nu s t)) := by
  have hcD : Continuous D := continuous_iff_continuousAt.2 (fun x => (hd x).continuousAt)
  let theta := cycleAngle D a nu s
  let A := q s/Real.sqrt (D s)
  let B := p s/(nu*Real.sqrt (D s))
  let Q := fun x => Real.sqrt (D x)*(A*Real.cos (theta x)+B*Real.sin (theta x))
  let P := fun x => nu*Real.sqrt (D x)*(B*Real.cos (theta x)-A*Real.sin (theta x))
  have hs0 : Real.sqrt (D s) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (hD s))
  have ht0 : theta s = 0 := by simp [theta, cycleAngle]
  have ht (x : ℝ) := cycleAngle_deriv D a nu s x hD hcD hca
  have hQ : Q s = q s := by
    dsimp only [Q]
    rw [ht0, Real.cos_zero, Real.sin_zero]
    dsimp only [A, B]
    field_simp [hs0, ne_of_gt hnu]
    ring
  have hP : P s = p s := by
    dsimp only [P]
    rw [ht0, Real.cos_zero, Real.sin_zero]
    dsimp only [A, B]
    field_simp [hs0, ne_of_gt hnu]
    ring
  exact regularSystem_unique D a q p Q P d (nu^2) s (sq_pos_of_ne_zero (ne_of_gt hnu)) hD hd hq hp
    (fun x => (regular_trig_solution D a d theta nu A B hD hd ht x).1)
    (fun x => (regular_trig_solution D a d theta nu A B hD hd ht x).2) hQ.symm hP.symm t

/-- D is half-cycle periodic when both background coordinates reverse. -/
theorem ampSq_flip (a v E : ℝ) : ampSq (-a) (-v) E = ampSq a v E := by
  unfold ampSq
  ring

/-- A periodic coefficient has a phase advance independent of the starting phase. -/
theorem cycleAngle_periodic (D a : ℝ → ℝ) (nu L s : ℝ)
    (hD : ∀ t, 0 < D t) (hcD : Continuous D) (hca : Continuous a)
    (hDp : ∀ t, D (t+L) = D t) (hap : ∀ t, a (t+L) = -a t) :
    cycleAngle D a nu s (s+L) = cycleAngle D a nu 0 L := by
  let f := cycleAngle D a nu 0
  have hf (t : ℝ) := cycleAngle_deriv D a nu 0 t hD hcD hca
  have hg (t : ℝ) : HasDerivAt (fun x => f (x+L)-f x) 0 t := by
    have hh := ((hf (t+L)).comp t ((hasDerivAt_id t).add_const L)).sub (hf t)
    apply hh.congr_deriv
    simp only [mul_one, hDp, hap, neg_sq, sub_self]
  have hconst := is_const_of_deriv_eq_zero (fun x => (hg x).differentiableAt) (fun x => (hg x).deriv) s 0
  have hsub : cycleAngle D a nu s (s+L) = f (s+L)-f s := by
    dsimp only [f, cycleAngle]
    have hc : Continuous (fun x => nu*(a x)^2/D x) :=
      (continuous_const.mul (hca.pow 2)).div hcD (fun x => ne_of_gt (hD x))
    have hh := intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (μ := volume) 0 s) (hc.intervalIntegrable (μ := volume) s (s+L))
    linarith
  rw [hsub, hconst]
  simp [f, cycleAngle]

/-- The regular state is rotated by the exact angle after a period. -/
theorem regularFlow_period (D a d q p : ℝ → ℝ) (nu L s : ℝ)
    (hnu : 0 < nu) (hD : ∀ t, 0 < D t) (hd : ∀ t, HasDerivAt D (d t) t)
    (hca : Continuous a) (hDp : ∀ t, D (t+L) = D t) (hap : ∀ t, a (t+L) = -a t)
    (hq : ∀ t, HasDerivAt q (d t/(2*D t)*q t+(a t)^2/D t*p t) t)
    (hp : ∀ t, HasDerivAt p (d t/(2*D t)*p t-nu^2*(a t)^2/D t*q t) t) :
    let T := cycleAngle D a nu 0 L
    q (s+L) = q s*Real.cos T+p s/nu*Real.sin T ∧
    p (s+L) = p s*Real.cos T-nu*q s*Real.sin T := by
  dsimp only
  have hcD : Continuous D := continuous_iff_continuousAt.2 (fun t => (hd t).continuousAt)
  have hf := regularFlow_formula D a d q p nu s (s+L) hnu hD hd hca hq hp
  rw [hDp s, cycleAngle_periodic D a nu L s hD hcD hca hDp hap] at hf
  have hs0 : Real.sqrt (D s) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (hD s))
  constructor
  · rw [hf.1]
    field_simp [hs0, ne_of_gt hnu]
  · rw [hf.2]
    field_simp [hs0, ne_of_gt hnu]

/-- The physical state, expressed in its fixed scalar frame, has the negative
    rotation as monodromy. These are actual component equalities. -/
theorem scalar_monodromy_action (a v C lam D nu T q p qnext pnext : ℝ)
    (hq : qnext = q*Real.cos T+p/nu*Real.sin T)
    (hp : pnext = p*Real.cos T-nu*q*Real.sin T) :
    qnext/(-a) = (-q*Real.cos T-p/nu*Real.sin T)/a ∧
    scalarW (-a) (-v) C lam D qnext pnext =
      scalarW a v C lam D (-q*Real.cos T-p/nu*Real.sin T) (-p*Real.cos T+nu*q*Real.sin T) := by
  rw [hq, hp]
  constructor
  · rw [div_neg, ← neg_div]
    congr 1
    ring
  · rw [(scalar_frame_flip a v C lam D _ _).2]
    unfold scalarW
    ring

/-- Negative rotation in the normalized (q,p/ν) frame. -/
noncomputable def scalarMonodromy (T : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-Real.cos T, -Real.sin T; Real.sin T, -Real.cos T]

/-- Trace and determinant of the actual normalized rotation matrix. -/
theorem scalarMonodromy_trace_det (T : ℝ) :
    Matrix.trace (scalarMonodromy T) = -2*Real.cos T ∧
    (scalarMonodromy T).det = 1 := by
  constructor
  · simp only [Matrix.trace, Fin.sum_univ_two]
    change -Real.cos T + -Real.cos T = -2*Real.cos T
    ring
  · rw [Matrix.det_fin_two]
    simp [scalarMonodromy]
    nlinarith [Real.sin_sq_add_cos_sq T]

/-- Trace bound, including the resonant values ±2. -/
theorem scalarMonodromy_trace_bound (T : ℝ) : |Matrix.trace (scalarMonodromy T)| ≤ 2 := by
  rw [(scalarMonodromy_trace_det T).1, abs_le]
  constructor <;> linarith [Real.neg_one_le_cos T, Real.cos_le_one T]

/-- At a repeated multiplier the matrix is scalar, so no Jordan block appears. -/
theorem scalarMonodromy_resonant (T : ℝ) (h : Real.cos T = 1 ∨ Real.cos T = -1) :
    scalarMonodromy T = (-Real.cos T) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hs : Real.sin T = 0 := by
    rcases h with h | h <;> nlinarith [Real.sin_sq_add_cos_sq T]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scalarMonodromy, hs]

/-- An additional invariant: normalized monodromy is exactly orthogonal. -/
theorem scalarMonodromy_orthogonal (T : ℝ) :
    (scalarMonodromy T).transpose * scalarMonodromy T = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scalarMonodromy, Matrix.mul_apply, Fin.sum_univ_two] <;>
    nlinarith [Real.sin_sq_add_cos_sq T]

end LemScalar

#print axioms LemScalar.cycleAngle_deriv
#print axioms LemScalar.regular_trig_solution
#print axioms LemScalar.regularFlow_exists
#print axioms LemScalar.regularFlow_formula
#print axioms LemScalar.ampSq_flip
#print axioms LemScalar.cycleAngle_periodic
#print axioms LemScalar.regularFlow_period
#print axioms LemScalar.scalar_monodromy_action
#print axioms LemScalar.scalarMonodromy_trace_det
#print axioms LemScalar.scalarMonodromy_trace_bound
#print axioms LemScalar.scalarMonodromy_resonant
#print axioms LemScalar.scalarMonodromy_orthogonal

namespace LemScalar

/-! ## D/E integration and additional structural results. -/

/-- An explicit uniform amplitude bound; no periodicity or compactness argument is needed. -/
theorem ampSq_explicit_bound (a v C K lam E : ℝ) (hl : 0 < lam)
    (hF : v^2 = C-K*a^2-lam*a^4) :
    ampSq a v E ≤ C+(E-K)^2/(4*lam) := by
  have h : 4*lam*(ampSq a v E-C) ≤ (E-K)^2 := by
    unfold ampSq
    nlinarith [sq_nonneg (2*lam*a^2-(E-K)), congrArg (fun x : ℝ => 4*lam*x) hF]
  have hh : ampSq a v E-C ≤ (E-K)^2/(4*lam) :=
    (le_div_iff₀ (by positivity : 0 < 4*lam)).2 (by linarith)
  linarith

/-- A conserved positive energy gives a global explicit bound even without periodicity. -/
theorem background_global_bound (a v q p : ℝ → ℝ) (C K lam E s t : ℝ)
    (hC : 0 < C) (hl : 0 < lam) (hE : 0 < E)
    (hF : ∀ x, (v x)^2 = C-K*(a x)^2-lam*(a x)^4)
    (ha : ∀ x, HasDerivAt a (v x) x)
    (hv : ∀ x, HasDerivAt v (-K*a x-2*lam*(a x)^3) x)
    (hq : ∀ x, HasDerivAt q (ampJet (a x) (v x) E K lam/(2*ampSq (a x) (v x) E)*q x
       +(a x)^2/ampSq (a x) (v x) E*p x) x)
    (hp : ∀ x, HasDerivAt p (ampJet (a x) (v x) E K lam/(2*ampSq (a x) (v x) E)*p x
       -phaseSq C K lam E*(a x)^2/ampSq (a x) (v x) E*q x) x) :
    let N := phaseSq C K lam E
    let B := C+(E-K)^2/(4*lam)
    let J := regularEnergy N (ampSq (a s) (v s) E) (q s) (p s)
    (q t)^2 ≤ J*B/N ∧ (p t)^2 ≤ J*B := by
  dsimp only
  let D := fun x => ampSq (a x) (v x) E
  let d := fun x => ampJet (a x) (v x) E K lam
  let N := phaseSq C K lam E
  have hD (x : ℝ) : 0 < D x := ampSq_pos (a x) (v x) C K lam E hC hE (hF x)
  have hd (x : ℝ) : HasDerivAt D (d x) x := ampSq_deriv a v E K lam x (ha x) (hv x)
  have hJ := regularEnergy_constant D a q p d N hD hd hq hp t s
  exact regularEnergy_uniform_bound N (D t) (q t) (p t) _ _ (phaseSq_pos C K lam E hC hl hE)
    (hD t) (ampSq_explicit_bound (a t) (v t) C K lam E hl (hF t)) hJ

/-- The velocity flip follows by differentiating the scale-factor flip. -/
theorem background_velocity_flip (a v : ℝ → ℝ) (L t : ℝ)
    (ha : ∀ x, HasDerivAt a (v x) x) (hap : ∀ x, a (x+L) = -a x) :
    v (t+L) = -v t := by
  have hh := (ha (t+L)).comp t ((hasDerivAt_id t).add_const L)
  have h1 : HasDerivAt (fun x => a (x+L)) (v (t+L)) t := by simpa [Function.comp_def] using hh
  have hf : (fun x => a (x+L)) = (fun x => -a x) := funext hap
  rw [hf] at h1
  exact h1.unique ((ha t).neg)

/-- Fundamental real scalar matching theorem. Arbitrary regular scalar Cauchy data
    give a global regular state whose scalar representative solves the original ODE
    at every nonzero scale factor. The matching class is the global regular lift. -/
theorem scalar_global_lift_exists (a v : ℝ → ℝ) (C K lam E s u0 w0 : ℝ)
    (hC : 0 < C) (hl : 0 < lam) (hE : 0 < E) (has : a s ≠ 0)
    (hF : ∀ x, (v x)^2 = C-K*(a x)^2-lam*(a x)^4)
    (ha : ∀ x, HasDerivAt a (v x) x)
    (hv : ∀ x, HasDerivAt v (-K*a x-2*lam*(a x)^3) x) :
    let D := fun x => ampSq (a x) (v x) E
    let d := fun x => ampJet (a x) (v x) E K lam
    let N := phaseSq C K lam E
    ∃ q p : ℝ → ℝ,
      q s/a s = u0 ∧ scalarW (a s) (v s) C lam (D s) (q s) (p s) = w0 ∧
      (∀ x, HasDerivAt q (d x/(2*D x)*q x+(a x)^2/D x*p x) x) ∧
      (∀ x, HasDerivAt p (d x/(2*D x)*p x-N*(a x)^2/D x*q x) x) ∧
      (∀ x, a x ≠ 0 →
        HasDerivAt (fun y => q y/a y) (scalarW (a x) (v x) C lam (D x) (q x) (p x)) x ∧
        HasDerivAt (fun y => scalarW (a y) (v y) C lam (D y) (q y) (p y))
          (scalarV C lam E (a x)*(q x/a x)) x) := by
  dsimp only
  let D := fun x => ampSq (a x) (v x) E
  let d := fun x => ampJet (a x) (v x) E K lam
  let N := phaseSq C K lam E
  let nu := Real.sqrt N
  have hN : 0 < N := phaseSq_pos C K lam E hC hl hE
  have hnu : 0 < nu := Real.sqrt_pos.2 hN
  have hnu2 : nu^2 = N := Real.sq_sqrt hN.le
  have hD (x : ℝ) : 0 < D x := ampSq_pos (a x) (v x) C K lam E hC hE (hF x)
  have hd (x : ℝ) : HasDerivAt D (d x) x := ampSq_deriv a v E K lam x (ha x) (hv x)
  have hca : Continuous a := continuous_iff_continuousAt.2 (fun x => (ha x).continuousAt)
  obtain ⟨q,p,hqs,hps,hq,hp⟩ := regularFlow_exists D a d nu s (a s*u0)
    (scalarP (a s) (v s) C lam (D s) u0 w0) hnu hD hd hca
  rw [hnu2] at hp
  have hi := scalar_frame_inverse (a s) (v s) C lam (D s) u0 w0 (q s) (p s) has (ne_of_gt (hD s))
  refine ⟨q,p,?_,?_,hq,hp,?_⟩
  · rw [hqs]
    exact hi.1
  · rw [hqs,hps]
    exact hi.2.1
  · intro x hx
    exact regular_to_scalar a v q p C K lam E x hx (ne_of_gt (hD x)) (hF x) (ha x) (hv x) (hq x) (hp x)

/-- Injectivity of scalar Cauchy coordinates at a regular point; combined with
    regularSystem_unique this gives uniqueness of the global lift. -/
theorem scalar_frame_injective (a v C lam D q1 p1 q2 p2 : ℝ)
    (ha : a ≠ 0) (hD : D ≠ 0)
    (hu : q1/a = q2/a)
    (hw : scalarW a v C lam D q1 p1 = scalarW a v C lam D q2 p2) : q1=q2 ∧ p1=p2 := by
  have h1 := scalar_frame_inverse a v C lam D 0 0 q1 p1 ha hD
  have h2 := scalar_frame_inverse a v C lam D 0 0 q2 p2 ha hD
  constructor
  · calc
      q1 = a*(q1/a) := h1.2.2.1.symm
      _ = a*(q2/a) := by rw [hu]
      _ = q2 := h2.2.2.1
  · calc
      p1 = scalarP a v C lam D (q1/a) (scalarW a v C lam D q1 p1) := h1.2.2.2.symm
      _ = scalarP a v C lam D (q2/a) (scalarW a v C lam D q2 p2) := by rw [hu,hw]
      _ = p2 := h2.2.2.2

/-- Scalar-frame conjugacy preserves the trace of the actual normalized monodromy. -/
theorem scalarMonodromy_conjugate_trace (T : ℝ) (F G : Matrix (Fin 2) (Fin 2) ℝ)
    (h : G*F = 1) : Matrix.trace (F*scalarMonodromy T*G) = -2*Real.cos T := by
  calc
    Matrix.trace (F*scalarMonodromy T*G) = Matrix.trace (G*(F*scalarMonodromy T)) :=
      Matrix.trace_mul_comm _ _
    _ = Matrix.trace (scalarMonodromy T) := by rw [← mul_assoc,h,one_mul]
    _ = -2*Real.cos T := (scalarMonodromy_trace_det T).1

end LemScalar

#print axioms LemScalar.ampSq_explicit_bound
#print axioms LemScalar.background_global_bound
#print axioms LemScalar.background_velocity_flip
#print axioms LemScalar.scalar_global_lift_exists
#print axioms LemScalar.scalar_frame_injective
#print axioms LemScalar.scalarMonodromy_conjugate_trace

namespace LemScalar

/-- Explicit scalar Cauchy frame in the normalized coordinates (q,p/ν). -/
noncomputable def scalarFrame (a v C lam D nu : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1/a, 0; -v*(C+lam*a^4)/(a^2*D), a*nu/D]

/-- Explicit inverse, with no choice of an eigenvector or branch at resonances. -/
noncomputable def scalarFrameInv (a v C lam D nu : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a, 0; v*(C+lam*a^4)/(a^2*nu), D/(a*nu)]

/-- Both compositions are the identity in the nonsingular scalar frame. -/
theorem scalarFrame_inverse (a v C lam D nu : ℝ) (ha : a ≠ 0) (hD : D ≠ 0) (hn : nu ≠ 0) :
    scalarFrameInv a v C lam D nu * scalarFrame a v C lam D nu = 1 ∧
    scalarFrame a v C lam D nu * scalarFrameInv a v C lam D nu = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [scalarFrame, scalarFrameInv, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [ha,hD,hn] <;> ring

/-- Monodromy expressed in the original scalar Cauchy frame. -/
noncomputable def scalarCauchyMonodromy (a v C lam D nu T : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  scalarFrame a v C lam D nu * scalarMonodromy T * scalarFrameInv a v C lam D nu

/-- The trace is intrinsic, not merely the trace in a specially selected basis. -/
theorem scalarCauchyMonodromy_trace (a v C lam D nu T : ℝ)
    (ha : a ≠ 0) (hD : D ≠ 0) (hn : nu ≠ 0) :
    Matrix.trace (scalarCauchyMonodromy a v C lam D nu T) = -2*Real.cos T := by
  exact scalarMonodromy_conjugate_trace T _ _ (scalarFrame_inverse a v C lam D nu ha hD hn).1

/-- Connect the exact angle and the physical state update to the Friedmann data. -/
theorem background_scalar_period (a v q p : ℝ → ℝ) (C K lam E L s : ℝ)
    (hC : 0 < C) (hl : 0 < lam) (hE : 0 < E)
    (hF : ∀ x, (v x)^2 = C-K*(a x)^2-lam*(a x)^4)
    (ha : ∀ x, HasDerivAt a (v x) x)
    (hv : ∀ x, HasDerivAt v (-K*a x-2*lam*(a x)^3) x)
    (hap : ∀ x, a (x+L) = -a x)
    (hq : ∀ x, HasDerivAt q (ampJet (a x) (v x) E K lam/(2*ampSq (a x) (v x) E)*q x
       +(a x)^2/ampSq (a x) (v x) E*p x) x)
    (hp : ∀ x, HasDerivAt p (ampJet (a x) (v x) E K lam/(2*ampSq (a x) (v x) E)*p x
       -phaseSq C K lam E*(a x)^2/ampSq (a x) (v x) E*q x) x) :
    let D := fun x => ampSq (a x) (v x) E
    let nu := Real.sqrt (phaseSq C K lam E)
    let T := cycleAngle D a nu 0 L
    q (s+L)/a (s+L) = (-q s*Real.cos T-p s/nu*Real.sin T)/a s ∧
    scalarW (a (s+L)) (v (s+L)) C lam (D (s+L)) (q (s+L)) (p (s+L)) =
      scalarW (a s) (v s) C lam (D s) (-q s*Real.cos T-p s/nu*Real.sin T)
        (-p s*Real.cos T+nu*q s*Real.sin T) := by
  dsimp only
  let D := fun x => ampSq (a x) (v x) E
  let d := fun x => ampJet (a x) (v x) E K lam
  let nu := Real.sqrt (phaseSq C K lam E)
  have hN := phaseSq_pos C K lam E hC hl hE
  have hnu : 0 < nu := Real.sqrt_pos.2 hN
  have hnu2 : nu^2 = phaseSq C K lam E := Real.sq_sqrt hN.le
  have hD (x : ℝ) : 0 < D x := ampSq_pos (a x) (v x) C K lam E hC hE (hF x)
  have hd (x : ℝ) : HasDerivAt D (d x) x := ampSq_deriv a v E K lam x (ha x) (hv x)
  have hca : Continuous a := continuous_iff_continuousAt.2 (fun x => (ha x).continuousAt)
  have hvp (x : ℝ) := background_velocity_flip a v L x ha hap
  have hDp (x : ℝ) : D (x+L) = D x := by
    dsimp only [D]
    rw [hap x,hvp x]
    exact ampSq_flip (a x) (v x) E
  have hp' (x : ℝ) : HasDerivAt p (d x/(2*D x)*p x-nu^2*(a x)^2/D x*q x) x := by
    rw [hnu2]
    exact hp x
  have hh := regularFlow_period D a d q p nu L s hnu hD hd hca hDp hap hq hp'
  change q (s+L)/a (s+L) = _ ∧ scalarW (a (s+L)) (v (s+L)) C lam (D (s+L)) _ _ = _
  rw [hap s,hvp s,hDp s]
  exact scalar_monodromy_action (a s) (v s) C lam (D s) nu (cycleAngle D a nu 0 L)
    (q s) (p s) (q (s+L)) (p (s+L)) hh.1 hh.2

/-- Any two global lifts agreeing in scalar Cauchy data at a regular slice agree everywhere. -/
theorem scalar_global_lift_unique (D a d q1 p1 q2 p2 : ℝ → ℝ) (N v C lam s t : ℝ)
    (hN : 0 < N) (hD : ∀ x, 0 < D x) (hd : ∀ x, HasDerivAt D (d x) x)
    (has : a s ≠ 0)
    (hq1 : ∀ x, HasDerivAt q1 (d x/(2*D x)*q1 x+(a x)^2/D x*p1 x) x)
    (hp1 : ∀ x, HasDerivAt p1 (d x/(2*D x)*p1 x-N*(a x)^2/D x*q1 x) x)
    (hq2 : ∀ x, HasDerivAt q2 (d x/(2*D x)*q2 x+(a x)^2/D x*p2 x) x)
    (hp2 : ∀ x, HasDerivAt p2 (d x/(2*D x)*p2 x-N*(a x)^2/D x*q2 x) x)
    (hu : q1 s/a s = q2 s/a s)
    (hw : scalarW (a s) v C lam (D s) (q1 s) (p1 s) = scalarW (a s) v C lam (D s) (q2 s) (p2 s)) :
    q1 t = q2 t ∧ p1 t = p2 t := by
  have hi := scalar_frame_injective (a s) v C lam (D s) (q1 s) (p1 s) (q2 s) (p2 s)
    has (ne_of_gt (hD s)) hu hw
  exact regularSystem_unique D a q1 p1 q2 p2 d N s hN hD hd hq1 hp1 hq2 hp2 hi.1 hi.2 t

end LemScalar

#print axioms LemScalar.scalarFrame_inverse
#print axioms LemScalar.scalarCauchyMonodromy_trace
#print axioms LemScalar.background_scalar_period
#print axioms LemScalar.scalar_global_lift_unique

namespace LemScalar
open scoped Matrix

/-- The normalized monodromy matrix acts on the two coordinates by the negative rotation. -/
theorem scalarMonodromy_action_vec (T q p : ℝ) :
    scalarMonodromy T *ᵥ ![q,p] =
      ![-q*Real.cos T-p*Real.sin T, -p*Real.cos T+q*Real.sin T] := by
  funext i
  fin_cases i <;> simp [scalarMonodromy, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- The regular scalar state has zero first derivative at the crossing, not a pole. -/
theorem crossing_state_deriv (a v q p : ℝ → ℝ) (C K lam E t : ℝ)
    (hC : 0 < C) (ha0 : a t = 0)
    (hF : (v t)^2 = C-K*(a t)^2-lam*(a t)^4)
    (hq : HasDerivAt q (ampJet (a t) (v t) E K lam/(2*ampSq (a t) (v t) E)*q t
       +(a t)^2/ampSq (a t) (v t) E*p t) t)
    (hp : HasDerivAt p (ampJet (a t) (v t) E K lam/(2*ampSq (a t) (v t) E)*p t
       -phaseSq C K lam E*(a t)^2/ampSq (a t) (v t) E*q t) t) :
    HasDerivAt q 0 t ∧ HasDerivAt p 0 t := by
  have h := crossing_frame_data (a t) (v t) C K lam E hC hF ha0
  rw [h.2.2,ha0] at hq hp
  simpa using And.intro hq hp

end LemScalar

#print axioms LemScalar.scalarMonodromy_action_vec
#print axioms LemScalar.crossing_state_deriv

/-! ## F: a polynomial crossing frame valid at every real spectral parameter.
This frame avoids division by the positive-energy amplitude, which can vanish
at turning points when E <= 0. The only background constant denominator is C.
-/
namespace LemScalar

noncomputable def allEnergyF (a v C K E : ℝ) : ℝ := (E-K)*(a*v)/C
noncomputable def allEnergyB (a v C K lam E : ℝ) : ℝ :=
  2*lam-(E-K)*lam*a^2/C+(E-K)^2*v^2/C^2
noncomputable def allEnergyFJet (a v C K lam E : ℝ) : ℝ :=
  (E-K)*(v^2+a*(-K*a-2*lam*a^3))/C

/-- The new frame coefficient has the indicated actual derivative. -/
theorem allEnergyF_deriv (a v : ℝ → ℝ) (C K lam E t : ℝ)
    (ha : HasDerivAt a (v t) t)
    (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t) :
    HasDerivAt (fun x => allEnergyF (a x) (v x) C K E)
      (allEnergyFJet (a t) (v t) C K lam E) t := by
  unfold allEnergyF allEnergyFJet
  exact (((ha.mul hv).const_mul (E-K)).div_const C).congr_deriv (by ring)

/-- Cancellation of the apparent pole, valid also at a=0 and E<=0. -/
theorem allEnergy_cancellation (a v C K lam E : ℝ) (hC : C ≠ 0)
    (hF : v^2 = C-K*a^2-lam*a^4) :
    allEnergyFJet a v C K lam E + (allEnergyF a v C K E)^2
      -2*(E-K)*v^2/C + E-K+2*lam*a^2
      = a^2*allEnergyB a v C K lam E := by
  have hCeq : C=v^2+K*a^2+lam*a^4 := by linarith
  unfold allEnergyFJet allEnergyF allEnergyB
  field_simp [hC]
  rw [hCeq]
  ring

/-- Pointwise second-order identity for q'=f q+a^2 r, r'=-B q-f r.
    No spectral sign restriction enters this identity. -/
theorem allEnergy_q_equation (a v C K lam E q r : ℝ) (hC : C ≠ 0)
    (ha : a ≠ 0) (hF : v^2 = C-K*a^2-lam*a^4) :
    let f := allEnergyF a v C K E
    let b := allEnergyB a v C K lam E
    let Q := f*q+a^2*r
    let R := -b*q-f*r
    allEnergyFJet a v C K lam E*q+f*Q+2*a*v*r+a^2*R
      -2*v/a*Q+(E-K+2*lam*a^2)*q = 0 := by
  dsimp only
  have hCeq : C=v^2+K*a^2+lam*a^4 := by linarith
  unfold allEnergyFJet allEnergyF allEnergyB
  field_simp [hC, ha]
  rw [hCeq]
  ring

/-- The all-energy state frame has determinant one and a pointwise inverse. -/
theorem allEnergy_frame_inverse (a v f u w q r : ℝ) (ha : a ≠ 0) :
    (a*u)/a = u ∧
    a*((a*w+(v-a*f)*u)/a^2)+(a*f-v)*(a*u)/a^2 = w ∧
    a*(q/a) = q ∧
    (a*(a*r+(a*f-v)*q/a^2)+(v-a*f)*(q/a))/a^2 = r := by
  constructor
  · field_simp [ha]
  constructor
  · field_simp [ha]; ring
  constructor
  · field_simp [ha]
  · field_simp [ha]; ring

/-- Actual derivative of the determinant of two all-energy trajectories. -/
theorem allEnergy_wronskian_deriv (a f b q1 r1 q2 r2 : ℝ → ℝ) (t : ℝ)
    (hq1 : HasDerivAt q1 (f t*q1 t+(a t)^2*r1 t) t)
    (hr1 : HasDerivAt r1 (-b t*q1 t-f t*r1 t) t)
    (hq2 : HasDerivAt q2 (f t*q2 t+(a t)^2*r2 t) t)
    (hr2 : HasDerivAt r2 (-b t*q2 t-f t*r2 t) t) :
    HasDerivAt (fun x => q1 x*r2 x-r1 x*q2 x) 0 t := by
  exact ((hq1.mul hr2).sub (hr1.mul hq2)).congr_deriv (by ring)

/-- At a crossing the new regular q derivative vanishes and its companion
    derivative is explicitly finite, for every E. -/
theorem allEnergy_crossing (a v C K lam E q r : ℝ) (ha : a = 0)
    (hC : C ≠ 0) (hF : v^2 = C-K*a^2-lam*a^4) :
    allEnergyF a v C K E*q+a^2*r = 0 ∧
    -allEnergyB a v C K lam E*q-allEnergyF a v C K E*r =
      -(2*lam+(E-K)^2/C)*q := by
  subst a
  have hv : v^2 = C := by simpa using hF
  unfold allEnergyF allEnergyB
  constructor
  · simp
  · rw [hv]
    field_simp [hC]
    ring

/-- The E=0 mode H=a'/a and its first two jets. -/
theorem scalar_zero_mode (a v : ℝ → ℝ) (C K lam t : ℝ)
    (ha0 : a t ≠ 0)
    (hF : (v t)^2 = C-K*(a t)^2-lam*(a t)^4)
    (ha : HasDerivAt a (v t) t)
    (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t) :
    HasDerivAt (fun x => v x/a x) (-C/(a t)^2-lam*(a t)^2) t ∧
    HasDerivAt (fun x => -C/(a x)^2-lam*(a x)^2)
      (scalarV C lam 0 (a t)*(v t/a t)) t := by
  constructor
  · apply (hv.div ha ha0).congr_deriv
    field_simp [ha0]
    rw [hF]
    ring
  · have h := ((hasDerivAt_const t (-C)).div (ha.pow 2) (pow_ne_zero 2 ha0)).sub
        ((ha.pow 2).const_mul lam)
    apply h.congr_deriv
    simp only [Pi.pow_apply]
    unfold scalarV
    field_simp [ha0]
    ring

/-- Frobenius indicial polynomial and its only two roots. -/
theorem frobenius_indicial (r : ℝ) : r*(r-1)=2 ↔ r = -1 ∨ r = 2 := by
  constructor
  · intro h
    have hh : (r+1)*(r-2)=0 := by nlinarith
    rcases mul_eq_zero.mp hh with hh | hh
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> norm_num

/-- Coefficients of the cubic numerator derived by differentiating q'=alpha*q+beta*p
    twice at a simple crossing, for a regular branch. This is a jet algebra theorem;
    the analytic existence of the third derivative is not implied by this theorem. -/
theorem frobenius_cubic_coefficient (C v p q q1 q2 q3 alpha alpha1 alpha2 beta beta1 beta2 p1 p2 : ℝ)
    (hC : C ≠ 0) (hv : v^2=C) (hq : q=0) (ha : alpha=0)
    (hb : beta=0) (hb1 : beta1=0) (hb2 : beta2=2*v^2/C)
    (h1 : q1=alpha*q+beta*p)
    (h2 : q2=alpha1*q+alpha*q1+beta1*p+beta*p1)
    (h3 : q3=alpha2*q+2*alpha1*q1+alpha*q2+beta2*p+2*beta1*p1+beta*p2) :
    q1=0 ∧ q2=0 ∧ q3/6=p/3 := by
  have hq1 : q1=0 := by rw [h1,hq,ha,hb]; ring
  have hq2 : q2=0 := by rw [h2,hq,ha,hq1,hb1,hb]; ring
  refine ⟨hq1,hq2,?_⟩
  rw [h3,hq,hq1,hq2,ha,hb2,hb1,hb,hv]
  field_simp [hC]
  ring

end LemScalar

#print axioms LemScalar.allEnergyF_deriv
#print axioms LemScalar.allEnergy_cancellation
#print axioms LemScalar.allEnergy_q_equation
#print axioms LemScalar.allEnergy_frame_inverse
#print axioms LemScalar.allEnergy_wronskian_deriv
#print axioms LemScalar.allEnergy_crossing
#print axioms LemScalar.scalar_zero_mode
#print axioms LemScalar.frobenius_indicial
#print axioms LemScalar.frobenius_cubic_coefficient

/-! ## G: tensor squared-amplitude invariant and constructive stable region.
The spectral variable T is the constant term of v_tensor''+(T+2 lam a^2)v_tensor=0.
For K=0 use T=k^2; for K=1 use T=n^2.
-/
namespace LemScalar

noncomputable def tensorD (a K lam T : ℝ) : ℝ := T-K-lam*a^2
noncomputable def tensorD1 (a v lam : ℝ) : ℝ := (-2*lam)*(a*v)
noncomputable def tensorD2 (a v K lam : ℝ) : ℝ := -2*lam*(v^2-K*a^2-2*lam*a^4)
noncomputable def tensorN (C K lam T : ℝ) : ℝ := (T-K)*(T^2-K*T-C*lam)
noncomputable def tensorV (a lam T : ℝ) : ℝ := -T-2*lam*a^2

/-- Constant spectral discriminant of the tensor squared amplitude. -/
theorem tensor_amplitude_identity (a v C K lam T : ℝ)
    (hF : v^2=C-K*a^2-lam*a^4) :
    2*tensorD a K lam T*tensorD2 a v K lam-(tensorD1 a v lam)^2
      -4*tensorV a lam T*(tensorD a K lam T)^2=4*tensorN C K lam T := by
  unfold tensorD tensorD1 tensorD2 tensorV tensorN
  have hC : C=v^2+K*a^2+lam*a^4 := by linarith
  rw [hC]
  ring

/-- Actual derivative of the tensor amplitude. -/
theorem tensorD_deriv (a v : ℝ → ℝ) (K lam T t : ℝ)
    (ha : HasDerivAt a (v t) t) :
    HasDerivAt (fun x => tensorD (a x) K lam T) (tensorD1 (a t) (v t) lam) t := by
  unfold tensorD tensorD1
  exact ((hasDerivAt_const t (T-K)).sub ((ha.pow 2).const_mul lam)).congr_deriv (by ring)

/-- Actual second derivative of the tensor amplitude. -/
theorem tensorD1_deriv (a v : ℝ → ℝ) (K lam t : ℝ)
    (ha : HasDerivAt a (v t) t)
    (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t) :
    HasDerivAt (fun x => tensorD1 (a x) (v x) lam) (tensorD2 (a t) (v t) K lam) t := by
  unfold tensorD1 tensorD2
  exact ((ha.mul hv).const_mul (-2*lam)).congr_deriv (by ring)

/-- Above the upper algebraic edge the tensor amplitude and discriminant are positive. -/
theorem tensor_upper_positive (a A C K lam T : ℝ) (hl : 0 < lam) (hA : 0 < A)
    (hbound : a^2 ≤ A^2) (hC : C=K*A^2+lam*A^4)
    (hK : 0 ≤ K) (hT : K+lam*A^2 < T) :
    0 < tensorD a K lam T ∧ 0 < tensorN C K lam T := by
  have hlA : 0 < lam*A^2 := mul_pos hl (sq_pos_of_ne_zero (ne_of_gt hA))
  have h1 : 0 < T-K-lam*A^2 := by linarith
  have h2 : 0 < T+lam*A^2 := by linarith
  have h3 : 0 < T-K := by linarith
  have hh : T^2-K*T-C*lam=(T-K-lam*A^2)*(T+lam*A^2) := by rw [hC]; ring
  constructor
  · unfold tensorD
    have := mul_le_mul_of_nonneg_left hbound hl.le
    linarith
  · unfold tensorN
    rw [hh]
    exact mul_pos h3 (mul_pos h1 h2)

/-- Sign of the tensor discriminant inside the candidate gap. This alone
    is not an instability theorem: a spectral/monodromy argument is required. -/
theorem tensor_gap_discriminant (A C K lam T : ℝ) (hl : 0 < lam) (hA : 0 < A)
    (hC : C=K*A^2+lam*A^4) (hK : 0 ≤ K) (hlo : K<T) (hhi : T<K+lam*A^2) :
    tensorN C K lam T < 0 := by
  have hlA : 0 < lam*A^2 := mul_pos hl (sq_pos_of_ne_zero (ne_of_gt hA))
  have hh : T^2-K*T-C*lam=(T-K-lam*A^2)*(T+lam*A^2) := by rw [hC]; ring
  unfold tensorN
  rw [hh]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr hlo)
    (mul_neg_of_neg_of_pos (by linarith) (by linarith))

/-- The actual tensor Cauchy flow transforms into the regular amplitude system
    of C/E with a=1. No Floquet assumption is used. -/
theorem tensor_to_regular (a v y w : ℝ → ℝ) (C K lam T t : ℝ)
    (hD : tensorD (a t) K lam T ≠ 0)
    (hF : (v t)^2=C-K*(a t)^2-lam*(a t)^4)
    (ha : HasDerivAt a (v t) t)
    (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t)
    (hy : HasDerivAt y (w t) t)
    (hw : HasDerivAt w (tensorV (a t) lam T*y t) t) :
    let D := fun x => tensorD (a x) K lam T
    let d := fun x => tensorD1 (a x) (v x) lam
    let p := fun x => D x*w x-d x*y x/2
    HasDerivAt y (d t/(2*D t)*y t+p t/D t) t ∧
    HasDerivAt p (d t/(2*D t)*p t-tensorN C K lam T/D t*y t) t := by
  dsimp only
  have hd := tensorD_deriv a v K lam T t ha
  have hdd := tensorD1_deriv a v K lam t ha hv
  constructor
  · apply hy.congr_deriv
    field_simp [hD]
    ring
  · apply ((hd.mul hw).sub ((hdd.mul hy).div_const 2)).congr_deriv
    have hi := tensor_amplitude_identity (a t) (v t) C K lam T hF
    have haux : tensorD (a t) K lam T*tensorV (a t) lam T - tensorD2 (a t) (v t) K lam/2 =
        -((tensorD1 (a t) (v t) lam)^2/4+tensorN C K lam T)/tensorD (a t) K lam T := by
      apply (eq_div_iff hD).2
      linear_combination (-1/4 : ℝ)*hi
    calc
      _ = tensorD1 (a t) (v t) lam/2*w t +
          (tensorD (a t) K lam T*tensorV (a t) lam T-tensorD2 (a t) (v t) K lam/2)*y t := by ring
      _ = _ := by rw [haux]; field_simp [hD]; ring

/-- A genuine uniform tensor bound from the conserved regular-system energy,
    valid everywhere on a globally defined bounded background above the upper edge. -/
theorem tensor_global_bound (a v y w : ℝ → ℝ) (C K lam T A s t : ℝ)
    (hl : 0 < lam) (hA : 0 < A) (hC : C=K*A^2+lam*A^4)
    (hK : 0 ≤ K) (hT : K+lam*A^2<T)
    (hbound : ∀ x, (a x)^2 ≤ A^2)
    (hF : ∀ x, (v x)^2=C-K*(a x)^2-lam*(a x)^4)
    (ha : ∀ x, HasDerivAt a (v x) x)
    (hv : ∀ x, HasDerivAt v (-K*a x-2*lam*(a x)^3) x)
    (hy : ∀ x, HasDerivAt y (w x) x)
    (hw : ∀ x, HasDerivAt w (tensorV (a x) lam T*y x) x) :
    let D := fun x => tensorD (a x) K lam T
    let d := fun x => tensorD1 (a x) (v x) lam
    let p := fun x => D x*w x-d x*y x/2
    let N := tensorN C K lam T
    (y t)^2 ≤ regularEnergy N (D s) (y s) (p s)*(T-K)/N := by
  dsimp only
  let D := fun x => tensorD (a x) K lam T
  let d := fun x => tensorD1 (a x) (v x) lam
  let p := fun x => D x*w x-d x*y x/2
  let N := tensorN C K lam T
  have hD (x : ℝ) : 0 < D x := (tensor_upper_positive (a x) A C K lam T hl hA (hbound x) hC hK hT).1
  have hN : 0 < N := (tensor_upper_positive (a s) A C K lam T hl hA (hbound s) hC hK hT).2
  have hd (x : ℝ) : HasDerivAt D (d x) x := tensorD_deriv a v K lam T x (ha x)
  have hq (x : ℝ) : HasDerivAt y (d x/(2*D x)*y x+(fun _ : ℝ => (1:ℝ)) x ^2/D x*p x) x := by
    have hh := (tensor_to_regular a v y w C K lam T x (ne_of_gt (hD x)) (hF x) (ha x) (hv x) (hy x) (hw x)).1
    simpa [D, d, p, div_eq_mul_inv, mul_comm] using hh
  have hp (x : ℝ) : HasDerivAt p (d x/(2*D x)*p x-N*(fun _ : ℝ => (1:ℝ)) x ^2/D x*y x) x := by
    have hh := (tensor_to_regular a v y w C K lam T x (ne_of_gt (hD x)) (hF x) (ha x) (hv x) (hy x) (hw x)).2
    simpa [D, d, p, N] using hh
  have hB : D t ≤ T-K := by
    change T-K-lam*(a t)^2 ≤ T-K
    nlinarith [mul_nonneg hl.le (sq_nonneg (a t))]
  have hJ := regularEnergy_constant D (fun _ => 1) y p d N hD hd hq hp t s
  exact (regularEnergy_uniform_bound N (D t) (y t) (p t) _ _ hN (hD t) hB hJ).1

/-- Exact closed-universe threshold arithmetic: existence of a physical integer
    label n>=3 in the open candidate gap iff lam*A^2>8. -/
theorem closed_tensor_gap_threshold (x : ℝ) :
    (∃ n : ℕ, 3 ≤ n ∧ (n : ℝ)^2 < 1+x) ↔ 8 < x := by
  constructor
  · rintro ⟨n,hn,h⟩
    have hn' : (3:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    have hsq : (3:ℝ)*3 ≤ (n:ℝ)*(n:ℝ) := mul_le_mul hn' hn' (by norm_num) (by linarith)
    nlinarith
  · intro h
    exact ⟨3,le_rfl,by norm_num; linarith⟩

/-- At the upper threshold the n=3 mode is exactly on the algebraic edge. -/
theorem closed_tensor_threshold_edge (x : ℝ) (hx : x=8) : (3:ℝ)^2=1+x := by
  rw [hx]
  norm_num

end LemScalar

#print axioms LemScalar.tensor_amplitude_identity
#print axioms LemScalar.tensorD_deriv
#print axioms LemScalar.tensorD1_deriv
#print axioms LemScalar.tensor_upper_positive
#print axioms LemScalar.tensor_gap_discriminant
#print axioms LemScalar.tensor_to_regular
#print axioms LemScalar.tensor_global_bound
#print axioms LemScalar.closed_tensor_gap_threshold
#print axioms LemScalar.closed_tensor_threshold_edge

namespace LemScalar

noncomputable def allEnergyR (a v f u w : ℝ) : ℝ := (a*w+(v-a*f)*u)/a^2
noncomputable def allEnergyW (a v f q r : ℝ) : ℝ := a*r+(a*f-v)*q/a^2

set_option maxHeartbeats 2000000 in
/-- Actual forward frame at all spectral parameters. -/
theorem allEnergy_scalar_to_regular (a v u w : ℝ → ℝ) (C K lam E t : ℝ)
    (hC : C ≠ 0) (ha0 : a t ≠ 0)
    (hF : (v t)^2=C-K*(a t)^2-lam*(a t)^4)
    (ha : HasDerivAt a (v t) t)
    (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t)
    (hu : HasDerivAt u (w t) t)
    (hw : HasDerivAt w (scalarV C lam E (a t)*u t) t) :
    let f := fun x => allEnergyF (a x) (v x) C K E
    let q := fun x => a x*u x
    let r := fun x => allEnergyR (a x) (v x) (f x) (u x) (w x)
    HasDerivAt q (f t*q t+(a t)^2*r t) t ∧
    HasDerivAt r (-allEnergyB (a t) (v t) C K lam E*q t-f t*r t) t := by
  dsimp only
  have hf := allEnergyF_deriv a v C K lam E t ha hv
  have hn := (ha.mul hw).add ((hv.sub (ha.mul hf)).mul hu)
  constructor
  · apply (ha.mul hu).congr_deriv
    unfold allEnergyR
    field_simp [ha0]
    ring
  · unfold allEnergyR
    apply (hn.div (ha.pow 2) (pow_ne_zero 2 ha0)).congr_deriv
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
    have hCeq : C=(v t)^2+K*(a t)^2+lam*(a t)^4 := by linarith
    unfold allEnergyF allEnergyFJet allEnergyB scalarV
    field_simp [ha0,hC]
    rw [hCeq]
    ring

set_option maxHeartbeats 2000000 in
/-- Actual inverse differential frame: the new regular system implies the
    original scalar second-order equation at every nonzero a, for any E. -/
theorem allEnergy_regular_to_scalar (a v q r : ℝ → ℝ) (C K lam E t : ℝ)
    (hC : C ≠ 0) (ha0 : a t ≠ 0)
    (hF : (v t)^2=C-K*(a t)^2-lam*(a t)^4)
    (ha : HasDerivAt a (v t) t)
    (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t)
    (hq : HasDerivAt q (allEnergyF (a t) (v t) C K E*q t+(a t)^2*r t) t)
    (hr : HasDerivAt r (-allEnergyB (a t) (v t) C K lam E*q t-
      allEnergyF (a t) (v t) C K E*r t) t) :
    HasDerivAt (fun x => q x/a x)
      (allEnergyW (a t) (v t) (allEnergyF (a t) (v t) C K E) (q t) (r t)) t ∧
    HasDerivAt (fun x => allEnergyW (a x) (v x) (allEnergyF (a x) (v x) C K E) (q x) (r x))
      (scalarV C lam E (a t)*(q t/a t)) t := by
  have hf := allEnergyF_deriv a v C K lam E t ha hv
  have hn := ((ha.mul hf).sub hv).mul hq
  constructor
  · apply (hq.div ha ha0).congr_deriv
    unfold allEnergyW
    field_simp [ha0]
    ring
  · unfold allEnergyW
    apply ((ha.mul hr).add (hn.div (ha.pow 2) (pow_ne_zero 2 ha0))).congr_deriv
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
    have hCeq : C=(v t)^2+K*(a t)^2+lam*(a t)^4 := by linarith
    unfold allEnergyF allEnergyFJet allEnergyB scalarV
    field_simp [ha0,hC]
    rw [hCeq]
    ring

/-- Global Wronskian conservation for every real spectral parameter. -/
theorem allEnergy_wronskian_constant (a f b q1 r1 q2 r2 : ℝ → ℝ) (s t : ℝ)
    (hq1 : ∀ x, HasDerivAt q1 (f x*q1 x+(a x)^2*r1 x) x)
    (hr1 : ∀ x, HasDerivAt r1 (-b x*q1 x-f x*r1 x) x)
    (hq2 : ∀ x, HasDerivAt q2 (f x*q2 x+(a x)^2*r2 x) x)
    (hr2 : ∀ x, HasDerivAt r2 (-b x*q2 x-f x*r2 x) x) :
    q1 s*r2 s-r1 s*q2 s=q1 t*r2 t-r1 t*q2 t := by
  have h (x : ℝ) := allEnergy_wronskian_deriv a f b q1 r1 q2 r2 x (hq1 x) (hr1 x) (hq2 x) (hr2 x)
  exact is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt) (fun x => (h x).deriv) s t

end LemScalar

#print axioms LemScalar.allEnergy_scalar_to_regular
#print axioms LemScalar.allEnergy_regular_to_scalar
#print axioms LemScalar.allEnergy_wronskian_constant
namespace LemScalar
open Filter Topology

/-- Derivative at a simple zero in the exact quotient form used below. -/
theorem crossing_slope_limit (a : ℝ → ℝ) (t v : ℝ)
    (ha : HasDerivAt a v t) (ha0 : a t=0) :
    Tendsto (fun x => a x/(x-t)) (𝓝[≠] t) (𝓝 v) := by
  simpa only [slope_fun_def_field, ha0, sub_zero] using ha.tendsto_slope

/-- The pole branch: a genuine punctured-neighbourhood limit, not a jet assumption. -/
theorem frobenius_residue_limit (a q : ℝ → ℝ) (t v : ℝ)
    (ha : HasDerivAt a v t) (ha0 : a t=0) (hv : v ≠ 0)
    (hq : ContinuousAt q t) :
    Tendsto (fun x => (x-t)*(q x/a x)) (𝓝[≠] t) (𝓝 (q t/v)) := by
  have hs := crossing_slope_limit a t v ha ha0
  have hq' : Tendsto q (𝓝[≠] t) (𝓝 (q t)) := hq.mono_left nhdsWithin_le_nhds
  have h := hq'.div hs hv
  apply h.congr'
  filter_upwards with x
  change q x / (a x / (x-t)) = (x-t)*(q x/a x)
  rw [div_div_eq_mul_div, ← mul_div_assoc, mul_comm (q x) (x-t)]

/-- A primitive of a²g at a simple zero has the exact cubic coefficient.
    This uses L'Hopital on the punctured real neighbourhood. -/
theorem crossing_cubic_primitive_limit (a g X : ℝ → ℝ) (t v : ℝ)
    (ha : HasDerivAt a v t) (ha0 : a t=0) (hg : ContinuousAt g t)
    (hX : ∀ x, HasDerivAt X ((a x)^2*g x) x) (hX0 : X t=0) :
    Tendsto (fun x => X x/(x-t)^3) (𝓝[≠] t) (𝓝 (v^2*g t/3)) := by
  have hs := crossing_slope_limit a t v ha ha0
  have hg' : Tendsto g (𝓝[≠] t) (𝓝 (g t)) := hg.mono_left nhdsWithin_le_nhds
  have hratio : Tendsto (fun x => (a x)^2*g x/(3*(x-t)^2))
      (𝓝[≠] t) (𝓝 (v^2*g t/3)) := by
    have hh := ((hs.pow 2).mul hg').div tendsto_const_nhds (by norm_num : (3:ℝ) ≠ 0)
    apply hh.congr'
    filter_upwards with x
    change ((a x/(x-t))^2*g x)/3 = (a x)^2*g x/(3*(x-t)^2)
    rw [div_pow, div_mul_eq_mul_div, div_div, mul_comm ((x-t)^2) 3]
  have hf : ∀ᶠ x in 𝓝[≠] t, HasDerivAt X ((a x)^2*g x) x := Eventually.of_forall hX
  have hd (x : ℝ) : HasDerivAt (fun z : ℝ => (z-t)^3) (3*(x-t)^2) x := by
    have hbase : HasDerivAt (fun z : ℝ => z-t) 1 x := by
      exact (hasDerivAt_id x).sub_const t
    have hh := hbase.pow 3
    change HasDerivAt (fun z : ℝ => (z-t)^3) _ x at hh
    simpa only [Nat.cast_ofNat, Nat.reduceSub, mul_one] using hh
  have hd' : ∀ᶠ x in 𝓝[≠] t, HasDerivAt (fun z : ℝ => (z-t)^3) (3*(x-t)^2) x :=
    Eventually.of_forall hd
  have hne : ∀ᶠ x in 𝓝[≠] t, 3*(x-t)^2 ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x ≠ t := by simpa using hx
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (sub_ne_zero.mpr hx'))
  have hx : Tendsto X (𝓝[≠] t) (𝓝 0) := by
    rw [← hX0]
    exact (hX t).continuousAt.mono_left nhdsWithin_le_nhds
  have hz : Tendsto (fun z : ℝ => (z-t)^3) (𝓝[≠] t) (𝓝 0) := by
    have hh : ContinuousAt (fun z : ℝ => (z-t)^3) t := ((continuous_id.sub continuous_const).pow 3).continuousAt
    simpa using hh.mono_left (show 𝓝[≠] t ≤ 𝓝 t from nhdsWithin_le_nhds)
  exact HasDerivAt.lhopital_zero_nhdsNE hf hd' hne hx hz hratio

/-- Normalized regular state: derivative of q/sqrt D loses the amplitude jet. -/
theorem regular_normalized_q_deriv (D a d q p : ℝ → ℝ) (t : ℝ)
    (hD : 0 < D t) (hd : HasDerivAt D (d t) t)
    (hq : HasDerivAt q (d t/(2*D t)*q t+(a t)^2/D t*p t) t) :
    HasDerivAt (fun x => q x/Real.sqrt (D x))
      ((a t)^2*(p t/(D t*Real.sqrt (D t)))) t := by
  have hr := hd.sqrt (ne_of_gt hD)
  have hR2 : (Real.sqrt (D t))^2=D t := Real.sq_sqrt hD.le
  have hR0 : Real.sqrt (D t) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hD)
  apply (hq.div hr hR0).congr_deriv
  generalize hR : Real.sqrt (D t)=R at hR2 hR0 ⊢
  rw [← hR2]
  field_simp [hR0]
  ring

/-- Exact real Frobenius regular-branch coefficient, with no assumed Taylor jet.
    The limit is two-sided on the punctured real line. -/
theorem frobenius_regular_limit (a D d q p : ℝ → ℝ) (t v C : ℝ)
    (ha : HasDerivAt a v t) (ha0 : a t=0) (hC : 0<C) (hv : v^2=C)
    (hD0 : D t=C) (hD : ∀ x, 0<D x) (hd : ∀ x, HasDerivAt D (d x) x)
    (hq : ∀ x, HasDerivAt q (d x/(2*D x)*q x+(a x)^2/D x*p x) x)
    (hp : ContinuousAt p t) (hq0 : q t=0) :
    Tendsto (fun x => (q x/a x)/(x-t)^2) (𝓝[≠] t) (𝓝 (p t/(3*v))) := by
  let R := fun x => Real.sqrt (D x)
  let X := fun x => q x/R x
  let g := fun x => p x/(D x*R x)
  have hv0 : v ≠ 0 := by
    intro hh
    rw [hh] at hv
    norm_num at hv
    linarith
  have hR (x : ℝ) : R x ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (hD x))
  have hcr : ContinuousAt R t := Real.continuous_sqrt.continuousAt.comp (hd t).continuousAt
  have hcg : ContinuousAt g t := hp.div ((hd t).continuousAt.mul hcr)
    (mul_ne_zero (ne_of_gt (hD t)) (hR t))
  have hX (x : ℝ) : HasDerivAt X ((a x)^2*g x) x :=
    regular_normalized_q_deriv D a d q p x (hD x) (hd x) (hq x)
  have hX0 : X t=0 := by simp [X,hq0]
  have hlim := crossing_cubic_primitive_limit a g X t v ha ha0 hcg hX hX0
  have hr' : Tendsto R (𝓝[≠] t) (𝓝 (R t)) := hcr.mono_left nhdsWithin_le_nhds
  have hs := crossing_slope_limit a t v ha ha0
  have hh := (hlim.mul hr').div hs hv0
  have hvalue : (v^2*g t/3)*R t/v=p t/(3*v) := by
    dsimp [g]
    rw [hv,← hD0]
    field_simp [ne_of_gt (hD t),hR t,hv0]
  rw [hvalue] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : x ≠ t := by simpa using hx
  dsimp [X]
  by_cases hax : a x=0
  · simp [hax]
  · field_simp [hax,hR x,sub_ne_zero.mpr hx']

end LemScalar

#print axioms LemScalar.crossing_slope_limit
#print axioms LemScalar.frobenius_residue_limit
#print axioms LemScalar.crossing_cubic_primitive_limit
#print axioms LemScalar.regular_normalized_q_deriv
#print axioms LemScalar.frobenius_regular_limit
namespace LemScalar
open scoped Matrix

/-! The homogeneous scalar mode has a regular second solution even at a turning
point. M is the squared maximal scale factor, not the monodromy matrix. -/
noncomputable def zeroScalarG (a K lam M : ℝ) : ℝ :=
  -(K+lam*(M-a^2))/((K+2*lam*M)*(K+lam*(M+a^2)))
noncomputable def zeroScalarGJet (a v K lam M : ℝ) : ℝ :=
  4*lam*a*v*(K+lam*M)/((K+2*lam*M)*(K+lam*(M+a^2))^2)

/-- Both denominators of the zero-mode primitive are strictly positive. -/
theorem zeroScalar_denominators (a C K lam M : ℝ) (hC : 0<C) (hl : 0<lam)
    (hM : 0<M) (hF : C=M*(K+lam*M)) :
    0<K+2*lam*M ∧ 0<K+lam*(M+a^2) := by
  have h : 0<K+lam*M := by
    by_contra! hn
    have hh := mul_nonpos_of_nonneg_of_nonpos hM.le hn
    linarith
  constructor
  · linarith [mul_pos hl hM]
  · nlinarith [mul_nonneg hl.le (sq_nonneg a)]

/-- Differentiation of the zero-mode primitive integrand. -/
theorem zeroScalarG_deriv (a v : ℝ → ℝ) (K lam M t : ℝ)
    (hS : K+2*lam*M ≠ 0) (hB : K+lam*(M+(a t)^2) ≠ 0)
    (ha : HasDerivAt a (v t) t) :
    HasDerivAt (fun x => zeroScalarG (a x) K lam M)
      (zeroScalarGJet (a t) (v t) K lam M) t := by
  unfold zeroScalarG zeroScalarGJet
  have hn := ((hasDerivAt_const t K).add (((hasDerivAt_const t M).sub (ha.pow 2)).const_mul lam)).neg
  have hd := ((hasDerivAt_const t K).add (((ha.pow 2).const_add M).const_mul lam)).const_mul (K+2*lam*M)
  apply (hn.div hd (mul_ne_zero hS hB)).congr_deriv
  simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.neg_apply]
  field_simp [hS,hB]
  ring

/-- The exact Wronskian of H and c+H times the new primitive is one. -/
theorem zeroScalar_wronskian (a v C K lam M : ℝ) (ha : a≠0)
    (hS : K+2*lam*M≠0) (hB : K+lam*(M+a^2)≠0)
    (hC : C=M*(K+lam*M)) (hF : v^2=C-K*a^2-lam*a^4) :
    (v/a)^2*zeroScalarG a K lam M-(1/(K+2*lam*M))*(-C/a^2-lam*a^2)=1 := by
  have hv : v^2 = (M-a^2)*(K+lam*(M+a^2)) := by rw [hF,hC]; ring
  unfold zeroScalarG
  rw [div_pow, hv, hC]
  have hS' : M * lam * 2 + K ≠ 0 := by
    rw [show M * lam * 2 + K = K + 2 * lam * M by ring]
    exact hS
  field_simp [ha,hS,hB,hS']
  ring_nf
  linear_combination a^2 * (mul_inv_cancel₀ hS')

/-- The second derivative identity is valid even at v=0 (a!=0). -/
theorem zeroScalar_second_identity (a v C K lam M : ℝ) (ha : a≠0)
    (hS : K+2*lam*M≠0) (hB : K+lam*(M+a^2)≠0)
    (hC : C=M*(K+lam*M)) (hF : v^2=C-K*a^2-lam*a^4) :
    2*(-C/a^2-lam*a^2)*zeroScalarG a K lam M+(v/a)*zeroScalarGJet a v K lam M =
      scalarV C lam 0 a/(K+2*lam*M) := by
  unfold zeroScalarG zeroScalarGJet scalarV
  field_simp [ha,hS,hB]
  ring_nf
  rw [hF,hC]
  ring

/-- The second zero-energy solution, for any primitive of the regular integrand. -/
theorem zeroScalar_second_solution (a v I : ℝ → ℝ) (C K lam M t : ℝ)
    (ha0 : a t≠0) (hS : K+2*lam*M≠0) (hB : K+lam*(M+(a t)^2)≠0)
    (hC : C=M*(K+lam*M)) (hF : (v t)^2=C-K*(a t)^2-lam*(a t)^4)
    (ha : HasDerivAt a (v t) t) (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t)
    (hI : HasDerivAt I (zeroScalarG (a t) K lam M) t) :
    let H := fun x => v x/a x
    let J := fun x => -C/(a x)^2-lam*(a x)^2
    let G := fun x => zeroScalarG (a x) K lam M
    let u := fun x => 1/(K+2*lam*M)+H x*I x
    let w := fun x => J x*I x+H x*G x
    HasDerivAt u (w t) t ∧ HasDerivAt w (scalarV C lam 0 (a t)*u t) t := by
  dsimp only
  have h := scalar_zero_mode a v C K lam t ha0 hF ha hv
  have hg := zeroScalarG_deriv a v K lam M t hS hB ha
  constructor
  · exact ((h.1.mul hI).const_add (1/(K+2*lam*M)))
  · apply ((h.2.mul hI).add (h.1.mul hg)).congr_deriv
    have hh := zeroScalar_second_identity (a t) (v t) C K lam M ha0 hS hB hC hF
    calc
      _ = scalarV C lam 0 (a t)*(v t/a t)*I t +
        (2*(-C/(a t)^2-lam*(a t)^2)*zeroScalarG (a t) K lam M+
        (v t/a t)*zeroScalarGJet (a t) (v t) K lam M) := by ring
      _ = _ := by rw [hh]; ring

/-- The primitive's derivative is strictly negative for K>=0 and a²<M. -/
theorem zeroScalarG_negative (a K lam M : ℝ) (hK : 0≤K) (hl : 0<lam)
    (hM : 0<M) (ha : a^2<M) : zeroScalarG a K lam M<0 := by
  unfold zeroScalarG
  have hn : 0<K+lam*(M-a^2) := by nlinarith [mul_pos hl (sub_pos.mpr ha)]
  have hS : 0<K+2*lam*M := by nlinarith [mul_pos hl hM]
  have hB : 0<K+lam*(M+a^2) := by nlinarith [mul_pos hl (by linarith [sq_nonneg a] : 0<M+a^2)]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hn) (mul_pos hS hB)

/-! Tensor gap: a direct Wronskian comparison avoids complex elliptic functions.
The following formal results cover the differential identity and the transfer
matrix sign implication. The interval comparison and reflection-to-flow proof
are in the analytic notes and are not implied by these separate lemmas. -/

/-- Actual comparison identity for two tensor solutions at spectral values T,U. -/
theorem tensor_comparison_wronskian (a y w z r : ℝ → ℝ) (lam T U t : ℝ)
    (hy : HasDerivAt y (w t) t) (hw : HasDerivAt w (tensorV (a t) lam T*y t) t)
    (hz : HasDerivAt z (r t) t) (hr : HasDerivAt r (tensorV (a t) lam U*z t) t) :
    HasDerivAt (fun x => w x*z x-y x*r x) ((U-T)*y t*z t) t := by
  apply ((hw.mul hz).sub (hy.mul hr)).congr_deriv
  unfold tensorV
  ring

/-- The lower tensor band-edge solution is a itself. -/
theorem tensor_lower_edge_solution (a v : ℝ → ℝ) (K lam t : ℝ)
    (ha : HasDerivAt a (v t) t)
    (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t) :
    HasDerivAt a (v t) t ∧ HasDerivAt v (tensorV (a t) lam K*a t) t := by
  exact ⟨ha,hv.congr_deriv (by unfold tensorV; ring)⟩

/-- Factorisation used to construct the upper-edge solution. -/
theorem tensor_turning_factor (a v C K lam M : ℝ)
    (hC : C=M*(K+lam*M)) (hF : v^2=C-K*a^2-lam*a^4) :
    v^2=(M-a^2)*(K+lam*(M+a^2)) := by rw [hF,hC]; ring

/-- Upper-edge solution on the open quarter-cycle, where the square root
    is nonzero. Its endpoint derivative is obtained separately by extension. -/
theorem tensor_upper_edge_jet (a v : ℝ → ℝ) (C K lam M t : ℝ)
    (hM : 0<M-(a t)^2) (hC : C=M*(K+lam*M))
    (hF : (v t)^2=C-K*(a t)^2-lam*(a t)^4)
    (ha : HasDerivAt a (v t) t) (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t) :
    let z := fun x => Real.sqrt (M-(a x)^2)
    let r := fun x => -(a x*v x)/z x
    HasDerivAt z (r t) t ∧ HasDerivAt r (tensorV (a t) lam (K+lam*M)*z t) t := by
  dsimp only
  have hz0 : Real.sqrt (M-(a t)^2)≠0 := ne_of_gt (Real.sqrt_pos.2 hM)
  have hzs : (Real.sqrt (M-(a t)^2))^2=M-(a t)^2 := Real.sq_sqrt hM.le
  have hd := (hasDerivAt_const t M).sub (ha.pow 2)
  have hz : HasDerivAt (fun x => Real.sqrt (M-(a x)^2)) (-(a t*v t)/Real.sqrt (M-(a t)^2)) t := by
    apply (hd.sqrt (ne_of_gt hM)).congr_deriv
    simp only [Pi.sub_apply, Pi.pow_apply]
    field_simp [hz0]
    ring
  constructor
  · exact hz
  · apply (((ha.mul hv).neg).div hz hz0).congr_deriv
    simp only [Pi.neg_apply, Pi.mul_apply]
    have hfac := tensor_turning_factor (a t) (v t) C K lam M hC hF
    generalize hR : Real.sqrt (M-(a t)^2)=R at hzs hz0 ⊢
    have hM' : M=R^2+(a t)^2 := by linarith
    rw [hM'] at hfac ⊢
    unfold tensorV
    field_simp [hz0]
    ring_nf
    rw [hfac]
    ring

/-- Reflection through a turning point gives this full-period transfer
    matrix when the quarter-cycle transfer has determinant one. -/
noncomputable def tensorReflectedTransfer (c s cp sp : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![c*sp+s*cp,2*s*sp;2*c*cp,c*sp+s*cp]

/-- The sign of the two comparison data implies a strictly hyperbolic trace. -/
theorem tensor_reflected_trace_gap (c s cp sp : ℝ) (hdet : c*sp-s*cp=1)
    (hc : 0<c) (hsp : sp<0) :
    Matrix.trace (tensorReflectedTransfer c s cp sp)< -2 := by
  have hp : c*sp<0 := mul_neg_of_pos_of_neg hc hsp
  simp [tensorReflectedTransfer,Matrix.trace,Fin.sum_univ_two]
  linarith

/-- At the upper edge the reflected transfer has trace -2 and a nonzero
    off-diagonal term if the comparison derivative does not vanish. -/
theorem tensor_upper_edge_jordan (c s cp sp : ℝ) (hdet : c*sp-s*cp=1)
    (hc : c=0) (hs : s≠0) (hsp : sp≠0) :
    Matrix.trace (tensorReflectedTransfer c s cp sp) = -2 ∧
    tensorReflectedTransfer c s cp sp 0 1 ≠ 0 := by
  constructor
  · simp [tensorReflectedTransfer,Matrix.trace,Fin.sum_univ_two,hc] at *
    linarith
  · simpa [tensorReflectedTransfer] using mul_ne_zero (mul_ne_zero (by norm_num : (2:ℝ)≠0) hs) hsp

end LemScalar

#print axioms LemScalar.zeroScalar_denominators
#print axioms LemScalar.zeroScalarG_deriv
#print axioms LemScalar.zeroScalar_wronskian
#print axioms LemScalar.zeroScalar_second_identity
#print axioms LemScalar.zeroScalar_second_solution
#print axioms LemScalar.zeroScalarG_negative
#print axioms LemScalar.tensor_comparison_wronskian
#print axioms LemScalar.tensor_lower_edge_solution
#print axioms LemScalar.tensor_turning_factor
#print axioms LemScalar.tensor_upper_edge_jet
#print axioms LemScalar.tensor_reflected_trace_gap
#print axioms LemScalar.tensor_upper_edge_jordan
namespace LemScalar

/-! A conserved quadratic form without division by D, valid at all energies.
Its determinant is the scalar spectral polynomial N. -/
noncomputable def allEnergyL (a v C K lam E : ℝ) : ℝ :=
  a*v*((E-K)*(E-K-lam*a^2)/C+2*lam)
noncomputable def allEnergyLJet (a v C K lam E : ℝ) : ℝ :=
  (v^2+a*(-K*a-2*lam*a^3))*((E-K)*(E-K-lam*a^2)/C+2*lam)
    +a*v*(-2*(E-K)*lam*a*v/C)
noncomputable def allEnergyQ0 (C K lam E : ℝ) : ℝ := E*(4*lam+(E-K)^2/C)
noncomputable def allEnergyQ1 (C K lam E : ℝ) : ℝ :=
  4*lam^2-4*K*(E-K)*lam/C-K*(E-K)^3/C^2
noncomputable def allEnergyQ2 (C K lam E : ℝ) : ℝ :=
  -4*(E-K)*lam^2/C+lam*(E-K)^2*(K-(E-K))/C^2
noncomputable def allEnergyQ3 (C K lam E : ℝ) : ℝ := (E-K)^2*lam^2/C^2
noncomputable def allEnergyQ (a C K lam E : ℝ) : ℝ :=
  allEnergyQ0 C K lam E + a^2*allEnergyQ1 C K lam E +
    a^4*allEnergyQ2 C K lam E + a^6*allEnergyQ3 C K lam E
noncomputable def allEnergyQJet (a v C K lam E : ℝ) : ℝ :=
  2*a*v*allEnergyQ1 C K lam E + 4*a^3*v*allEnergyQ2 C K lam E +
    6*a^5*v*allEnergyQ3 C K lam E

set_option maxHeartbeats 4000000 in
/-- The determinant is exactly N, with no restriction on the sign of D or E. -/
theorem allEnergy_form_det (a v C K lam E : ℝ) (hC : C≠0)
    (hF : v^2=C-K*a^2-lam*a^4) :
    ampSq a v E*allEnergyQ a C K lam E-(allEnergyL a v C K lam E)^2=phaseSq C K lam E := by
  have hc : C=v^2+K*a^2+lam*a^4 := by linarith
  unfold ampSq allEnergyQ allEnergyQ0 allEnergyQ1 allEnergyQ2 allEnergyQ3 allEnergyL phaseSq
  field_simp [hC]
  rw [hc]
  ring

set_option maxHeartbeats 4000000 in
/-- All coefficient equations for conservation of the nonsingular quadratic form. -/
theorem allEnergy_form_identities (a v C K lam E : ℝ) (hC : C≠0)
    (hF : v^2=C-K*a^2-lam*a^4) :
    let D := ampSq a v E
    let d := ampJet a v E K lam
    let f := allEnergyF a v C K E
    let B := allEnergyB a v C K lam E
    let L := allEnergyL a v C K lam E
    let Q := allEnergyQ a C K lam E
    d-2*f*D+2*a^2*L=0 ∧
    allEnergyLJet a v C K lam E+a^2*Q-B*D=0 ∧
    allEnergyQJet a v C K lam E+2*f*Q-2*B*L=0 := by
  dsimp only
  have hc : C=v^2+K*a^2+lam*a^4 := by linarith
  constructor
  · unfold ampSq ampJet allEnergyF allEnergyL
    field_simp [hC]
    rw [hc]
    ring
  constructor
  · unfold allEnergyLJet allEnergyQ allEnergyQ0 allEnergyQ1 allEnergyQ2 allEnergyQ3 allEnergyB ampSq
    field_simp [hC]
    rw [hc]
    ring
  · unfold allEnergyQJet allEnergyQ allEnergyQ0 allEnergyQ1 allEnergyQ2 allEnergyQ3 allEnergyF allEnergyB allEnergyL
    field_simp [hC]
    rw [hc]
    ring

/-- Actual derivative of the off-diagonal coefficient. -/
theorem allEnergyL_deriv (a v : ℝ → ℝ) (C K lam E t : ℝ)
    (ha : HasDerivAt a (v t) t) (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t) :
    HasDerivAt (fun x => allEnergyL (a x) (v x) C K lam E)
      (allEnergyLJet (a t) (v t) C K lam E) t := by
  unfold allEnergyL allEnergyLJet
  have h := (((hasDerivAt_const t (E-K)).sub ((ha.pow 2).const_mul lam)).const_mul (E-K)).div_const C
  apply ((ha.mul hv).mul (h.add_const (2*lam))).congr_deriv
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
  ring

/-- Actual derivative of the diagonal coefficient. -/
theorem allEnergyQ_deriv (a v : ℝ → ℝ) (C K lam E t : ℝ)
    (ha : HasDerivAt a (v t) t) :
    HasDerivAt (fun x => allEnergyQ (a x) C K lam E)
      (allEnergyQJet (a t) (v t) C K lam E) t := by
  unfold allEnergyQ allEnergyQJet
  have hh := ((((ha.pow 2).mul_const (allEnergyQ1 C K lam E)).const_add (allEnergyQ0 C K lam E)).add
    ((ha.pow 4).mul_const (allEnergyQ2 C K lam E))).add
      ((ha.pow 6).mul_const (allEnergyQ3 C K lam E))
  exact hh.congr_deriv (by ring)

noncomputable def allEnergyInvariant (a v C K lam E q r : ℝ) : ℝ :=
  ampSq a v E*r^2+2*allEnergyL a v C K lam E*q*r+allEnergyQ a C K lam E*q^2

/-- Actual derivative of the global quadratic form; no division by D. -/
theorem allEnergyInvariant_deriv (a v q r : ℝ → ℝ) (C K lam E t : ℝ)
    (hC : C≠0) (hF : (v t)^2=C-K*(a t)^2-lam*(a t)^4)
    (ha : HasDerivAt a (v t) t) (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t)
    (hq : HasDerivAt q (allEnergyF (a t) (v t) C K E*q t+(a t)^2*r t) t)
    (hr : HasDerivAt r (-allEnergyB (a t) (v t) C K lam E*q t-allEnergyF (a t) (v t) C K E*r t) t) :
    HasDerivAt (fun x => allEnergyInvariant (a x) (v x) C K lam E (q x) (r x)) 0 t := by
  unfold allEnergyInvariant
  have hd := ampSq_deriv a v E K lam t ha hv
  have hL := allEnergyL_deriv a v C K lam E t ha hv
  have hQ := allEnergyQ_deriv a v C K lam E t ha
  apply (((hd.mul (hr.pow 2)).add (((hL.const_mul 2).mul hq).mul hr)).add (hQ.mul (hq.pow 2))).congr_deriv
  simp only [Pi.pow_apply, Pi.mul_apply]
  have h := allEnergy_form_identities (a t) (v t) C K lam E hC hF
  dsimp only at h
  linear_combination (r t)^2*h.1+2*q t*r t*h.2.1+(q t)^2*h.2.2

/-- Global conservation, including turning points and zeros of the scale factor. -/
theorem allEnergyInvariant_constant (a v q r : ℝ → ℝ) (C K lam E s t : ℝ)
    (hC : C≠0) (hF : ∀ x, (v x)^2=C-K*(a x)^2-lam*(a x)^4)
    (ha : ∀ x, HasDerivAt a (v x) x) (hv : ∀ x, HasDerivAt v (-K*a x-2*lam*(a x)^3) x)
    (hq : ∀ x, HasDerivAt q (allEnergyF (a x) (v x) C K E*q x+(a x)^2*r x) x)
    (hr : ∀ x, HasDerivAt r (-allEnergyB (a x) (v x) C K lam E*q x-allEnergyF (a x) (v x) C K E*r x) x) :
    allEnergyInvariant (a s) (v s) C K lam E (q s) (r s)=
    allEnergyInvariant (a t) (v t) C K lam E (q t) (r t) := by
  have h (x : ℝ) := allEnergyInvariant_deriv a v q r C K lam E x hC (hF x) (ha x) (hv x) (hq x) (hr x)
  exact is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt) (fun x => (h x).deriv) s t

/-- At a zero the form is diagonal with entries N/C and C. -/
theorem allEnergyInvariant_at_zero (v C K lam E q r : ℝ) (hC : C≠0) (hv : v^2=C) :
    allEnergyInvariant 0 v C K lam E q r=C*r^2+phaseSq C K lam E/C*q^2 := by
  unfold allEnergyInvariant ampSq allEnergyL allEnergyQ allEnergyQ0 phaseSq
  rw [hv]
  simp
  field_simp [hC]
  exact Or.inl (by ring)

/-- Negative E has a strictly negative scalar spectral determinant. -/
theorem scalar_negative_discriminant (C K lam E : ℝ) (hC : 0<C) (hl : 0<lam) (hE : E<0) :
    phaseSq C K lam E<0 := by
  unfold phaseSq
  exact mul_neg_of_neg_of_pos hE (by nlinarith [sq_nonneg (E-K),mul_pos hC hl])

/-- Algebra of an orientation-preserving Lorentz matrix. Trace magnitude
    cannot be below two, and a repeated eigenvalue gives a scalar matrix. -/
theorem negative_minkowski_trace (a b c d : ℝ) (h1 : a^2-c^2=1)
    (h2 : d^2-b^2=1) (hdet : a*d-b*c=1) :
    a=d ∧ b=c ∧ 4≤(a+d)^2 ∧ ((a+d)^2=4 → b=0 ∧ c=0) := by
  have hcross2 : (a*b-c*d)^2=0 := by
    calc
      (a*b-c*d)^2=(a*d-b*c)^2-(a^2-c^2)*(d^2-b^2) := by ring
      _=0 := by rw [hdet,h1,h2]; norm_num
  have hcross : a*b-c*d=0 := sq_eq_zero_iff.mp hcross2
  have had : a=d := by linear_combination d*h1-c*hcross-a*hdet
  have hbc : b=c := by linear_combination -b*h1+a*hcross+c*hdet
  have ht : 4≤(a+d)^2 := by rw [← had]; nlinarith [sq_nonneg c]
  refine ⟨had,hbc,ht,?_⟩
  intro hh
  rw [← had] at hh
  have hc2 : c^2=0 := by nlinarith
  have hc := sq_eq_zero_iff.mp hc2
  exact ⟨hbc.trans hc,hc⟩

end LemScalar

#print axioms LemScalar.allEnergy_form_det
#print axioms LemScalar.allEnergy_form_identities
#print axioms LemScalar.allEnergyL_deriv
#print axioms LemScalar.allEnergyQ_deriv
#print axioms LemScalar.allEnergyInvariant_deriv
#print axioms LemScalar.allEnergyInvariant_constant
#print axioms LemScalar.allEnergyInvariant_at_zero
#print axioms LemScalar.scalar_negative_discriminant
#print axioms LemScalar.negative_minkowski_trace
namespace LemScalar
open MeasureTheory

noncomputable def zeroScalarPrimitive (a : ℝ → ℝ) (K lam M t : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..t, zeroScalarG (a x) K lam M

/-- Construction of the primitive required by the homogeneous-mode solution. -/
theorem zeroScalarPrimitive_deriv (a v : ℝ → ℝ) (C K lam M t : ℝ)
    (hC : 0<C) (hl : 0<lam) (hM : 0<M) (hF : C=M*(K+lam*M))
    (ha : ∀ x, HasDerivAt a (v x) x) :
    HasDerivAt (zeroScalarPrimitive a K lam M) (zeroScalarG (a t) K lam M) t := by
  have hc : Continuous (fun x => zeroScalarG (a x) K lam M) :=
    continuous_iff_continuousAt.2 (fun x =>
      let h := zeroScalar_denominators (a x) C K lam M hC hl hM hF
      (zeroScalarG_deriv a v K lam M x (ne_of_gt h.1) (ne_of_gt h.2) (ha x)).continuousAt)
  exact (intervalIntegral.integral_hasStrictDerivAt_right
    (hc.intervalIntegrable (μ := volume) 0 t) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).hasDerivAt

/-- The homogeneous-mode primitive acquires an exact additive period. -/
theorem zeroScalarPrimitive_period (a v : ℝ → ℝ) (C K lam M L t : ℝ)
    (hC : 0<C) (hl : 0<lam) (hM : 0<M) (hF : C=M*(K+lam*M))
    (ha : ∀ x, HasDerivAt a (v x) x) (hap : ∀ x, a (x+L) = -a x) :
    zeroScalarPrimitive a K lam M (t+L)=zeroScalarPrimitive a K lam M t+zeroScalarPrimitive a K lam M L := by
  let I := zeroScalarPrimitive a K lam M
  have hi (x : ℝ) := zeroScalarPrimitive_deriv a v C K lam M x hC hl hM hF ha
  have hd (x : ℝ) : HasDerivAt (fun y => I (y+L)-I y) 0 x := by
    have hh := ((hi (x+L)).comp x ((hasDerivAt_id x).add_const L)).sub (hi x)
    apply hh.congr_deriv
    simp [zeroScalarG,hap x]
  have hc := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) t 0
  have h0 : I 0=0 := by simp [I,zeroScalarPrimitive]
  change I (t+L)=I t+I L
  change I (t+L)-I t=I (0+L)-I 0 at hc
  rw [zero_add,h0,sub_zero] at hc
  linarith

/-- The two homogeneous scalar solutions have a triangular period update.
    The secular coefficient is the actual integral, not a stipulated multiplier. -/
theorem zeroScalar_basis_period (a v : ℝ → ℝ) (C K lam M L t : ℝ)
    (hC : 0<C) (hl : 0<lam) (hM : 0<M) (hF : C=M*(K+lam*M))
    (ha : ∀ x, HasDerivAt a (v x) x) (hap : ∀ x, a (x+L) = -a x) :
    let I := zeroScalarPrimitive a K lam M
    let u1 := fun x => v x/a x
    let u2 := fun x => 1/(K+2*lam*M)+u1 x*I x
    u1 (t+L)=u1 t ∧ u2 (t+L)=u2 t+I L*u1 t := by
  dsimp only
  have hvp := background_velocity_flip a v L t ha hap
  rw [hvp,hap t,zeroScalarPrimitive_period a v C K lam M L t hC hl hM hF ha hap]
  simp only [neg_div_neg_eq]
  constructor
  · trivial
  · ring

end LemScalar

#print axioms LemScalar.zeroScalarPrimitive_deriv
#print axioms LemScalar.zeroScalarPrimitive_period
#print axioms LemScalar.zeroScalar_basis_period


/-! ## F/G1: explicit nonsingular real Bloch bases.
The following construction is independent of the Hermite and interval-comparison
approaches. S>0 and C=S*(lam*S-K-h²) parametrize the negative scalar spectral
parameter -h² and the tensor spectral parameter K+C/S. The same real primitive
appears in both sectors. No division by the vanishing amplitude D occurs. -/
namespace LemScalar
open MeasureTheory

noncomputable def blochKernel (a S : ℝ) : ℝ := a^2/(a^2+S)
noncomputable def blochPrimitive (a : ℝ → ℝ) (S t : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..t, blochKernel (a x) S

/-- The positive root provides the parameter for every negative energy. -/
theorem bloch_parameter_exists (C K lam h : ℝ) (hC : 0<C) (hl : 0<lam) :
    ∃ S : ℝ, 0<S ∧ C=S*(lam*S-K-h^2) := by
  let d := Real.sqrt ((K+h^2)^2+4*C*lam)
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hd2 : d^2=(K+h^2)^2+4*C*lam := Real.sq_sqrt (by positivity)
  have hd : K+h^2+d>0 := by
    by_contra! hh
    have hn : d ≤ -(K+h^2) := by linarith
    have hnn : 0 ≤ -(K+h^2) := le_trans hd0 hn
    have hsq := mul_le_mul hn hn hd0 hnn
    nlinarith [mul_pos hC hl]
  refine ⟨(K+h^2+d)/(2*lam),div_pos hd (by positivity),?_⟩
  have heq : lam*((K+h^2+d)/(2*lam))=(K+h^2+d)/2 := by
    field_simp [ne_of_gt hl]
  rw [heq]
  calc
    C = (d^2-(K+h^2)^2)/(4*lam) := by rw [hd2]; field_simp [ne_of_gt hl]; ring
    _ = _ := by field_simp [ne_of_gt hl]; ring

/-- The tensor parameter has a positive real Bloch rate throughout the open gap. -/
theorem bloch_tensor_parameter (C K lam M T : ℝ) (hC : 0<C) (hl : 0<lam)
    (hM : 0<M) (hF : C=M*(K+lam*M)) (hlo : K<T) (hhi : T<K+lam*M)
    (hK : 0≤K) :
    ∃ S h : ℝ, 0<S ∧ 0<h ∧ C=S*(lam*S-K-h^2) ∧ T=K+C/S := by
  let R := (T-K)/lam
  have hR : 0<R := div_pos (sub_pos.mpr hlo) hl
  have hRM : R<M := (div_lt_iff₀ hl).2 (by linarith)
  let S := C/(lam*R)
  have hS : 0<S := div_pos hC (mul_pos hl hR)
  have hf : C-K*R-lam*R^2=(M-R)*(K+lam*(M+R)) := by rw [hF]; ring
  have hx : 0<C-K*R-lam*R^2 := by
    rw [hf]
    exact mul_pos (sub_pos.mpr hRM) (by positivity)
  let h := Real.sqrt ((C-K*R-lam*R^2)/R)
  have hh : 0<h := Real.sqrt_pos.2 (div_pos hx hR)
  have hh2 : h^2=(C-K*R-lam*R^2)/R := Real.sq_sqrt (div_pos hx hR).le
  have hTR : T=K+lam*R := by dsimp [R]; field_simp [ne_of_gt hl]; ring
  have hSR : C/S=lam*R := by dsimp [S]; field_simp [ne_of_gt hC,ne_of_gt hl,ne_of_gt hR]
  refine ⟨S,h,hS,hh,?_,by rw [hSR]; exact hTR⟩
  rw [hh2]
  dsimp [S]
  field_simp [ne_of_gt hl,ne_of_gt hR]
  ring

/-- A continuous, globally regular phase integrand. -/
theorem blochKernel_continuous (a : ℝ → ℝ) (S : ℝ) (hS : 0<S) (ha : Continuous a) :
    Continuous (fun x => blochKernel (a x) S) := by
  unfold blochKernel
  exact (ha.pow 2).div ((ha.pow 2).add continuous_const) (fun x => ne_of_gt (by positivity))

/-- Construct the primitive rather than assuming its existence. -/
theorem blochPrimitive_deriv (a : ℝ → ℝ) (S t : ℝ) (hS : 0<S) (ha : Continuous a) :
    HasDerivAt (blochPrimitive a S) (blochKernel (a t) S) t := by
  have hc := blochKernel_continuous a S hS ha
  exact (intervalIntegral.integral_hasStrictDerivAt_right
    (hc.intervalIntegrable (μ := volume) 0 t) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).hasDerivAt

/-- Translation formula for the actual integral. -/
theorem blochPrimitive_period (a : ℝ → ℝ) (S L t : ℝ) (hS : 0<S) (ha : Continuous a)
    (hap : ∀ x, a (x+L) = -a x) :
    blochPrimitive a S (t+L)=blochPrimitive a S t+blochPrimitive a S L := by
  let P := blochPrimitive a S
  have hp (x : ℝ) := blochPrimitive_deriv a S x hS ha
  have hd (x : ℝ) : HasDerivAt (fun y => P (y+L)-P y) 0 x := by
    apply (((hp (x+L)).comp x ((hasDerivAt_id x).add_const L)).sub (hp x)).congr_deriv
    simp [blochKernel,hap x]
  have hc := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) t 0
  have h0 : P 0=0 := by simp [P,blochPrimitive]
  change P (t+L)-P t=P (0+L)-P 0 at hc
  rw [zero_add,h0,sub_zero] at hc
  change P (t+L)=P t+P L
  linarith

/-- Strict positivity of the tensor exponent on any nontrivial cycle. -/
theorem blochPrimitive_pos (a : ℝ → ℝ) (S L : ℝ) (hS : 0<S) (hL : 0<L)
    (ha : Continuous a) (hnz : ∃ t ∈ Set.Icc 0 L, a t≠0) : 0<blochPrimitive a S L := by
  unfold blochPrimitive
  apply intervalIntegral.integral_pos hL (blochKernel_continuous a S hS ha).continuousOn
  · intro x _
    unfold blochKernel
    positivity
  · rcases hnz with ⟨t,ht,ht0⟩
    refine ⟨t,ht,?_⟩
    unfold blochKernel
    exact div_pos (sq_pos_of_ne_zero ht0) (by positivity)

/-- Strict decrease of the normalized negative-scalar exponent with the root S. -/
theorem blochPrimitive_strict_decrease (a : ℝ → ℝ) (S1 S2 L : ℝ)
    (hS1 : 0<S1) (hS2 : S1<S2) (hL : 0<L) (ha : Continuous a)
    (hnz : ∃ t ∈ Set.Icc 0 L, a t≠0) :
    blochPrimitive a S2 L < blochPrimitive a S1 L := by
  have hS2' : 0<S2 := lt_trans hS1 hS2
  unfold blochPrimitive
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hL
    (blochKernel_continuous a S2 hS2' ha).continuousOn
    (blochKernel_continuous a S1 hS1 ha).continuousOn
  · intro x _
    unfold blochKernel
    apply (div_le_div_iff₀ (by positivity : 0<(a x)^2+S2) (by positivity : 0<(a x)^2+S1)).2
    nlinarith [mul_nonneg (sq_nonneg (a x)) (sub_nonneg.mpr hS2.le)]
  · rcases hnz with ⟨t,ht,ht0⟩
    refine ⟨t,ht,?_⟩
    unfold blochKernel
    apply (div_lt_div_iff₀ (by positivity : 0<(a t)^2+S2) (by positivity : 0<(a t)^2+S1)).2
    nlinarith [mul_pos (sq_pos_of_ne_zero ht0) (sub_pos.mpr hS2)]

/-- The root S is strictly increasing in h² (h positive). -/
theorem bloch_parameter_order (C K lam h1 h2 S1 S2 : ℝ) (hC : 0<C) (hl : 0<lam)
    (hS1 : 0<S1) (hS2 : 0<S2) (hh1 : 0<h1) (hh2 : h1<h2)
    (hr1 : C=S1*(lam*S1-K-h1^2)) (hr2 : C=S2*(lam*S2-K-h2^2)) : S1<S2 := by
  -- The direct comparison avoids differentiating the root formula.
  have h1' : C/S1=lam*S1-K-h1^2 := (div_eq_iff (ne_of_gt hS1)).2 (by linarith [hr1])
  have h2' : C/S2=lam*S2-K-h2^2 := (div_eq_iff (ne_of_gt hS2)).2 (by linarith [hr2])
  by_contra! hh
  have hd : C/S1≤C/S2 := (div_le_div_iff₀ hS1 hS2).2 (mul_le_mul_of_nonneg_left hh hC.le)
  have hs : h1^2<h2^2 := by nlinarith [mul_pos (sub_pos.mpr hh2) (by linarith : 0<h1+h2)]
  rw [h1',h2'] at hd
  nlinarith [mul_nonneg hl.le (sub_nonneg.mpr hh)]

/-- At most one negative exceptional energy, characterized without zeta functions. -/
theorem negative_exception_unique (a : ℝ → ℝ) (C K lam h1 h2 S1 S2 L : ℝ)
    (hC : 0<C) (hl : 0<lam) (hS1 : 0<S1) (hS2 : 0<S2)
    (hh1 : 0<h1) (hh2 : h1<h2) (hL : 0<L) (ha : Continuous a)
    (hnz : ∃ t ∈ Set.Icc 0 L, a t≠0)
    (hr1 : C=S1*(lam*S1-K-h1^2)) (hr2 : C=S2*(lam*S2-K-h2^2))
    (he1 : 2*blochPrimitive a S1 L-L=0) : 2*blochPrimitive a S2 L-L<0 := by
  have hs := bloch_parameter_order C K lam h1 h2 S1 S2 hC hl hS1 hS2 hh1 hh2 hr1 hr2
  have hp := blochPrimitive_strict_decrease a S1 S2 L hS1 hs hL ha hnz
  linarith

noncomputable def scalarBlochRate (a h S : ℝ) : ℝ := h*((a^2-S)/(a^2+S))
noncomputable def scalarBlochRFactor (a v C K lam h S : ℝ) : ℝ :=
  a*(-2*lam+(-h^2-K)*(K+lam*a^2)/C)-(-h^2-K)*h*v/C+2*h*((v+h*a)/(a^2+S))
noncomputable def scalarBlochRJet (a v C K lam h S : ℝ) : ℝ :=
  v*(-2*lam+(-h^2-K)*(K+lam*a^2)/C)+a*((-h^2-K)*(2*lam*a*v)/C)
  -(-h^2-K)*h*(-K*a-2*lam*a^3)/C+
  2*h*((((-K*a-2*lam*a^3)+h*v)*(a^2+S)-(v+h*a)*(2*a*v))/(a^2+S)^2)

/-- Actual derivative of the globally nonsingular scalar prefactor. -/
theorem scalarBlochRFactor_deriv (a v : ℝ → ℝ) (C K lam h S t : ℝ) (hS : 0<S)
    (ha : HasDerivAt a (v t) t) (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t) :
    HasDerivAt (fun x => scalarBlochRFactor (a x) (v x) C K lam h S)
      (scalarBlochRJet (a t) (v t) C K lam h S) t := by
  have hb : HasDerivAt (fun x => -2*lam+(-h^2-K)*(K+lam*(a x)^2)/C)
      ((-h^2-K)*(2*lam*a t*v t)/C) t := by
    have hh := (((((ha.pow 2).const_mul lam).const_add K).const_mul (-h^2-K)).div_const C).const_add (-2*lam)
    exact hh.congr_deriv (by ring)
  have hn : HasDerivAt (fun x => v x+h*a x) (-K*a t-2*lam*(a t)^3+h*v t) t := hv.add (ha.const_mul h)
  have hd : HasDerivAt (fun x => (a x)^2+S) (2*a t*v t) t := ((ha.pow 2).add_const S).congr_deriv (by ring)
  have hden : (a t)^2+S≠0 := ne_of_gt (by positivity)
  unfold scalarBlochRFactor scalarBlochRJet
  exact (((ha.mul hb).sub ((hv.const_mul ((-h^2-K)*h)).div_const C)).add
    ((hn.div hd hden).const_mul (2*h))).congr_deriv (by ring)

set_option maxHeartbeats 4000000 in
/-- Polynomial certificates for the actual regular scalar Bloch equation. -/
theorem scalarBloch_equations (a v C K lam h S : ℝ) (hC : C≠0) (hS : 0<S)
    (hF : v^2=C-K*a^2-lam*a^4) (hr : C=S*(lam*S-K-h^2)) :
    let q := v+h*a
    let r := scalarBlochRFactor a v C K lam h S
    let f := allEnergyF a v C K (-h^2)
    let b := allEnergyB a v C K lam (-h^2);
    (-K*a-2*lam*a^3+h*v+scalarBlochRate a h S*q=f*q+a^2*r) ∧
    (scalarBlochRJet a v C K lam h S+scalarBlochRate a h S*r= -b*q-f*r) := by
  dsimp only
  have hden : a^2+S≠0 := ne_of_gt (by positivity)
  have hf0 : v^2-C+K*a^2+lam*a^4=0 := by linarith
  have hr0 : C-S*(lam*S-K-h^2)=0 := sub_eq_zero.mpr hr
  constructor
  · apply sub_eq_zero.mp
    calc
      _ = (a*(K+h^2)/C)*(v^2-C+K*a^2+lam*a^4) := by
        unfold scalarBlochRate scalarBlochRFactor allEnergyF
        field_simp [hC,hden]
        ring
      _ = 0 := by rw [hf0,mul_zero]
  · apply sub_eq_zero.mp
    calc
      _ = ((K+h^2)^2*v/C^2-2*a*h*(2*C+(K+h^2)*(S+a^2))/(C*(S+a^2)^2))*(v^2-C+K*a^2+lam*a^4)
          -4*a*h/(S+a^2)^2*(C-S*(lam*S-K-h^2)) := by
        unfold scalarBlochRJet scalarBlochRate scalarBlochRFactor allEnergyB allEnergyF
        have hd' : S+a^2≠0 := ne_of_gt (by positivity)
        field_simp [hC,hden,hd']
        ring
      _ = 0 := by rw [hf0,hr0]; ring

noncomputable def scalarBlochQ (a v : ℝ → ℝ) (h S t : ℝ) : ℝ :=
  Real.exp (h*(2*blochPrimitive a S t-t))*(v t+h*a t)
noncomputable def scalarBlochR (a v : ℝ → ℝ) (C K lam h S t : ℝ) : ℝ :=
  Real.exp (h*(2*blochPrimitive a S t-t))*scalarBlochRFactor (a t) (v t) C K lam h S

/-- The explicit negative-energy solutions solve the regular equations at every
    time, including all zeros of a and D. h is signed; use h and -h for the pair. -/
theorem scalarBloch_regular_jet (a v : ℝ → ℝ) (C K lam h S t : ℝ)
    (hC : C≠0) (hS : 0<S) (hr : C=S*(lam*S-K-h^2))
    (hF : (v t)^2=C-K*(a t)^2-lam*(a t)^4) (hca : Continuous a)
    (ha : HasDerivAt a (v t) t) (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t) :
    let q := scalarBlochQ a v h S
    let r := scalarBlochR a v C K lam h S
    let f := allEnergyF (a t) (v t) C K (-h^2)
    let b := allEnergyB (a t) (v t) C K lam (-h^2)
    HasDerivAt q (f*q t+(a t)^2*r t) t ∧ HasDerivAt r (-b*q t-f*r t) t := by
  dsimp only
  let Z := fun x => Real.exp (h*(2*blochPrimitive a S x-x))
  have hz : HasDerivAt Z (Z t*scalarBlochRate (a t) h S) t := by
    have hh := ((((blochPrimitive_deriv a S t hS hca).const_mul 2).sub (hasDerivAt_id t)).const_mul h).exp
    apply hh.congr_deriv
    change Real.exp (h*(2*blochPrimitive a S t-t))*(h*(2*blochKernel (a t) S-1))=Z t*scalarBlochRate (a t) h S
    dsimp [Z]
    unfold blochKernel scalarBlochRate
    have hd : (a t)^2+S≠0 := ne_of_gt (by positivity)
    field_simp [hd]
    ring
  have hq := hv.add (ha.const_mul h)
  have hR := scalarBlochRFactor_deriv a v C K lam h S t hS ha hv
  have he := scalarBloch_equations (a t) (v t) C K lam h S hC hS hF hr
  dsimp only at he
  constructor
  · unfold scalarBlochQ scalarBlochR
    apply (hz.mul hq).congr_deriv
    change Z t*scalarBlochRate (a t) h S*(v t+h*a t)+Z t*(-K*a t-2*lam*(a t)^3+h*v t)=_
    change _ = allEnergyF (a t) (v t) C K (-h^2)*(Z t*(v t+h*a t))+(a t)^2*(Z t*scalarBlochRFactor (a t) (v t) C K lam h S)
    linear_combination Z t*he.1
  · unfold scalarBlochQ scalarBlochR
    apply (hz.mul hR).congr_deriv
    change Z t*scalarBlochRate (a t) h S*scalarBlochRFactor (a t) (v t) C K lam h S+Z t*scalarBlochRJet (a t) (v t) C K lam h S = _
    change _ = -allEnergyB (a t) (v t) C K lam (-h^2)*(Z t*(v t+h*a t))-allEnergyF (a t) (v t) C K (-h^2)*(Z t*scalarBlochRFactor (a t) (v t) C K lam h S)
    linear_combination Z t*he.2

/-- Initial determinant of the two actual regular scalar solutions. -/
theorem scalarBloch_wronskian_zero (a v : ℝ → ℝ) (C K lam h S : ℝ)
    (hC : C≠0) (hS : 0<S) (ha0 : a 0=0) (hv0 : (v 0)^2=C)
    (hr : C=S*(lam*S-K-h^2)) :
    scalarBlochQ a v h S 0*scalarBlochR a v C K lam (-h) S 0-
      scalarBlochR a v C K lam h S 0*scalarBlochQ a v (-h) S 0= -2*h*(C/S+lam*S) := by
  have hj : C/S=lam*S-K-h^2 := (div_eq_iff (ne_of_gt hS)).2 (by rw [hr]; ring)
  unfold scalarBlochQ scalarBlochR scalarBlochRFactor blochPrimitive
  rw [ha0]
  simp
  calc
    _ = 2*h*((-h^2-K)*((v 0)^2/C)-2*((v 0)^2/S)) := by ring
    _ = _ := by rw [hv0,div_self hC,hj]; ring

/-- The scalar multiplier is positive: the sign of a cancels that of v+h*a. -/
theorem scalarBloch_period (a v : ℝ → ℝ) (h S L t : ℝ) (hS : 0<S)
    (ha : ∀ x, HasDerivAt a (v x) x) (hap : ∀ x, a (x+L) = -a x) :
    scalarBlochQ a v h S (t+L)/a (t+L) =
      Real.exp (h*(2*blochPrimitive a S L-L))*(scalarBlochQ a v h S t/a t) := by
  have hca : Continuous a := continuous_iff_continuousAt.2 (fun x => (ha x).continuousAt)
  have hvp := background_velocity_flip a v L t ha hap
  unfold scalarBlochQ
  rw [hvp,hap t,blochPrimitive_period a S L t hS hca hap]
  have he : h*(2*(blochPrimitive a S t+blochPrimitive a S L)-(t+L)) =
      h*(2*blochPrimitive a S L-L)+h*(2*blochPrimitive a S t-t) := by ring
  rw [he,Real.exp_add]
  rw [show -v t+h*(-a t)=-(v t+h*a t) by ring]
  have hneg (x y : ℝ) : (-x) / (-y) = x / y := by simp
  rw [mul_neg, hneg]
  ring

noncomputable def tensorBlochRate (a v h S : ℝ) : ℝ := (h*a^2-a*v)/(a^2+S)
noncomputable def tensorBlochRateJet (a v K lam h S : ℝ) : ℝ :=
  ((2*h*a*v-(v^2+a*(-K*a-2*lam*a^3)))*(a^2+S)-(h*a^2-a*v)*(2*a*v))/(a^2+S)^2
noncomputable def tensorBlochWFactor (a v K lam h S : ℝ) : ℝ :=
  -K*a-2*lam*a^3+h*v+tensorBlochRate a v h S*(v+h*a)
noncomputable def tensorBlochWJet (a v K lam h S : ℝ) : ℝ :=
  -(K+6*lam*a^2)*v+h*(-K*a-2*lam*a^3)+tensorBlochRateJet a v K lam h S*(v+h*a)+
    tensorBlochRate a v h S*(-K*a-2*lam*a^3+h*v)

/-- Derivative of the nonsingular tensor jet factor. -/
theorem tensorBlochWFactor_deriv (a v : ℝ → ℝ) (K lam h S t : ℝ) (hS : 0<S)
    (ha : HasDerivAt a (v t) t) (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t) :
    HasDerivAt (fun x => tensorBlochWFactor (a x) (v x) K lam h S)
      (tensorBlochWJet (a t) (v t) K lam h S) t := by
  have hacc : HasDerivAt (fun x => -K*a x-2*lam*(a x)^3) (-(K+6*lam*(a t)^2)*v t) t := by
    exact ((ha.const_mul (-K)).sub ((ha.pow 3).const_mul (2*lam))).congr_deriv (by ring)
  have hq := hv.add (ha.const_mul h)
  have hn : HasDerivAt (fun x => h*(a x)^2-a x*v x)
      (2*h*a t*v t-((v t)^2+a t*(-K*a t-2*lam*(a t)^3))) t := by
    exact (((ha.pow 2).const_mul h).sub (ha.mul hv)).congr_deriv (by ring)
  have hd : HasDerivAt (fun x => (a x)^2+S) (2*a t*v t) t := ((ha.pow 2).add_const S).congr_deriv (by ring)
  have hden : (a t)^2+S≠0 := ne_of_gt (by positivity)
  have hm : HasDerivAt (fun x => tensorBlochRate (a x) (v x) h S)
      (tensorBlochRateJet (a t) (v t) K lam h S) t := hn.div hd hden
  unfold tensorBlochWFactor tensorBlochWJet
  exact ((hacc.add (hv.const_mul h)).add (hm.mul hq)).congr_deriv (by simp only [Pi.add_apply]; ring)

set_option maxHeartbeats 4000000 in
/-- Exact tensor differential identity; certificate uses only the two background equations. -/
theorem tensorBloch_equation (a v C K lam h S : ℝ) (hS : 0<S)
    (hF : v^2=C-K*a^2-lam*a^4) (hr : C=S*(lam*S-K-h^2)) :
    tensorBlochWJet a v K lam h S+tensorBlochRate a v h S*tensorBlochWFactor a v K lam h S =
      tensorV a lam (K+C/S)*(v+h*a) := by
  have hd : a^2+S≠0 := ne_of_gt (by positivity)
  have hd' : S+a^2≠0 := ne_of_gt (by positivity)
  have hf0 : v^2-C+K*a^2+lam*a^4=0 := by linarith
  have hr0 : C-S*(lam*S-K-h^2)=0 := sub_eq_zero.mpr hr
  apply sub_eq_zero.mp
  calc
    _ = (-S*a*h-S*v-2*a^3*h+2*a^2*v)/(S+a^2)^2*(v^2-C+K*a^2+lam*a^4)+
      a^2*(4*S*v+a^3*h+a^2*v)/(S*(S+a^2)^2)*(C-S*(lam*S-K-h^2)) := by
      unfold tensorBlochWJet tensorBlochWFactor tensorBlochRate tensorBlochRateJet tensorV
      field_simp [hd,hd',ne_of_gt hS]
      ring
    _ = 0 := by rw [hf0,hr0]; ring

noncomputable def tensorBlochScale (a : ℝ → ℝ) (h S t : ℝ) : ℝ :=
  Real.exp (h*blochPrimitive a S t)/Real.sqrt ((a t)^2+S)
noncomputable def tensorBlochY (a v : ℝ → ℝ) (h S t : ℝ) : ℝ :=
  tensorBlochScale a h S t*(v t+h*a t)
noncomputable def tensorBlochW (a v : ℝ → ℝ) (K lam h S t : ℝ) : ℝ :=
  tensorBlochScale a h S t*tensorBlochWFactor (a t) (v t) K lam h S

/-- The scale's logarithmic derivative is regular throughout the cycle. -/
theorem tensorBlochScale_deriv (a v : ℝ → ℝ) (h S t : ℝ) (hS : 0<S)
    (hca : Continuous a) (ha : HasDerivAt a (v t) t) :
    HasDerivAt (tensorBlochScale a h S) (tensorBlochScale a h S t*tensorBlochRate (a t) (v t) h S) t := by
  have hd : HasDerivAt (fun x => (a x)^2+S) (2*a t*v t) t := ((ha.pow 2).add_const S).congr_deriv (by ring)
  have hp : 0<(a t)^2+S := by positivity
  have hr0 : Real.sqrt ((a t)^2+S)≠0 := ne_of_gt (Real.sqrt_pos.2 hp)
  have hr2 := Real.sq_sqrt hp.le
  have he := ((blochPrimitive_deriv a S t hS hca).const_mul h).exp
  unfold tensorBlochScale
  apply (he.div (hd.sqrt (ne_of_gt hp)) hr0).congr_deriv
  unfold blochKernel tensorBlochRate
  generalize hR : Real.sqrt ((a t)^2+S)=R at hr0 hr2 ⊢
  rw [← hr2]
  field_simp [hr0]

/-- Actual tensor Bloch solution, valid even at the zeros of D_T. -/
theorem tensorBloch_jet (a v : ℝ → ℝ) (C K lam h S t : ℝ) (hS : 0<S)
    (hr : C=S*(lam*S-K-h^2)) (hF : (v t)^2=C-K*(a t)^2-lam*(a t)^4)
    (hca : Continuous a) (ha : HasDerivAt a (v t) t) (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t) :
    HasDerivAt (tensorBlochY a v h S) (tensorBlochW a v K lam h S t) t ∧
    HasDerivAt (tensorBlochW a v K lam h S) (tensorV (a t) lam (K+C/S)*tensorBlochY a v h S t) t := by
  have hs := tensorBlochScale_deriv a v h S t hS hca ha
  have hq := hv.add (ha.const_mul h)
  have hw := tensorBlochWFactor_deriv a v K lam h S t hS ha hv
  constructor
  · unfold tensorBlochY tensorBlochW tensorBlochWFactor
    exact (hs.mul hq).congr_deriv (by simp only [Pi.add_apply]; ring)
  · unfold tensorBlochY tensorBlochW
    apply (hs.mul hw).congr_deriv
    have hh := tensorBloch_equation (a t) (v t) C K lam h S hS hF hr
    change tensorBlochScale a h S t*tensorBlochRate (a t) (v t) h S*tensorBlochWFactor (a t) (v t) K lam h S+
      tensorBlochScale a h S t*tensorBlochWJet (a t) (v t) K lam h S = _
    linear_combination tensorBlochScale a h S t*hh

/-- The Bloch multiplier in the tensor gap is negative with modulus >1 for h>0. -/
theorem tensorBloch_period (a v : ℝ → ℝ) (h S L t : ℝ) (hS : 0<S)
    (ha : ∀ x, HasDerivAt a (v x) x) (hap : ∀ x, a (x+L) = -a x) :
    tensorBlochY a v h S (t+L)= -Real.exp (h*blochPrimitive a S L)*tensorBlochY a v h S t := by
  have hca : Continuous a := continuous_iff_continuousAt.2 (fun x => (ha x).continuousAt)
  have hvp := background_velocity_flip a v L t ha hap
  unfold tensorBlochY tensorBlochScale
  rw [hvp,hap t,blochPrimitive_period a S L t hS hca hap,neg_sq]
  have he : h*(blochPrimitive a S t+blochPrimitive a S L) =
      h*blochPrimitive a S t+h*blochPrimitive a S L := by ring
  rw [he, Real.exp_add]
  ring

/-- Actual eigenmode at the lower tensor edge and its independent secular partner. -/
theorem tensor_lower_edge_pair (a v I : ℝ → ℝ) (K lam t : ℝ)
    (ha : HasDerivAt a (v t) t) (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t)
    (hI : HasDerivAt I ((a t)^2) t) :
    let y := fun x => v x+lam*a x*I x
    let w := fun x => -K*a x-2*lam*(a x)^3+lam*(v x*I x+a x*(a x)^2)
    HasDerivAt y (w t) t ∧ HasDerivAt w (tensorV (a t) lam K*y t) t := by
  dsimp only
  have hacc : HasDerivAt (fun x => -K*a x-2*lam*(a x)^3) (-(K+6*lam*(a t)^2)*v t) t := by
    exact ((ha.const_mul (-K)).sub ((ha.pow 3).const_mul (2*lam))).congr_deriv (by ring)
  constructor
  · exact (hv.add ((ha.const_mul lam).mul hI)).congr_deriv (by ring)
  · apply (hacc.add (((hv.mul hI).add (ha.mul (ha.pow 2))).const_mul lam)).congr_deriv
    simp only [Pi.pow_apply]
    unfold tensorV
    ring

/-- Genuine iterate theorem, not just the trace of a stipulated matrix. -/
theorem bloch_iterates (y : ℝ → ℝ) (L m t : ℝ) (hp : ∀ x, y (x+L)=m*y x) :
    ∀ n : ℕ, y (t+(n:ℝ)*L)=m^n*y t := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,show t+((n:ℝ)+1)*L=t+(n:ℝ)*L+L by ring,hp,ih,pow_succ]
    ring

/-- A conserved nonzero determinant gives the full global solution-space representation. -/
theorem allEnergy_basis_spans (a f b q r q1 r1 q2 r2 : ℝ → ℝ) (s t : ℝ)
    (hq : ∀ x, HasDerivAt q (f x*q x+(a x)^2*r x) x)
    (hr : ∀ x, HasDerivAt r (-b x*q x-f x*r x) x)
    (hq1 : ∀ x, HasDerivAt q1 (f x*q1 x+(a x)^2*r1 x) x)
    (hr1 : ∀ x, HasDerivAt r1 (-b x*q1 x-f x*r1 x) x)
    (hq2 : ∀ x, HasDerivAt q2 (f x*q2 x+(a x)^2*r2 x) x)
    (hr2 : ∀ x, HasDerivAt r2 (-b x*q2 x-f x*r2 x) x) :
    let d := q1 s*r2 s-r1 s*q2 s
    let A := q s*r2 s-r s*q2 s
    let B := q1 s*r s-r1 s*q s
    q t*d=A*q1 t+B*q2 t ∧ r t*d=A*r1 t+B*r2 t := by
  dsimp only
  have hd := allEnergy_wronskian_constant a f b q1 r1 q2 r2 s t hq1 hr1 hq2 hr2
  have hA := allEnergy_wronskian_constant a f b q r q2 r2 s t hq hr hq2 hr2
  have hB := allEnergy_wronskian_constant a f b q1 r1 q r s t hq1 hr1 hq hr
  rw [hd,hA,hB]
  constructor <;> ring

end LemScalar


/-! ## Closure of the background construction by a global phase inverse.
The positive turning amplitude and anti-periodicity are constructed, rather
than imposed, using a strictly increasing quadrature with a uniform lower slope. -/
namespace LemScalar
open MeasureTheory Filter Topology

/-- A differentiable real clock with a uniformly positive derivative admits a
    continuous, differentiable inverse on the entire real line. -/
theorem clock_global_inverse (F g : ℝ → ℝ) (lowerBound : ℝ) (hm : 0 < lowerBound)
    (hF : ∀ x, HasDerivAt F (g x) x) (hg : ∀ x, lowerBound ≤ g x) (h0 : F 0=0) :
    ∃ θ : ℝ → ℝ, (∀ t, F (θ t)=t) ∧ (∀ x, θ (F x)=x) ∧ StrictMono θ ∧
      (∀ t, HasDerivAt θ ((g (θ t))⁻¹) t) := by
  have hmono : StrictMono F := strictMono_of_deriv_pos (fun x => by rw [(hF x).deriv]; exact lt_of_lt_of_le hm (hg x))
  have hlin : Monotone (fun x => F x-lowerBound*x) := by
    have hd (x : ℝ) : HasDerivAt (fun t => F t-lowerBound*t) (g x-lowerBound) x :=
      ((hF x).sub ((hasDerivAt_id x).const_mul lowerBound)).congr_deriv (by ring)
    exact monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt)
      (fun x => by rw [(hd x).deriv]; exact sub_nonneg.mpr (hg x))
  have hcont : Continuous F := continuous_iff_continuousAt.2 (fun x => (hF x).continuousAt)
  have hsurj : Function.Surjective F := by
    intro y
    let R := |y|/lowerBound+1
    have hR : 0<R := by dsimp [R]; positivity
    have hRm : lowerBound*R=|y|+lowerBound := by
      dsimp [R]
      calc
        lowerBound * (|y| / lowerBound + 1) = (|y| / lowerBound) * lowerBound + lowerBound := by ring
        _ = |y| + lowerBound := by rw [div_mul_cancel₀ _ (ne_of_gt hm)]
    have hhi := hlin (show (0:ℝ)≤R from hR.le)
    have hlo := hlin (show -R≤(0:ℝ) by linarith)
    dsimp only at hhi hlo
    rw [h0] at hhi hlo
    have hy : y ∈ Set.Icc (F (-R)) (F R) := by
      constructor <;> linarith [le_abs_self y,neg_abs_le y]
    obtain ⟨x,_,hx⟩ := intermediate_value_Icc (show -R≤R by linarith) hcont.continuousOn hy
    exact ⟨x,hx⟩
  let e : ℝ ≃o ℝ :=
    { toEquiv := Equiv.ofBijective F ⟨hmono.injective, hsurj⟩
      map_rel_iff' := by
        intro x y
        exact hmono.le_iff_le }
  let θ : ℝ → ℝ := e.symm
  have hright (t : ℝ) : F (θ t)=t := e.apply_symm_apply t
  have hleft (x : ℝ) : θ (F x)=x := e.symm_apply_apply x
  have hc : Continuous θ := e.symm.continuous
  refine ⟨θ,hright,hleft,e.symm.strictMono,?_⟩
  intro t
  exact HasDerivAt.of_local_left_inverse hc.continuousAt (hF (θ t))
    (ne_of_gt (lt_of_lt_of_le hm (hg (θ t)))) (Eventually.of_forall hright)

noncomputable def phaseSpeed (K lam M x : ℝ) : ℝ :=
  Real.sqrt (K+lam*M*(1+(Real.sin x)^2))
noncomputable def phaseClock (K lam M x : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..x, (phaseSpeed K lam M t)⁻¹

/-- All parameters C>0, lam>0 and real curvature possess a positive turning amplitude. -/
theorem background_turning_amplitude (C K lam : ℝ) (hC : 0<C) (hl : 0<lam) :
    ∃ M : ℝ, 0<M ∧ C=M*(K+lam*M) := by
  obtain ⟨M,hM,h⟩ := bloch_parameter_exists C (-K) lam 0 hC hl
  refine ⟨M,hM,?_⟩
  calc C = M*(lam*M-(-K)-(0:ℝ)^2) := h
       _ = M*(K+lam*M) := by ring

/-- Actual background solution, with its real anti-period and positive half-cycle,
    for all curvatures. No existence, periodicity or turning-point hypothesis is assumed. -/
theorem background_periodic_exists (C K lam : ℝ) (hC : 0<C) (hl : 0<lam) :
    ∃ a v : ℝ → ℝ, ∃ M L : ℝ, 0<M ∧ 0<L ∧ C=M*(K+lam*M) ∧
      a 0=0 ∧ v 0=Real.sqrt C ∧
      (∀ t, HasDerivAt a (v t) t) ∧
      (∀ t, HasDerivAt v (-K*a t-2*lam*(a t)^3) t) ∧
      (∀ t, (v t)^2=C-K*(a t)^2-lam*(a t)^4) ∧
      (∀ t, a (t+L)= -a t) ∧
      (∀ t, (a t)^2≤M) ∧ (∀ t ∈ Set.Ioo 0 L, 0<a t) := by
  obtain ⟨M,hM,hrel⟩ := background_turning_amplitude C K lam hC hl
  have hbase : 0<K+lam*M := by
    by_contra! h
    have hn := mul_nonpos_of_nonneg_of_nonpos hM.le h
    linarith
  let A := Real.sqrt M
  have hA : 0<A := Real.sqrt_pos.2 hM
  have hA2 : A^2=M := Real.sq_sqrt hM.le
  let b := phaseSpeed K lam M
  let F := phaseClock K lam M
  have hrad (x : ℝ) : 0<K+lam*M*(1+(Real.sin x)^2) := by
    nlinarith [mul_nonneg (mul_nonneg hl.le hM.le) (sq_nonneg (Real.sin x))]
  have hb (x : ℝ) : 0<b x := Real.sqrt_pos.2 (hrad x)
  have hb2 (x : ℝ) : (b x)^2=K+lam*M*(1+(Real.sin x)^2) := Real.sq_sqrt (hrad x).le
  have hcB : Continuous b := by
    change Continuous (fun x : ℝ => Real.sqrt (K+lam*M*(1+(Real.sin x)^2)))
    fun_prop
  have hc : Continuous (fun x => (b x)⁻¹) := hcB.inv₀ (fun x => ne_of_gt (hb x))
  have hF (x : ℝ) : HasDerivAt F ((b x)⁻¹) x :=
    (intervalIntegral.integral_hasStrictDerivAt_right (hc.intervalIntegrable (μ := volume) 0 x)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).hasDerivAt
  have hF0 : F 0=0 := by simp [F,phaseClock]
  let B := Real.sqrt (K+2*lam*M)
  have hB0 : 0<K+2*lam*M := by nlinarith [mul_pos hl hM]
  have hB : 0<B := Real.sqrt_pos.2 hB0
  have hB2 : B^2=K+2*lam*M := Real.sq_sqrt hB0.le
  have hbB (x : ℝ) : b x≤B := by
    have hs : (Real.sin x)^2≤1 := by nlinarith [Real.sin_sq_add_cos_sq x,sq_nonneg (Real.cos x)]
    have hh : (b x)^2≤B^2 := by rw [hb2,hB2]; nlinarith [mul_nonneg (mul_nonneg hl.le hM.le) (sub_nonneg.mpr hs)]
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (add_pos (hb x) hB)]
  have hmin (x : ℝ) : B⁻¹ ≤ (b x)⁻¹ := (inv_le_inv₀ hB (hb x)).2 (hbB x)
  obtain ⟨θ,hright,hleft,hθmono,hθ'⟩ := clock_global_inverse F (fun x => (b x)⁻¹) B⁻¹ (inv_pos.mpr hB) hF hmin hF0
  have hθ (t : ℝ) : HasDerivAt θ (b (θ t)) t := by simpa using hθ' t
  let L := F Real.pi
  have hFmono : StrictMono F := strictMono_of_deriv_pos (fun x => by rw [(hF x).deriv]; exact inv_pos.mpr (hb x))
  have hL : 0<L := by have h := hFmono Real.pi_pos; rw [hF0] at h; exact h
  have hθ0 : θ 0=0 := calc
    θ 0 = θ (F 0) := congrArg θ hF0.symm
    _ = 0 := hleft 0
  have hθL : θ L=Real.pi := hleft Real.pi
  have hbp (x : ℝ) : b (x+Real.pi)=b x := by simp [b,phaseSpeed,Real.sin_add_pi]
  have hperiod (x : ℝ) : F (x+Real.pi)=F x+L := by
    have hd (t : ℝ) : HasDerivAt (fun y => F (y+Real.pi)-F y) 0 t := by
      apply (((hF (t+Real.pi)).comp t ((hasDerivAt_id t).add_const Real.pi)).sub (hF t)).congr_deriv
      simp [hbp]
    have hh := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) x 0
    change F (x+Real.pi)-F x=F (0+Real.pi)-F 0 at hh
    rw [zero_add,hF0,sub_zero] at hh
    change F (x+Real.pi)=F x+F Real.pi
    linarith
  have hθp (t : ℝ) : θ (t+L)=θ t+Real.pi := by
    apply hFmono.injective
    rw [hright,hperiod,hright]
  let a := fun t => A*Real.sin (θ t)
  let v := fun t => A*Real.cos (θ t)*b (θ t)
  have ha (t : ℝ) : HasDerivAt a (v t) t := by
    exact ((hθ t).sin.const_mul A).congr_deriv (by dsimp [v]; ring)
  have hv (t : ℝ) : HasDerivAt v (-K*a t-2*lam*(a t)^3) t := by
    have hrad' : HasDerivAt (fun t => K+lam*M*(1+(Real.sin (θ t))^2))
        (2*lam*M*Real.sin (θ t)*Real.cos (θ t)*b (θ t)) t := by
      have hh := ((((hθ t).sin.pow 2).const_add 1).const_mul (lam*M)).const_add K
      exact hh.congr_deriv (by ring)
    have hB' : HasDerivAt (fun t => b (θ t)) (lam*M*Real.sin (θ t)*Real.cos (θ t)) t := by
      apply (hrad'.sqrt (ne_of_gt (hrad (θ t)))).congr_deriv
      change _ / (2*b (θ t)) = _
      field_simp [ne_of_gt (hb (θ t))]
    apply (((hθ t).cos.const_mul A).mul hB').congr_deriv
    change A*(-Real.sin (θ t)*b (θ t))*b (θ t)+A*Real.cos (θ t)*(lam*M*Real.sin (θ t)*Real.cos (θ t)) = _
    dsimp [a]
    calc
      _ = -A*Real.sin (θ t)*(b (θ t))^2+A*lam*M*Real.sin (θ t)*(Real.cos (θ t))^2 := by ring
      _ = _ := by
        rw [hb2, ← hA2]
        have hs := Real.sin_sq_add_cos_sq (θ t)
        linear_combination (A^3*lam*Real.sin (θ t))*hs
  have hFried (t : ℝ) : (v t)^2=C-K*(a t)^2-lam*(a t)^4 := by
    have hc2 : (Real.cos (θ t))^2=1-(Real.sin (θ t))^2 := by linarith [Real.sin_sq_add_cos_sq (θ t)]
    change (A*Real.cos (θ t)*b (θ t))^2=C-K*(A*Real.sin (θ t))^2-lam*(A*Real.sin (θ t))^4
    calc
      _ = A^2*(Real.cos (θ t))^2*(b (θ t))^2 := by ring
      _ = M*(1-(Real.sin (θ t))^2)*(K+lam*M*(1+(Real.sin (θ t))^2)) := by rw [hA2,hc2,hb2]
      _ = _ := by rw [hrel,← hA2]; ring
  have ha0 : a 0=0 := by simp [a,hθ0]
  have hv0p : 0<v 0 := by dsimp [v]; rw [hθ0,Real.cos_zero,mul_one]; exact mul_pos hA (hb 0)
  have hv02 : (v 0)^2=C := by simpa [ha0] using hFried 0
  have hv0 : v 0=Real.sqrt C := by
    have hh := Real.sq_sqrt hC.le
    have hp := Real.sqrt_pos.2 hC
    have he : (v 0-Real.sqrt C)*(v 0+Real.sqrt C)=0 := by nlinarith [hv02,hh]
    rcases mul_eq_zero.mp he with h | h
    · linarith
    · linarith
  refine ⟨a,v,M,L,hM,hL,hrel,ha0,hv0,ha,hv,hFried,?_,?_,?_⟩
  · intro t
    simp [a,hθp,Real.sin_add_pi]
  · intro t
    dsimp [a]
    rw [mul_pow,hA2]
    have hh : (Real.sin (θ t))^2≤1 := by nlinarith [Real.sin_sq_add_cos_sq (θ t),sq_nonneg (Real.cos (θ t))]
    nlinarith [mul_nonneg hM.le (sub_nonneg.mpr hh)]
  · intro t ht
    have h1 := hθmono ht.1
    have h2 := hθmono ht.2
    rw [hθ0] at h1
    rw [hθL] at h2
    exact mul_pos hA (Real.sin_pos_of_pos_of_lt_pi h1 h2)

end LemScalar


namespace LemScalar
open MeasureTheory

/-- Differentiation of the common nonsingular phase kernel. -/
theorem blochKernel_deriv (a v : ℝ → ℝ) (S t : ℝ) (hS : 0<S)
    (ha : HasDerivAt a (v t) t) :
    HasDerivAt (fun x => blochKernel (a x) S) (2*S*a t*v t/((a t)^2+S)^2) t := by
  have hd : HasDerivAt (fun x => (a x)^2) (2*a t*v t) t := (ha.pow 2).congr_deriv (by ring)
  have hden : (a t)^2+S≠0 := ne_of_gt (by positivity)
  unfold blochKernel
  apply (hd.div (hd.add_const S) hden).congr_deriv
  field_simp [hden]
  ring

/-- The derivative of the regular logarithmic tensor amplitude at the edge. -/
theorem tensorBlochRate_deriv (a v : ℝ → ℝ) (K lam h S t : ℝ) (hS : 0<S)
    (ha : HasDerivAt a (v t) t) (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t) :
    HasDerivAt (fun x => tensorBlochRate (a x) (v x) h S)
      (tensorBlochRateJet (a t) (v t) K lam h S) t := by
  have hn : HasDerivAt (fun x => h*(a x)^2-a x*v x)
      (2*h*a t*v t-((v t)^2+a t*(-K*a t-2*lam*(a t)^3))) t := by
    exact (((ha.pow 2).const_mul h).sub (ha.mul hv)).congr_deriv (by ring)
  have hd : HasDerivAt (fun x => (a x)^2+S) (2*a t*v t) t := ((ha.pow 2).add_const S).congr_deriv (by ring)
  exact hn.div hd (ne_of_gt (by positivity))

/-- Actual upper-edge second solution: unlike the square-root branch it has no
    singularity at the turning point. -/
theorem tensor_upper_edge_pair (a v : ℝ → ℝ) (C K lam S t : ℝ)
    (hS : 0<S) (hr : C=S*(lam*S-K)) (hF : (v t)^2=C-K*(a t)^2-lam*(a t)^4)
    (hca : Continuous a) (ha : HasDerivAt a (v t) t) (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t) :
    let Z := tensorBlochScale a 0 S
    let Y := tensorBlochY a v 0 S
    let W := tensorBlochW a v K lam 0 S
    let P := blochPrimitive a S
    let z := fun x => Z x*a x+Y x*P x
    let w := fun x => Z x*(v x+tensorBlochRate (a x) (v x) 0 S*a x)+W x*P x+Y x*blochKernel (a x) S
    HasDerivAt z (w t) t ∧ HasDerivAt w (tensorV (a t) lam (K+C/S)*z t) t := by
  dsimp only
  let Z := tensorBlochScale a 0 S
  let Y := tensorBlochY a v 0 S
  let W := tensorBlochW a v K lam 0 S
  let P := blochPrimitive a S
  let m := fun x => tensorBlochRate (a x) (v x) 0 S
  let g := fun x => blochKernel (a x) S
  let V := tensorV (a t) lam (K+C/S)
  have hZ := tensorBlochScale_deriv a v 0 S t hS hca ha
  have hzero : C=S*(lam*S-K-(0:ℝ)^2) := by simpa using hr
  have hY := tensorBloch_jet a v C K lam 0 S t hS hzero hF hca ha hv
  have hP := blochPrimitive_deriv a S t hS hca
  have hm := tensorBlochRate_deriv a v K lam 0 S t hS ha hv
  have hg := blochKernel_deriv a v S t hS ha
  have hz : HasDerivAt (fun x => Z x*a x) (Z t*(v t+m t*a t)) t := (hZ.mul ha).congr_deriv (by dsimp [m]; ring)
  have hfactor : HasDerivAt (fun x => v x+m x*a x)
      (-K*a t-2*lam*(a t)^3+tensorBlochRateJet (a t) (v t) K lam 0 S*a t+m t*v t) t := (hv.add (hm.mul ha)).congr_deriv (by ring)
  have h1 : HasDerivAt (fun x => Z x*(v x+m x*a x))
      (Z t*m t*(v t+m t*a t)+Z t*(-K*a t-2*lam*(a t)^3+tensorBlochRateJet (a t) (v t) K lam 0 S*a t+m t*v t)) t := hZ.mul hfactor
  constructor
  · exact (hz.add (hY.1.mul hP)).congr_deriv (by ring)
  · apply ((h1.add (hY.2.mul hP)).add (hY.1.mul hg)).congr_deriv
    have he : m t*(v t+m t*a t)-K*a t-2*lam*(a t)^3+
      tensorBlochRateJet (a t) (v t) K lam 0 S*a t+m t*v t-V*a t+
      2*tensorBlochWFactor (a t) (v t) K lam 0 S*g t+
      v t*(2*S*a t*v t/((a t)^2+S)^2)=0 := by
      have hd : (a t)^2+S≠0 := ne_of_gt (by positivity)
      have hd' : S+(a t)^2≠0 := ne_of_gt (by positivity)
      have hf0 : (v t)^2-C+K*(a t)^2+lam*(a t)^4=0 := by linarith
      have hr0 : C-S*(lam*S-K)=0 := sub_eq_zero.mpr hr
      calc
        _ = -(a t)*(S+2*(a t)^2)/(S+(a t)^2)^2*((v t)^2-C+K*(a t)^2+lam*(a t)^4)+
          (a t)^5/(S*(S+(a t)^2)^2)*(C-S*(lam*S-K)) := by
            dsimp [m,g,V]
            unfold tensorBlochRateJet tensorBlochWFactor tensorV blochKernel
            unfold tensorBlochRate
            field_simp [hd,hd',ne_of_gt hS]
            ring
        _ = 0 := by rw [hf0,hr0]; ring
    change Z t*m t*(v t+m t*a t)+Z t*(-K*a t-2*lam*(a t)^3+tensorBlochRateJet (a t) (v t) K lam 0 S*a t+m t*v t)+
      (V*Y t*P t+W t*g t)+(W t*g t+Y t*(2*S*a t*v t/((a t)^2+S)^2)) = V*(Z t*a t+Y t*P t)
    have hyt : Y t=Z t*v t := by simp [Y,Z,tensorBlochY]
    have hwt : W t=Z t*tensorBlochWFactor (a t) (v t) K lam 0 S := rfl
    rw [hyt,hwt]
    linear_combination Z t*he

/-- Upper-edge solutions have a nontrivial triangular period update. -/
theorem tensor_upper_edge_period (a v : ℝ → ℝ) (S L t : ℝ) (hS : 0<S)
    (ha : ∀ x, HasDerivAt a (v x) x) (hap : ∀ x, a (x+L) = -a x) :
    let Y := tensorBlochY a v 0 S
    let Z := tensorBlochScale a 0 S
    let P := blochPrimitive a S
    let y := fun x => Z x*a x+Y x*P x
    Y (t+L)= -Y t ∧ y (t+L)= -y t-P L*Y t := by
  dsimp only
  have hca : Continuous a := continuous_iff_continuousAt.2 (fun x => (ha x).continuousAt)
  have hY := tensorBloch_period a v 0 S L t hS ha hap
  simp at hY
  refine ⟨hY,?_⟩
  rw [hY,blochPrimitive_period a S L t hS hca hap,hap t]
  have hZ : tensorBlochScale a 0 S (t+L)=tensorBlochScale a 0 S t := by simp [tensorBlochScale,hap t]
  rw [hZ]
  ring

/-- A triangular update iterates with an exact linear drift. -/
theorem triangular_iterates (y z : ℝ → ℝ) (L b t : ℝ)
    (hy : ∀ x, y (x+L)= -y x) (hz : ∀ x, z (x+L)= -z x-b*y x) :
    ∀ n : ℕ, z (t+(n:ℝ)*L)=(-1:ℝ)^n*(z t+(n:ℝ)*b*y t) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,show t+((n:ℝ)+1)*L=t+(n:ℝ)*L+L by ring,hz,ih,
      bloch_iterates y L (-1) t (fun x => by simpa using hy x) n,pow_succ]
    ring

/-- Holomorphic numerator and denominator give a meromorphic quotient; this is
    the final local analytic implication, not an analytic-ODE existence theorem. -/
theorem crossing_meromorphic_quotient (a q : ℂ → ℂ) (t : ℂ)
    (ha : AnalyticAt ℂ a t) (hq : AnalyticAt ℂ q t) :
    MeromorphicAt (fun z => q z/a z) t := by
  exact hq.meromorphicAt.div ha.meromorphicAt

end LemScalar


namespace LemScalar

/-- Actual tensor determinant at the initial zero; the two Bloch solutions
    are independent for nonzero h. -/
theorem tensorBloch_wronskian_zero (a v : ℝ → ℝ) (C K lam h S : ℝ)
    (hS : 0<S) (ha0 : a 0=0) (hv0 : (v 0)^2=C) :
    tensorBlochY a v h S 0*tensorBlochW a v K lam (-h) S 0-
      tensorBlochW a v K lam h S 0*tensorBlochY a v (-h) S 0= -2*h*C/S := by
  unfold tensorBlochY tensorBlochW tensorBlochScale tensorBlochWFactor tensorBlochRate blochPrimitive
  rw [ha0]
  simp
  calc
    _ = -2*h*(v 0)^2/(Real.sqrt S)^2 := by ring
    _ = _ := by rw [hv0,Real.sq_sqrt hS.le]; ring

/-- An actual exponentially growing tensor solution at every point of the open
    gap, with no assumed spectral transfer or interval comparison. -/
theorem tensor_gap_actual_mode (a v : ℝ → ℝ) (C K lam M T L : ℝ)
    (hC : 0<C) (hl : 0<lam) (hM : 0<M) (hK : 0≤K) (hL : 0<L)
    (hrel : C=M*(K+lam*M)) (hlo : K<T) (hhi : T<K+lam*M)
    (ha0 : a 0=0) (hv0 : (v 0)^2=C)
    (ha : ∀ x, HasDerivAt a (v x) x) (hv : ∀ x, HasDerivAt v (-K*a x-2*lam*(a x)^3) x)
    (hF : ∀ x, (v x)^2=C-K*(a x)^2-lam*(a x)^4)
    (hap : ∀ x, a (x+L)= -a x) (hnz : ∃ t ∈ Set.Icc 0 L, a t≠0) :
    ∃ y w : ℝ → ℝ, ∃ m : ℝ, m< -1 ∧ y 0≠0 ∧
      (∀ t, HasDerivAt y (w t) t) ∧
      (∀ t, HasDerivAt w (tensorV (a t) lam T*y t) t) ∧
      (∀ t, y (t+L)=m*y t) ∧ (∀ n : ℕ, y ((n:ℝ)*L)=m^n*y 0) := by
  obtain ⟨S,h,hS,hh,hr,hT⟩ := bloch_tensor_parameter C K lam M T hC hl hM hrel hlo hhi hK
  have hca : Continuous a := continuous_iff_continuousAt.2 (fun x => (ha x).continuousAt)
  let y := tensorBlochY a v h S
  let w := tensorBlochW a v K lam h S
  let m := -Real.exp (h*blochPrimitive a S L)
  have hm : m< -1 := by
    have hp := blochPrimitive_pos a S L hS hL hca hnz
    have he := Real.one_lt_exp_iff.mpr (mul_pos hh hp)
    dsimp [m]
    linarith
  have hvn : v 0≠0 := by intro hz; rw [hz] at hv0; norm_num at hv0; linarith
  have hy0 : y 0≠0 := by
    have hval : y 0=(Real.sqrt S)⁻¹*v 0 := by simp [y,tensorBlochY,tensorBlochScale,blochPrimitive,ha0]
    rw [hval]
    exact mul_ne_zero (ne_of_gt (inv_pos.mpr (Real.sqrt_pos.2 hS))) hvn
  have hj (t : ℝ) := tensorBloch_jet a v C K lam h S t hS hr (hF t) hca (ha t) (hv t)
  have hp (t : ℝ) : y (t+L)=m*y t := tensorBloch_period a v h S L t hS ha hap
  refine ⟨y,w,m,hm,hy0,fun t => (hj t).1,?_,hp,?_⟩
  · intro t
    rw [hT]
    exact (hj t).2
  · intro n
    simpa using bloch_iterates y L m 0 hp n

/-- Construction of solutions for arbitrary initial data from a certified
    independent global basis of the regular system. -/
theorem allEnergy_basis_initial_data (a f b q1 r1 q2 r2 : ℝ → ℝ) (s q0 r0 : ℝ)
    (hq1 : ∀ x, HasDerivAt q1 (f x*q1 x+(a x)^2*r1 x) x)
    (hr1 : ∀ x, HasDerivAt r1 (-b x*q1 x-f x*r1 x) x)
    (hq2 : ∀ x, HasDerivAt q2 (f x*q2 x+(a x)^2*r2 x) x)
    (hr2 : ∀ x, HasDerivAt r2 (-b x*q2 x-f x*r2 x) x)
    (hd : q1 s*r2 s-r1 s*q2 s≠0) :
    ∃ q r : ℝ → ℝ, q s=q0 ∧ r s=r0 ∧
      (∀ x, HasDerivAt q (f x*q x+(a x)^2*r x) x) ∧
      (∀ x, HasDerivAt r (-b x*q x-f x*r x) x) := by
  let d := q1 s*r2 s-r1 s*q2 s
  let A := (q0*r2 s-r0*q2 s)/d
  let B := (q1 s*r0-r1 s*q0)/d
  let q := fun x => A*q1 x+B*q2 x
  let r := fun x => A*r1 x+B*r2 x
  refine ⟨q,r,?_,?_,?_,?_⟩
  · dsimp [q,A,B]
    field_simp [show d≠0 from hd]
    dsimp [d]
    ring
  · dsimp [r,A,B]
    field_simp [show d≠0 from hd]
    dsimp [d]
    ring
  · intro x
    exact (((hq1 x).const_mul A).add ((hq2 x).const_mul B)).congr_deriv (by dsimp [q,r]; ring)
  · intro x
    exact (((hr1 x).const_mul A).add ((hr2 x).const_mul B)).congr_deriv (by dsimp [q,r]; ring)

/-- Negative energies admit a global nonsingular regular solution for arbitrary
    initial data, constructed from the explicit independent signed-h pair. -/
theorem negative_regular_global_exists (a v : ℝ → ℝ) (C K lam E s q0 r0 : ℝ)
    (hC : 0<C) (hl : 0<lam) (hE : E<0) (ha0 : a 0=0) (hv0 : (v 0)^2=C)
    (ha : ∀ x, HasDerivAt a (v x) x) (hv : ∀ x, HasDerivAt v (-K*a x-2*lam*(a x)^3) x)
    (hF : ∀ x, (v x)^2=C-K*(a x)^2-lam*(a x)^4) :
    ∃ q r : ℝ → ℝ, q s=q0 ∧ r s=r0 ∧
      (∀ x, HasDerivAt q (allEnergyF (a x) (v x) C K E*q x+(a x)^2*r x) x) ∧
      (∀ x, HasDerivAt r (-allEnergyB (a x) (v x) C K lam E*q x-allEnergyF (a x) (v x) C K E*r x) x) := by
  let h := Real.sqrt (-E)
  have hh : 0<h := Real.sqrt_pos.2 (neg_pos.mpr hE)
  have hh2 : h^2= -E := Real.sq_sqrt (neg_nonneg.mpr hE.le)
  have hE' : E= -h^2 := by linarith
  obtain ⟨S,hS,hr⟩ := bloch_parameter_exists C K lam h hC hl
  have hr' : C=S*(lam*S-K-(-h)^2) := by simpa using hr
  have hca : Continuous a := continuous_iff_continuousAt.2 (fun x => (ha x).continuousAt)
  let f := fun x => allEnergyF (a x) (v x) C K E
  let b := fun x => allEnergyB (a x) (v x) C K lam E
  let q1 := scalarBlochQ a v h S
  let r1 := scalarBlochR a v C K lam h S
  let q2 := scalarBlochQ a v (-h) S
  let r2 := scalarBlochR a v C K lam (-h) S
  have h1 (x : ℝ) := scalarBloch_regular_jet a v C K lam h S x (ne_of_gt hC) hS hr (hF x) hca (ha x) (hv x)
  have h2 (x : ℝ) := scalarBloch_regular_jet a v C K lam (-h) S x (ne_of_gt hC) hS hr' (hF x) hca (ha x) (hv x)
  have hq1 (x : ℝ) : HasDerivAt q1 (f x*q1 x+(a x)^2*r1 x) x := by simpa [f,hE'] using (h1 x).1
  have hr1 (x : ℝ) : HasDerivAt r1 (-b x*q1 x-f x*r1 x) x := by simpa [f,b,hE'] using (h1 x).2
  have hq2 (x : ℝ) : HasDerivAt q2 (f x*q2 x+(a x)^2*r2 x) x := by simpa [f,hE',neg_sq] using (h2 x).1
  have hr2 (x : ℝ) : HasDerivAt r2 (-b x*q2 x-f x*r2 x) x := by simpa [f,b,hE',neg_sq] using (h2 x).2
  have hdet := allEnergy_wronskian_constant a f b q1 r1 q2 r2 0 s hq1 hr1 hq2 hr2
  have hdet0 := scalarBloch_wronskian_zero a v C K lam h S (ne_of_gt hC) hS ha0 hv0 hr
  have hd : q1 s*r2 s-r1 s*q2 s≠0 := by
    rw [← hdet]
    change scalarBlochQ a v h S 0*scalarBlochR a v C K lam (-h) S 0-
      scalarBlochR a v C K lam h S 0*scalarBlochQ a v (-h) S 0≠0
    rw [hdet0]
    have hp : 0<C/S+lam*S := by positivity
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hh)) (ne_of_gt hp)
  exact allEnergy_basis_initial_data a f b q1 r1 q2 r2 s q0 r0 hq1 hr1 hq2 hr2 hd

end LemScalar

#print axioms LemScalar.bloch_parameter_exists
#print axioms LemScalar.bloch_tensor_parameter
#print axioms LemScalar.blochKernel_continuous
#print axioms LemScalar.blochPrimitive_deriv
#print axioms LemScalar.blochPrimitive_period
#print axioms LemScalar.blochPrimitive_pos
#print axioms LemScalar.blochPrimitive_strict_decrease
#print axioms LemScalar.bloch_parameter_order
#print axioms LemScalar.negative_exception_unique
#print axioms LemScalar.scalarBlochRFactor_deriv
#print axioms LemScalar.scalarBloch_equations
#print axioms LemScalar.scalarBloch_regular_jet
#print axioms LemScalar.scalarBloch_wronskian_zero
#print axioms LemScalar.scalarBloch_period
#print axioms LemScalar.tensorBlochWFactor_deriv
#print axioms LemScalar.tensorBloch_equation
#print axioms LemScalar.tensorBlochScale_deriv
#print axioms LemScalar.tensorBloch_jet
#print axioms LemScalar.tensorBloch_period
#print axioms LemScalar.tensor_lower_edge_pair
#print axioms LemScalar.bloch_iterates
#print axioms LemScalar.allEnergy_basis_spans
#print axioms LemScalar.clock_global_inverse
#print axioms LemScalar.background_turning_amplitude
#print axioms LemScalar.background_periodic_exists
#print axioms LemScalar.blochKernel_deriv
#print axioms LemScalar.tensorBlochRate_deriv
#print axioms LemScalar.tensor_upper_edge_pair
#print axioms LemScalar.tensor_upper_edge_period
#print axioms LemScalar.triangular_iterates
#print axioms LemScalar.crossing_meromorphic_quotient
#print axioms LemScalar.tensorBloch_wronskian_zero
#print axioms LemScalar.tensor_gap_actual_mode
#print axioms LemScalar.allEnergy_basis_initial_data
#print axioms LemScalar.negative_regular_global_exists


/-! ## F/G4 — analytic closure of the existing A–G proof obligations.
No new spectral model is introduced here. The 152 certified declarations above
are unchanged. All further results refer to a background constructed by
`background_periodic_exists`, not to an additional existence axiom. -/
namespace LemScalar
open MeasureTheory Filter Topology

structure RadiationCycle (C K lam : ℝ) where
  a : ℝ → ℝ
  v : ℝ → ℝ
  M : ℝ
  L : ℝ
  C_pos : 0 < C
  lam_pos : 0 < lam
  M_pos : 0 < M
  L_pos : 0 < L
  turning : C = M*(K+lam*M)
  a_zero : a 0=0
  v_zero : v 0=Real.sqrt C
  da : ∀ t, HasDerivAt a (v t) t
  dv : ∀ t, HasDerivAt v (-K*a t-2*lam*(a t)^3) t
  friedmann : ∀ t, (v t)^2=C-K*(a t)^2-lam*(a t)^4
  anti : ∀ t, a (t+L)= -a t
  bound : ∀ t, (a t)^2≤M
  positive : ∀ t ∈ Set.Ioo 0 L, 0<a t

/-- The cycle data used in the assembled theorems are actually inhabited. -/
theorem radiationCycle_exists (C K lam : ℝ) (hC : 0<C) (hl : 0<lam) :
    Nonempty (RadiationCycle C K lam) := by
  obtain ⟨a,v,M,L,hM,hL,hr,h0,hv,ha,hv',hF,hp,hb,hpos⟩ :=
    background_periodic_exists C K lam hC hl
  exact ⟨⟨a,v,M,L,hC,hl,hM,hL,hr,h0,hv,ha,hv',hF,hp,hb,hpos⟩⟩

theorem cycle_continuous {C K lam : ℝ} (b : RadiationCycle C K lam) : Continuous b.a :=
  continuous_iff_continuousAt.2 (fun t => (b.da t).continuousAt)

theorem cycle_nonzero {C K lam : ℝ} (b : RadiationCycle C K lam) :
    ∃ t ∈ Set.Icc 0 b.L, b.a t≠0 := by
  have ht : b.L/2 ∈ Set.Ioo 0 b.L := ⟨by linarith [b.L_pos],by linarith [b.L_pos]⟩
  exact ⟨b.L/2,⟨ht.1.le,ht.2.le⟩,ne_of_gt (b.positive _ ht)⟩

theorem cycle_velocity_sq_zero {C K lam : ℝ} (b : RadiationCycle C K lam) : (b.v 0)^2=C := by
  rw [b.v_zero, Real.sq_sqrt b.C_pos.le]

noncomputable def squaredPrimitive (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..t, (a x)^2

theorem squaredPrimitive_deriv (a : ℝ → ℝ) (t : ℝ) (ha : Continuous a) :
    HasDerivAt (squaredPrimitive a) ((a t)^2) t := by
  have hc := ha.pow 2
  exact (intervalIntegral.integral_hasStrictDerivAt_right
    (hc.intervalIntegrable (μ := volume) 0 t) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).hasDerivAt

theorem squaredPrimitive_period (a : ℝ → ℝ) (L t : ℝ) (ha : Continuous a)
    (hap : ∀ x, a (x+L)= -a x) :
    squaredPrimitive a (t+L)=squaredPrimitive a t+squaredPrimitive a L := by
  let P := squaredPrimitive a
  have hp (x : ℝ) := squaredPrimitive_deriv a x ha
  have hd (x : ℝ) : HasDerivAt (fun y => P (y+L)-P y) 0 x := by
    apply (((hp (x+L)).comp x ((hasDerivAt_id x).add_const L)).sub (hp x)).congr_deriv
    simp [hap x]
  have hc := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) t 0
  have h0 : P 0=0 := by simp [P,squaredPrimitive]
  change P (t+L)-P t=P (0+L)-P 0 at hc
  rw [zero_add,h0,sub_zero] at hc
  change P (t+L)=P t+P L
  linarith

theorem cycle_squaredPrimitive_pos {C K lam : ℝ} (b : RadiationCycle C K lam) :
    0<squaredPrimitive b.a b.L := by
  unfold squaredPrimitive
  apply intervalIntegral.integral_pos b.L_pos ((cycle_continuous b).pow 2).continuousOn
  · intro x _
    exact sq_nonneg (b.a x)
  · obtain ⟨x,hx,hn⟩ := cycle_nonzero b
    exact ⟨x,hx,sq_pos_of_ne_zero hn⟩

noncomputable def zeroBlochS (K lam M : ℝ) : ℝ := (K+lam*M)/lam
noncomputable def scalarPhasePrimitive (a : ℝ → ℝ) (S t : ℝ) : ℝ :=
  2*blochPrimitive a S t-t

theorem cycle_zeroBlochS {C K lam : ℝ} (b : RadiationCycle C K lam) :
    let S := zeroBlochS K lam b.M
    0<S ∧ C=S*(lam*S-K) ∧ 2*lam*S-K=K+2*lam*b.M ∧ 0<K+2*lam*b.M ∧ C/S=lam*b.M := by
  dsimp only
  have hb : 0<K+lam*b.M := by
    by_contra! hn
    have hh := mul_nonpos_of_nonneg_of_nonpos b.M_pos.le hn
    linarith [b.turning,b.C_pos]
  have hs : 0<zeroBlochS K lam b.M := div_pos hb b.lam_pos
  have hmul : lam*zeroBlochS K lam b.M=K+lam*b.M := by
    unfold zeroBlochS
    field_simp [ne_of_gt b.lam_pos]
  have hrel : C=zeroBlochS K lam b.M*(lam*zeroBlochS K lam b.M-K) := by
    calc
      C=b.M*(K+lam*b.M) := by exact b.turning
      _=zeroBlochS K lam b.M*(lam*zeroBlochS K lam b.M-K) := by
        rw [hmul]
        linear_combination -b.M*hmul
  refine ⟨hs,hrel,by linarith,by nlinarith [mul_pos b.lam_pos b.M_pos],?_⟩
  apply (div_eq_iff (ne_of_gt hs)).2
  calc
    C = b.M*(K+lam*b.M) := b.turning
    _ = lam*b.M*zeroBlochS K lam b.M := by linear_combination -b.M*hmul

theorem scalarPhasePrimitive_deriv (a : ℝ → ℝ) (S t : ℝ) (hS : 0<S) (ha : Continuous a) :
    HasDerivAt (scalarPhasePrimitive a S) (2*blochKernel (a t) S-1) t := by
  exact (((blochPrimitive_deriv a S t hS ha).const_mul 2).sub (hasDerivAt_id t))

/-- Algebraic endpoint identity replacing the sign test on the zeta function. -/
theorem zeroBloch_bridge_jet (a v : ℝ → ℝ) (C K lam S t : ℝ)
    (hS : 0<S) (hr : C=S*(lam*S-K)) (hF : (v t)^2=C-K*(a t)^2-lam*(a t)^4)
    (ha : HasDerivAt a (v t) t) (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t) :
    HasDerivAt (fun x => a x*v x/((a x)^2+S))
      (-lam*(a t)^2-K/2-(2*lam*S-K)/2*(2*blochKernel (a t) S-1)) t := by
  have hn : HasDerivAt (fun x => a x*v x) ((v t)^2+a t*(-K*a t-2*lam*(a t)^3)) t :=
    (ha.mul hv).congr_deriv (by ring)
  have hd : HasDerivAt (fun x => (a x)^2+S) (2*a t*v t) t :=
    ((ha.pow 2).add_const S).congr_deriv (by ring)
  apply (hn.div hd (ne_of_gt (by positivity))).congr_deriv
  have hden : (a t)^2+S≠0 := ne_of_gt (by positivity)
  change (( (v t)^2+a t*(-K*a t-2*lam*(a t)^3))*((a t)^2+S)-a t*v t*(2*a t*v t))/((a t)^2+S)^2 = _
  unfold blochKernel
  field_simp [hden]
  ring_nf
  rw [hF,hr]
  ring

/-- The exact real invariant controlling both negative exception and zero mode. -/
theorem cycle_zeroBloch_bridge {C K lam : ℝ} (b : RadiationCycle C K lam) :
    (K+2*lam*b.M)*scalarPhasePrimitive b.a (zeroBlochS K lam b.M) b.L =
      -(K*b.L+2*lam*squaredPrimitive b.a b.L) := by
  let S := zeroBlochS K lam b.M
  have hs := cycle_zeroBlochS b
  have hS : 0<S := hs.1
  have hr : C=S*(lam*S-K) := hs.2.1
  have hcoeff : 2*lam*S-K=K+2*lam*b.M := hs.2.2.1
  let F := fun x => 2*(b.a x*b.v x/((b.a x)^2+S))+K*x+2*lam*squaredPrimitive b.a x+
    (2*lam*S-K)*scalarPhasePrimitive b.a S x
  have hd (x : ℝ) : HasDerivAt F 0 x := by
    have hj := zeroBloch_bridge_jet b.a b.v C K lam S x hS hr (b.friedmann x) (b.da x) (b.dv x)
    have hi := squaredPrimitive_deriv b.a x (cycle_continuous b)
    have hp := scalarPhasePrimitive_deriv b.a S x hS (cycle_continuous b)
    apply ((((hj.const_mul 2).add ((hasDerivAt_id x).const_mul K)).add (hi.const_mul (2*lam))).add
      (hp.const_mul (2*lam*S-K))).congr_deriv
    ring
  have hc := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) b.L 0
  have hL0 : b.a b.L=0 := by simpa [b.a_zero] using b.anti 0
  change 2*(b.a b.L*b.v b.L/((b.a b.L)^2+S))+K*b.L+2*lam*squaredPrimitive b.a b.L+
    (2*lam*S-K)*scalarPhasePrimitive b.a S b.L =
      2*(b.a 0*b.v 0/((b.a 0)^2+S))+K*0+2*lam*squaredPrimitive b.a 0+
      (2*lam*S-K)*scalarPhasePrimitive b.a S 0 at hc
  have hi0 : squaredPrimitive b.a 0=0 := by simp [squaredPrimitive]
  have hp0 : scalarPhasePrimitive b.a S 0=0 := by simp [scalarPhasePrimitive,blochPrimitive]
  simp [hL0,b.a_zero,hi0,hp0] at hc
  change (K+2*lam*b.M)*scalarPhasePrimitive b.a S b.L = _
  rw [← hcoeff]
  linarith

/-- A positive lower clamp on the parameter gives global continuity of the actual integral. -/
theorem blochPrimitive_clamped_continuous (a : ℝ → ℝ) (S0 L : ℝ) (hS : 0<S0)
    (ha : Continuous a) : Continuous (fun S => blochPrimitive a (max S0 S) L) := by
  unfold blochPrimitive
  refine intervalIntegral.continuous_of_dominated_interval
    (F := fun (parameter : ℝ) (x : ℝ) => blochKernel (a x) (max S0 parameter))
    (bound := fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_
  · intro parameter
    have hp := lt_of_lt_of_le hS (le_max_left S0 parameter)
    exact (blochKernel_continuous a (max S0 parameter) hp ha).aestronglyMeasurable
  · intro parameter
    have hp := lt_of_lt_of_le hS (le_max_left S0 parameter)
    apply Filter.Eventually.of_forall
    intro x _hx
    have hden : 0 < (a x)^2 + max S0 parameter := add_pos_of_nonneg_of_pos (sq_nonneg _) hp
    unfold blochKernel
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) hden.le)]
    apply (div_le_iff₀ hden).2
    linarith
  · exact continuous_const.intervalIntegrable _ _
  · apply Filter.Eventually.of_forall
    intro x _hx
    unfold blochKernel
    exact continuous_const.div (continuous_const.add (continuous_const.max continuous_id))
      (fun parameter => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg (a x)) (lt_of_lt_of_le hS (le_max_left S0 parameter))))

/-- Strict endpoint bound for S at least as large as the squared amplitude. -/
theorem cycle_blochPrimitive_lt_half {C K lam : ℝ} (b : RadiationCycle C K lam) (S : ℝ)
    (hs : b.M≤S) : blochPrimitive b.a S b.L < b.L/2 := by
  have hS : 0<S := lt_of_lt_of_le b.M_pos hs
  have hc := blochKernel_continuous b.a S hS (cycle_continuous b)
  have hh : (∫ x in (0:ℝ)..b.L, blochKernel (b.a x) S) < (∫ _ in (0:ℝ)..b.L, (1:ℝ)/2) := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt b.L_pos hc.continuousOn continuousOn_const
    · intro x _
      unfold blochKernel
      apply (div_le_iff₀ (by positivity : 0<(b.a x)^2+S)).2
      linarith [b.bound x]
    · refine ⟨0,⟨le_rfl,b.L_pos.le⟩,?_⟩
      norm_num [blochKernel,b.a_zero]
  simpa [blochPrimitive,intervalIntegral.integral_const,smul_eq_mul,div_eq_mul_inv] using hh

/-- The negative-energy root is larger than the zero-energy root. -/
theorem negative_root_gt_zero_root (C K lam S0 S h : ℝ)
    (hC : 0<C) (hl : 0<lam) (hS0 : 0<S0) (hS : 0<S) (hh : 0<h)
    (hr0 : C=S0*(lam*S0-K)) (hr : C=S*(lam*S-K-h^2)) : S0<S := by
  have h0 : C/S0=lam*S0-K := (div_eq_iff (ne_of_gt hS0)).2 (by rw [hr0]; ring)
  have h1 : C/S=lam*S-K-h^2 := (div_eq_iff (ne_of_gt hS)).2 (by rw [hr]; ring)
  by_contra! hn
  have hdiv : C/S0≤C/S := (div_le_div_iff₀ hS0 hS).2 (mul_le_mul_of_nonneg_left hn hC.le)
  rw [h0,h1] at hdiv
  nlinarith [mul_nonneg hl.le (sub_nonneg.mpr hn),sq_pos_of_ne_zero (ne_of_gt hh)]

/-- Every S above the zero-energy root comes from a strictly negative energy. -/
theorem negative_root_from_S (C K lam S0 S : ℝ)
    (hC : 0<C) (hl : 0<lam) (hS0 : 0<S0) (hs : S0<S)
    (hr0 : C=S0*(lam*S0-K)) : ∃ h : ℝ, 0<h ∧ C=S*(lam*S-K-h^2) := by
  have hS : 0<S := lt_trans hS0 hs
  have h0 : C/S0=lam*S0-K := (div_eq_iff (ne_of_gt hS0)).2 (by rw [hr0]; ring)
  have hd : C/S<C/S0 := (div_lt_div_iff₀ hS hS0).2 (mul_lt_mul_of_pos_left hs hC)
  have hp : 0<lam*S-K-C/S := by
    rw [h0] at hd
    nlinarith [mul_pos hl (sub_pos.mpr hs)]
  refine ⟨Real.sqrt (lam*S-K-C/S),Real.sqrt_pos.2 hp,?_⟩
  rw [Real.sq_sqrt hp.le]
  have hc : S*(C/S)=C := by field_simp [ne_of_gt hS]
  calc
    C=S*(C/S) := hc.symm
    _=S*(lam*S-K-(lam*S-K-C/S)) := by ring

/-- Existence as well as nonexistence: the criterion concerns an actual root of the period integral. -/
theorem negative_exception_exists_iff {C K lam : ℝ} (b : RadiationCycle C K lam) :
    (∃ h S : ℝ, 0<h ∧ 0<S ∧ C=S*(lam*S-K-h^2) ∧ scalarPhasePrimitive b.a S b.L=0) ↔
      0<scalarPhasePrimitive b.a (zeroBlochS K lam b.M) b.L := by
  let S0 := zeroBlochS K lam b.M
  have hs0 := cycle_zeroBlochS b
  have hS0 : 0<S0 := hs0.1
  have hr0 : C=S0*(lam*S0-K) := hs0.2.1
  have hc := cycle_continuous b
  have hnz := cycle_nonzero b
  constructor
  · rintro ⟨h,S,hh,hS,hr,hj⟩
    have hlt := negative_root_gt_zero_root C K lam S0 S h b.C_pos b.lam_pos hS0 hS hh hr0 hr
    have hp := blochPrimitive_strict_decrease b.a S0 S b.L hS0 hlt b.L_pos hc hnz
    change 2*blochPrimitive b.a S b.L-b.L=0 at hj
    change 0<2*blochPrimitive b.a S0 b.L-b.L
    linarith
  · intro hj0
    change 0<scalarPhasePrimitive b.a S0 b.L at hj0
    let R := max b.M S0+1
    have hR0 : S0<R := by dsimp [R]; linarith [le_max_right b.M S0]
    have hRM : b.M≤R := by dsimp [R]; linarith [le_max_left b.M S0]
    have hjR : scalarPhasePrimitive b.a R b.L<0 := by
      have hh := cycle_blochPrimitive_lt_half b R hRM
      unfold scalarPhasePrimitive
      linarith
    let F := fun S => b.L-2*blochPrimitive b.a (max S0 S) b.L
    have hFc : Continuous F := continuous_const.sub (continuous_const.mul (blochPrimitive_clamped_continuous b.a S0 b.L hS0 hc))
    have hleft : F S0<0 := by
      dsimp [F]
      rw [max_self]
      unfold scalarPhasePrimitive at hj0
      linarith
    have hright : 0<F R := by
      dsimp [F]
      rw [max_eq_right hR0.le]
      unfold scalarPhasePrimitive at hjR
      linarith
    obtain ⟨S,hS,hFS⟩ := intermediate_value_Icc hR0.le hFc.continuousOn (show (0:ℝ) ∈ Set.Icc (F S0) (F R) from ⟨hleft.le,hright.le⟩)
    have hlt : S0<S := by
      rcases eq_or_lt_of_le hS.1 with he | hl
      · rw [← he] at hFS
        linarith
      · exact hl
    obtain ⟨h,hh,hr⟩ := negative_root_from_S C K lam S0 S b.C_pos b.lam_pos hS0 hlt hr0
    refine ⟨h,S,hh,lt_trans hS0 hlt,hr,?_⟩
    dsimp [F] at hFS
    rw [max_eq_right hlt.le] at hFS
    unfold scalarPhasePrimitive
    linarith

/-- The same criterion is a regular real period integral, without zeta hypotheses. -/
theorem negative_exception_real_criterion {C K lam : ℝ} (b : RadiationCycle C K lam) :
    (∃ h S : ℝ, 0<h ∧ 0<S ∧ C=S*(lam*S-K-h^2) ∧ scalarPhasePrimitive b.a S b.L=0) ↔
      K*b.L+2*lam*squaredPrimitive b.a b.L<0 := by
  rw [negative_exception_exists_iff b]
  have he := cycle_zeroBloch_bridge b
  have hp := (cycle_zeroBlochS b).2.2.2.1
  constructor
  · intro h
    have hh := mul_pos hp h
    linarith
  · intro h
    by_contra! hn
    have hh := mul_nonpos_of_nonneg_of_nonpos hp.le hn
    linarith

/-- The exceptional negative parameter is unique whenever it exists. -/
theorem negative_exception_energy_unique {C K lam : ℝ} (b : RadiationCycle C K lam)
    (h1 h2 S1 S2 : ℝ) (hh1 : 0<h1) (hh2 : 0<h2) (hs1 : 0<S1) (hs2 : 0<S2)
    (hr1 : C=S1*(lam*S1-K-h1^2)) (hr2 : C=S2*(lam*S2-K-h2^2))
    (hj1 : scalarPhasePrimitive b.a S1 b.L=0) (hj2 : scalarPhasePrimitive b.a S2 b.L=0) : h1=h2 := by
  rcases lt_trichotomy h1 h2 with hlt | he | hgt
  · have hh := negative_exception_unique b.a C K lam h1 h2 S1 S2 b.L b.C_pos b.lam_pos hs1 hs2 hh1 hlt b.L_pos
      (cycle_continuous b) (cycle_nonzero b) hr1 hr2 hj1
    exact False.elim (by linarith [show 2*blochPrimitive b.a S2 b.L-b.L=0 from hj2])
  · exact he
  · have hh := negative_exception_unique b.a C K lam h2 h1 S2 S1 b.L b.C_pos b.lam_pos hs2 hs1 hh2 hgt b.L_pos
      (cycle_continuous b) (cycle_nonzero b) hr2 hr1 hj2
    exact False.elim (by linarith [show 2*blochPrimitive b.a S1 b.L-b.L=0 from hj1])

/-- No negative exceptional energy for flat and closed cycles. -/
theorem negative_exception_absent_nonnegative_curvature {C K lam : ℝ} (b : RadiationCycle C K lam) (hK : 0≤K) :
    ¬ ∃ h S : ℝ, 0<h ∧ 0<S ∧ C=S*(lam*S-K-h^2) ∧ scalarPhasePrimitive b.a S b.L=0 := by
  intro h
  have hn := (negative_exception_real_criterion b).1 h
  have hp := mul_pos (mul_pos (by norm_num : (0:ℝ)<2) b.lam_pos) (cycle_squaredPrimitive_pos b)
  linarith [mul_nonneg hK b.L_pos.le]

end LemScalar

namespace LemScalar
open MeasureTheory Filter Topology

/-! A single interval-completeness theorem covers scalar and tensor equations.
The derivatives are required only on the given connected open set. -/
/-- The Wronskian is constant on a connected regular interval, not just for global lifts. -/
theorem secondOrder_wronskian_on (V y w z r : ℝ → ℝ) (U : Set ℝ)
    (ho : IsOpen U) (hc : IsPreconnected U) (s t : ℝ) (hs : s ∈ U) (ht : t ∈ U)
    (hy : ∀ x ∈ U, HasDerivAt y (w x) x) (hw : ∀ x ∈ U, HasDerivAt w (V x*y x) x)
    (hz : ∀ x ∈ U, HasDerivAt z (r x) x) (hr : ∀ x ∈ U, HasDerivAt r (V x*z x) x) :
    y s*r s-w s*z s=y t*r t-w t*z t := by
  have h (x : ℝ) (hx : x ∈ U) : HasDerivAt (fun x => y x*r x-w x*z x) 0 x := by
    exact (((hy x hx).mul (hr x hx)).sub ((hw x hx).mul (hz x hx))).congr_deriv (by ring)
  exact ho.is_const_of_deriv_eq_zero hc
    (fun x hx => (h x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (h x hx).deriv) hs ht

/-- All solutions on a regular interval are combinations of any independent basis. -/
theorem secondOrder_basis_on (V y w y1 w1 y2 w2 : ℝ → ℝ) (U : Set ℝ)
    (ho : IsOpen U) (hc : IsPreconnected U) (s : ℝ) (hs : s ∈ U)
    (hy : ∀ x ∈ U, HasDerivAt y (w x) x) (hw : ∀ x ∈ U, HasDerivAt w (V x*y x) x)
    (hy1 : ∀ x ∈ U, HasDerivAt y1 (w1 x) x) (hw1 : ∀ x ∈ U, HasDerivAt w1 (V x*y1 x) x)
    (hy2 : ∀ x ∈ U, HasDerivAt y2 (w2 x) x) (hw2 : ∀ x ∈ U, HasDerivAt w2 (V x*y2 x) x)
    (hdet : y1 s*w2 s-w1 s*y2 s≠0) :
    ∃ A B : ℝ, ∀ t ∈ U, y t=A*y1 t+B*y2 t ∧ w t=A*w1 t+B*w2 t := by
  let d := y1 s*w2 s-w1 s*y2 s
  let A := y s*w2 s-w s*y2 s
  let B := y1 s*w s-w1 s*y s
  refine ⟨A/d,B/d,?_⟩
  intro t ht
  have hd : d=y1 t*w2 t-w1 t*y2 t := secondOrder_wronskian_on V y1 w1 y2 w2 U ho hc s t hs ht hy1 hw1 hy2 hw2
  have hA : A=y t*w2 t-w t*y2 t := secondOrder_wronskian_on V y w y2 w2 U ho hc s t hs ht hy hw hy2 hw2
  have hB : B=y1 t*w t-w1 t*y t := secondOrder_wronskian_on V y1 w1 y w U ho hc s t hs ht hy1 hw1 hy hw
  have hn : d≠0 := hdet
  constructor
  · field_simp [hn]
    rw [hd,hA,hB]
    ring
  · field_simp [hn]
    rw [hd,hA,hB]
    ring

/-- Cauchy uniqueness on an arbitrary regular open interval from an independent basis. -/
theorem secondOrder_zero_unique_on (V y w y1 w1 y2 w2 : ℝ → ℝ) (U : Set ℝ)
    (ho : IsOpen U) (hc : IsPreconnected U) (s : ℝ) (hs : s ∈ U)
    (hy : ∀ x ∈ U, HasDerivAt y (w x) x) (hw : ∀ x ∈ U, HasDerivAt w (V x*y x) x)
    (hy1 : ∀ x ∈ U, HasDerivAt y1 (w1 x) x) (hw1 : ∀ x ∈ U, HasDerivAt w1 (V x*y1 x) x)
    (hy2 : ∀ x ∈ U, HasDerivAt y2 (w2 x) x) (hw2 : ∀ x ∈ U, HasDerivAt w2 (V x*y2 x) x)
    (hdet : y1 s*w2 s-w1 s*y2 s≠0) (hy0 : y s=0) (hw0 : w s=0) :
    ∀ t ∈ U, y t=0 ∧ w t=0 := by
  obtain ⟨A,B,hAB⟩ := secondOrder_basis_on V y w y1 w1 y2 w2 U ho hc s hs hy hw hy1 hw1 hy2 hw2 hdet
  have h1 := (hAB s hs).1
  have h2 := (hAB s hs).2
  rw [hy0] at h1
  rw [hw0] at h2
  have hA : A*(y1 s*w2 s-w1 s*y2 s)=0 := by
    linear_combination -w2 s*h1+y2 s*h2
  have hB : B*(y1 s*w2 s-w1 s*y2 s)=0 := by
    linear_combination w1 s*h1-y1 s*h2
  have ha : A=0 := (mul_eq_zero.mp hA).resolve_right hdet
  have hb : B=0 := (mul_eq_zero.mp hB).resolve_right hdet
  intro t ht
  simpa [ha,hb] using hAB t ht

/-! Zero scalar mode: construct the nonsingular two-dimensional state at E=0,
including the turning point and the crossing. -/
noncomputable def zeroRegularR1 (a C K lam : ℝ) : ℝ :=
  a*(-2*lam-K*(K+lam*a^2)/C)
noncomputable def zeroRegularRpart (a v C K S : ℝ) : ℝ := K*v/C+2*v/(a^2+S)
noncomputable def zeroRegularRpartJet (a v C K lam S : ℝ) : ℝ :=
  K*(-K*a-2*lam*a^3)/C+2*((-K*a-2*lam*a^3)*(a^2+S)-v*(2*a*v))/(a^2+S)^2
noncomputable def zeroRegularQ2 (a v : ℝ → ℝ) (S t : ℝ) : ℝ :=
  a t+v t*scalarPhasePrimitive a S t
noncomputable def zeroRegularR2 (a v : ℝ → ℝ) (C K lam S t : ℝ) : ℝ :=
  zeroRegularRpart (a t) (v t) C K S+zeroRegularR1 (a t) C K lam*scalarPhasePrimitive a S t

theorem zeroRegularRpart_deriv (a v : ℝ → ℝ) (C K lam S t : ℝ) (hS : 0<S)
    (ha : HasDerivAt a (v t) t) (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t) :
    HasDerivAt (fun x => zeroRegularRpart (a x) (v x) C K S)
      (zeroRegularRpartJet (a t) (v t) C K lam S) t := by
  unfold zeroRegularRpart zeroRegularRpartJet
  have hd : HasDerivAt (fun x => (a x)^2+S) (2*a t*v t) t := ((ha.pow 2).add_const S).congr_deriv (by ring)
  have h := ((hv.const_mul K).div_const C).add ((hv.div hd (ne_of_gt (by positivity))).const_mul 2)
  have he : (fun x => K*v x/C+2*(v x/((a x)^2+S))) =
      (fun x => K*v x/C+2*v x/((a x)^2+S)) := by
    funext x
    ring
  change HasDerivAt (fun x => K*v x/C+2*v x/((a x)^2+S)) _ t
  rw [← he]
  apply h.congr_deriv
  ring

set_option maxHeartbeats 3000000 in
/-- The two additional equations for the differentiated h=0 Bloch branch. -/
theorem zeroRegular_part_equations (a v C K lam S : ℝ) (hC : C≠0) (hS : 0<S)
    (hr : C=S*(lam*S-K)) (hF : v^2=C-K*a^2-lam*a^4) :
    v+v*(2*blochKernel a S-1)=allEnergyF a v C K 0*a+a^2*zeroRegularRpart a v C K S ∧
    zeroRegularRpartJet a v C K lam S+zeroRegularR1 a C K lam*(2*blochKernel a S-1)=
      -allEnergyB a v C K lam 0*a-allEnergyF a v C K 0*zeroRegularRpart a v C K S := by
  have hd : a^2+S≠0 := ne_of_gt (by positivity)
  constructor
  · unfold blochKernel allEnergyF zeroRegularRpart
    field_simp [hC,hd]
    ring
  · unfold zeroRegularRpartJet zeroRegularR1 blochKernel allEnergyB allEnergyF zeroRegularRpart
    field_simp [hC,hd]
    ring_nf
    rw [hF,hr]
    ring

/-- The zero-mode basis in the nonsingular regular frame, including E=0. -/
theorem zeroRegular_basis_jet (a v : ℝ → ℝ) (C K lam S t : ℝ)
    (hC : C≠0) (hS : 0<S) (hr : C=S*(lam*S-K))
    (hF : (v t)^2=C-K*(a t)^2-lam*(a t)^4) (hca : Continuous a)
    (ha : HasDerivAt a (v t) t) (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t) :
    let f := allEnergyF (a t) (v t) C K 0
    let B := allEnergyB (a t) (v t) C K lam 0
    let R1 := fun x => zeroRegularR1 (a x) C K lam
    let Q2 := zeroRegularQ2 a v S
    let R2 := zeroRegularR2 a v C K lam S
    HasDerivAt v (f*v t+(a t)^2*R1 t) t ∧
    HasDerivAt R1 (-B*v t-f*R1 t) t ∧
    HasDerivAt Q2 (f*Q2 t+(a t)^2*R2 t) t ∧
    HasDerivAt R2 (-B*Q2 t-f*R2 t) t := by
  dsimp only
  have hzero : C=S*(lam*S-K-(0:ℝ)^2) := by simpa using hr
  have hh := scalarBloch_regular_jet a v C K lam 0 S t hC hS hzero hF hca ha hv
  have hq1 : HasDerivAt v (allEnergyF (a t) (v t) C K 0*v t+(a t)^2*zeroRegularR1 (a t) C K lam) t := by
    have he : scalarBlochQ a v 0 S = v := by
      funext x
      simp [scalarBlochQ]
    rw [he] at hh
    simpa [scalarBlochR,scalarBlochRFactor,zeroRegularR1,sub_eq_add_neg,neg_mul,neg_div] using hh.1
  have hr1 : HasDerivAt (fun x => zeroRegularR1 (a x) C K lam)
      (-allEnergyB (a t) (v t) C K lam 0*v t-allEnergyF (a t) (v t) C K 0*zeroRegularR1 (a t) C K lam) t := by
    have he : scalarBlochR a v C K lam 0 S = (fun x => zeroRegularR1 (a x) C K lam) := by
      funext x
      simp [scalarBlochR,scalarBlochRFactor,zeroRegularR1,sub_eq_add_neg,neg_mul,neg_div]
    rw [he] at hh
    simpa [scalarBlochQ,zeroRegularR1,sub_eq_add_neg,neg_mul,neg_div] using hh.2
  have hJ := scalarPhasePrimitive_deriv a S t hS hca
  have hR := zeroRegularRpart_deriv a v C K lam S t hS ha hv
  have he := zeroRegular_part_equations (a t) (v t) C K lam S hC hS hr hF
  refine ⟨hq1,hr1,?_,?_⟩
  · unfold zeroRegularQ2 zeroRegularR2
    apply (ha.add (hq1.mul hJ)).congr_deriv
    linear_combination he.1
  · unfold zeroRegularQ2 zeroRegularR2
    apply (hR.add (hr1.mul hJ)).congr_deriv
    change zeroRegularRpartJet (a t) (v t) C K lam S+((-allEnergyB (a t) (v t) C K lam 0*v t-allEnergyF (a t) (v t) C K 0*zeroRegularR1 (a t) C K lam)*scalarPhasePrimitive a S t+zeroRegularR1 (a t) C K lam*(2*blochKernel (a t) S-1)) = _
    linear_combination he.2

/-- The two E=0 states have a strictly nonzero determinant at the initial crossing. -/
theorem cycle_zeroRegular_wronskian {C K lam : ℝ} (b : RadiationCycle C K lam) :
    let S := zeroBlochS K lam b.M
    b.v 0*zeroRegularR2 b.a b.v C K lam S 0-
      zeroRegularR1 (b.a 0) C K lam*zeroRegularQ2 b.a b.v S 0=K+2*lam*b.M := by
  dsimp only
  let S := zeroBlochS K lam b.M
  have hs := cycle_zeroBlochS b
  have hratio : C/S=lam*b.M := hs.2.2.2.2
  change b.v 0*zeroRegularR2 b.a b.v C K lam S 0-zeroRegularR1 (b.a 0) C K lam*zeroRegularQ2 b.a b.v S 0=K+2*lam*b.M
  simp [zeroRegularR2,zeroRegularR1,zeroRegularRpart,zeroRegularQ2,scalarPhasePrimitive,blochPrimitive,b.a_zero]
  calc
    _ = K*((b.v 0)^2/C)+2*((b.v 0)^2/S) := by ring
    _ = _ := by rw [cycle_velocity_sq_zero b,div_self (ne_of_gt b.C_pos),hratio]; ring

/-- Every homogeneous regular Cauchy datum is realized by a global solution. -/
theorem zero_regular_global_exists {C K lam : ℝ} (b : RadiationCycle C K lam) (s q0 r0 : ℝ) :
    ∃ q r : ℝ → ℝ, q s=q0 ∧ r s=r0 ∧
      (∀ t, HasDerivAt q (allEnergyF (b.a t) (b.v t) C K 0*q t+(b.a t)^2*r t) t) ∧
      (∀ t, HasDerivAt r (-allEnergyB (b.a t) (b.v t) C K lam 0*q t-allEnergyF (b.a t) (b.v t) C K 0*r t) t) := by
  let S := zeroBlochS K lam b.M
  have hs := cycle_zeroBlochS b
  let f := fun t => allEnergyF (b.a t) (b.v t) C K 0
  let B := fun t => allEnergyB (b.a t) (b.v t) C K lam 0
  let q1 := b.v
  let r1 := fun t => zeroRegularR1 (b.a t) C K lam
  let q2 := zeroRegularQ2 b.a b.v S
  let r2 := zeroRegularR2 b.a b.v C K lam S
  have hj (t : ℝ) := zeroRegular_basis_jet b.a b.v C K lam S t (ne_of_gt b.C_pos) hs.1 hs.2.1
    (b.friedmann t) (cycle_continuous b) (b.da t) (b.dv t)
  have hq1 (t : ℝ) : HasDerivAt q1 (f t*q1 t+(b.a t)^2*r1 t) t := (hj t).1
  have hr1 (t : ℝ) : HasDerivAt r1 (-B t*q1 t-f t*r1 t) t := (hj t).2.1
  have hq2 (t : ℝ) : HasDerivAt q2 (f t*q2 t+(b.a t)^2*r2 t) t := (hj t).2.2.1
  have hr2 (t : ℝ) : HasDerivAt r2 (-B t*q2 t-f t*r2 t) t := (hj t).2.2.2
  have hdet := allEnergy_wronskian_constant b.a f B q1 r1 q2 r2 0 s hq1 hr1 hq2 hr2
  have hd : q1 s*r2 s-r1 s*q2 s≠0 := by
    rw [← hdet]
    change b.v 0*zeroRegularR2 b.a b.v C K lam S 0-zeroRegularR1 (b.a 0) C K lam*zeroRegularQ2 b.a b.v S 0≠0
    rw [cycle_zeroRegular_wronskian b]
    exact ne_of_gt hs.2.2.2.1
  exact allEnergy_basis_initial_data b.a f B q1 r1 q2 r2 s q0 r0 hq1 hr1 hq2 hr2 hd

/-- Real scalar Cauchy data have a global representative at every real energy.
The differential equation is asserted only where the scalar variable is regular. -/
theorem cycle_scalar_global_cauchy {C K lam : ℝ} (b : RadiationCycle C K lam) (E s u0 w0 : ℝ)
    (hreg : b.a s≠0) : ∃ u w : ℝ → ℝ, u s=u0 ∧ w s=w0 ∧
      (∀ t, b.a t≠0 → HasDerivAt u (w t) t ∧ HasDerivAt w (scalarV C lam E (b.a t)*u t) t) := by
  rcases lt_trichotomy E 0 with hneg | hz | hpos
  · obtain ⟨q,r,hq0,hr0,hq,hr⟩ := negative_regular_global_exists b.a b.v C K lam E s (b.a s*u0)
      (allEnergyR (b.a s) (b.v s) (allEnergyF (b.a s) (b.v s) C K E) u0 w0)
      b.C_pos b.lam_pos hneg b.a_zero (cycle_velocity_sq_zero b) b.da b.dv b.friedmann
    refine ⟨fun t => q t/b.a t,fun t => allEnergyW (b.a t) (b.v t) (allEnergyF (b.a t) (b.v t) C K E) (q t) (r t),?_,?_,?_⟩
    · dsimp only
      rw [hq0]
      field_simp [hreg]
    · dsimp only
      rw [hq0,hr0]
      exact (allEnergy_frame_inverse (b.a s) (b.v s) (allEnergyF (b.a s) (b.v s) C K E) u0 w0 0 0 hreg).2.1
    · intro t ht
      exact allEnergy_regular_to_scalar b.a b.v q r C K lam E t (ne_of_gt b.C_pos) ht (b.friedmann t) (b.da t) (b.dv t) (hq t) (hr t)
  · subst E
    obtain ⟨q,r,hq0,hr0,hq,hr⟩ := zero_regular_global_exists b s (b.a s*u0)
      (allEnergyR (b.a s) (b.v s) (allEnergyF (b.a s) (b.v s) C K 0) u0 w0)
    refine ⟨fun t => q t/b.a t,fun t => allEnergyW (b.a t) (b.v t) (allEnergyF (b.a t) (b.v t) C K 0) (q t) (r t),?_,?_,?_⟩
    · dsimp only
      rw [hq0]
      field_simp [hreg]
    · dsimp only
      rw [hq0,hr0]
      unfold allEnergyW allEnergyR
      field_simp [hreg]
      ring
    · intro t ht
      exact allEnergy_regular_to_scalar b.a b.v q r C K lam 0 t (ne_of_gt b.C_pos) ht (b.friedmann t) (b.da t) (b.dv t) (hq t) (hr t)
  · obtain ⟨q,p,hq0,hp0,_,_,hj⟩ := scalar_global_lift_exists b.a b.v C K lam E s u0 w0
      b.C_pos b.lam_pos hpos hreg b.friedmann b.da b.dv
    exact ⟨fun t => q t/b.a t,fun t => scalarW (b.a t) (b.v t) C lam (ampSq (b.a t) (b.v t) E) (q t) (p t),hq0,hp0,hj⟩

/-- Complete scalar solution space on any connected regular open interval. -/
theorem cycle_scalar_interval_complete {C K lam : ℝ} (b : RadiationCycle C K lam) (E : ℝ)
    (U : Set ℝ) (ho : IsOpen U) (hc : IsPreconnected U) (s : ℝ) (hs : s ∈ U)
    (hreg : ∀ t ∈ U, b.a t≠0) :
    ∃ u1 w1 u2 w2 : ℝ → ℝ, u1 s=1 ∧ w1 s=0 ∧ u2 s=0 ∧ w2 s=1 ∧
      (∀ t, b.a t≠0 → HasDerivAt u1 (w1 t) t ∧ HasDerivAt w1 (scalarV C lam E (b.a t)*u1 t) t) ∧
      (∀ t, b.a t≠0 → HasDerivAt u2 (w2 t) t ∧ HasDerivAt w2 (scalarV C lam E (b.a t)*u2 t) t) ∧
      (∀ u w : ℝ → ℝ, (∀ t ∈ U, HasDerivAt u (w t) t ∧ HasDerivAt w (scalarV C lam E (b.a t)*u t) t) →
        ∃ A B : ℝ, ∀ t ∈ U, u t=A*u1 t+B*u2 t ∧ w t=A*w1 t+B*w2 t) := by
  obtain ⟨u1,w1,h10,h11,h1⟩ := cycle_scalar_global_cauchy b E s 1 0 (hreg s hs)
  obtain ⟨u2,w2,h20,h21,h2⟩ := cycle_scalar_global_cauchy b E s 0 1 (hreg s hs)
  refine ⟨u1,w1,u2,w2,h10,h11,h20,h21,h1,h2,?_⟩
  intro u w h
  apply secondOrder_basis_on (fun t => scalarV C lam E (b.a t)) u w u1 w1 u2 w2 U ho hc s hs
    (fun t ht => (h t ht).1) (fun t ht => (h t ht).2)
    (fun t ht => (h1 t (hreg t ht)).1) (fun t ht => (h1 t (hreg t ht)).2)
    (fun t ht => (h2 t (hreg t ht)).1) (fun t ht => (h2 t (hreg t ht)).2)
  norm_num [h10,h11,h20,h21]

end LemScalar

namespace LemScalar
open MeasureTheory Filter Topology

/-! Secular and exponential growth, with quantifiers over actual trajectories. -/
theorem scalarPhasePrimitive_period (a : ℝ → ℝ) (S L t : ℝ) (hS : 0<S) (hca : Continuous a)
    (hap : ∀ x, a (x+L)= -a x) :
    scalarPhasePrimitive a S (t+L)=scalarPhasePrimitive a S t+scalarPhasePrimitive a S L := by
  unfold scalarPhasePrimitive
  rw [blochPrimitive_period a S L t hS hca hap]
  ring

/-- The two global zero-energy states, after division by a, have a triangular period map. -/
theorem zeroRegular_scalar_period {C K lam : ℝ} (b : RadiationCycle C K lam) (t : ℝ) :
    let S := zeroBlochS K lam b.M
    let u := fun x => b.v x/b.a x
    let z := fun x => zeroRegularQ2 b.a b.v S x/b.a x
    u (t+b.L)=u t ∧ z (t+b.L)=z t+scalarPhasePrimitive b.a S b.L*u t := by
  dsimp only
  let S := zeroBlochS K lam b.M
  have hs : 0<S := (cycle_zeroBlochS b).1
  have hvp := background_velocity_flip b.a b.v b.L t b.da b.anti
  have hp := scalarPhasePrimitive_period b.a S b.L t hs (cycle_continuous b) b.anti
  constructor
  · rw [hvp,b.anti t,neg_div_neg_eq]
  · change zeroRegularQ2 b.a b.v S (t+b.L)/b.a (t+b.L)=
      zeroRegularQ2 b.a b.v S t/b.a t+scalarPhasePrimitive b.a S b.L*(b.v t/b.a t)
    unfold zeroRegularQ2
    rw [hvp,b.anti t,hp]
    by_cases ht : b.a t=0
    · simp [ht]
    · field_simp [ht]
      ring

/-- Archimedean unboundedness of a genuine nonconstant affine sequence. -/
theorem affine_sequence_unbounded (x d : ℝ) (hd : d≠0) :
    ∀ B : ℝ, ∃ n : ℕ, B < |x+(n:ℝ)*d| := by
  intro B
  have hp : 0 < |d| := abs_pos.mpr hd
  obtain ⟨n,hn⟩ := exists_nat_gt ((B+|x|)/|d|)
  have hh := (div_lt_iff₀ hp).1 hn
  have hb := abs_add_le (x+(n:ℝ)*d) (-x)
  rw [show x+(n:ℝ)*d + -x=(n:ℝ)*d by ring,abs_neg,abs_mul,abs_of_nonneg (Nat.cast_nonneg n)] at hb
  exact ⟨n,by linarith⟩

/-- A periodic eigenfunction and its companion have the exact unipotent iterates. -/
theorem triangular_plus_iterates (y z : ℝ → ℝ) (L c t : ℝ)
    (hy : ∀ x, y (x+L)=y x) (hz : ∀ x, z (x+L)=z x+c*y x) :
    ∀ n : ℕ, z (t+(n:ℝ)*L)=z t+(n:ℝ)*c*y t := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hh := bloch_iterates y L 1 t (fun x => by simpa using hy x) n
    rw [one_pow,one_mul] at hh
    rw [Nat.cast_succ,show t+((n:ℝ)+1)*L=t+(n:ℝ)*L+L by ring,hz,ih,hh]
    ring

theorem triangular_plus_unbounded (y z : ℝ → ℝ) (L c t : ℝ)
    (hy : ∀ x, y (x+L)=y x) (hz : ∀ x, z (x+L)=z x+c*y x)
    (hc : c≠0) (hyt : y t≠0) : ∀ B : ℝ, ∃ n : ℕ, B < |z (t+(n:ℝ)*L)| := by
  intro B
  obtain ⟨n,hn⟩ := affine_sequence_unbounded (z t) (c*y t) (mul_ne_zero hc hyt) B
  refine ⟨n,?_⟩
  rw [triangular_plus_iterates y z L c t hy hz n]
  simpa [mul_assoc] using hn

theorem triangular_minus_unbounded (y z : ℝ → ℝ) (L c t : ℝ)
    (hy : ∀ x, y (x+L)= -y x) (hz : ∀ x, z (x+L)= -z x-c*y x)
    (hc : c≠0) (hyt : y t≠0) : ∀ B : ℝ, ∃ n : ℕ, B < |z (t+(n:ℝ)*L)| := by
  intro B
  obtain ⟨n,hn⟩ := affine_sequence_unbounded (z t) (c*y t) (mul_ne_zero hc hyt) B
  refine ⟨n,?_⟩
  rw [triangular_iterates y z L c t hy hz n,abs_mul,abs_pow]
  simpa [mul_assoc] using hn

/-- A useful regular phase with nonzero a and nonzero v. -/
theorem cycle_regular_nonzero_velocity {C K lam : ℝ} (b : RadiationCycle C K lam) :
    ∃ t ∈ Set.Ioo 0 b.L, b.a t≠0 ∧ b.v t≠0 := by
  have hv : 0<b.v 0 := by rw [b.v_zero]; exact Real.sqrt_pos.2 b.C_pos
  have hc := (b.dv 0).continuousAt
  have hmem : {x : ℝ | 0<b.v x} ∈ 𝓝 (0:ℝ) := hc.preimage_mem_nhds (Ioi_mem_nhds hv)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.1 hmem
  let t := min (ε/2) (b.L/2)
  have ht0 : 0<t := lt_min (by linarith) (by linarith [b.L_pos])
  have htL : t<b.L := lt_of_le_of_lt (min_le_right _ _) (by linarith [b.L_pos])
  have htε : t<ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have htv : t ∈ Metric.ball (0:ℝ) ε := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht0]
    exact htε
  exact ⟨t,⟨ht0,htL⟩,ne_of_gt (b.positive t ⟨ht0,htL⟩),ne_of_gt (hball htv)⟩

/-- Actual homogeneous scalar secular solution when the exact drift coefficient is nonzero. -/
theorem cycle_zero_scalar_secular {C K lam : ℝ} (b : RadiationCycle C K lam)
    (hJ : K*b.L+2*lam*squaredPrimitive b.a b.L≠0) :
    ∃ u w : ℝ → ℝ, ∃ t ∈ Set.Ioo 0 b.L, b.a t≠0 ∧
      (∀ x, b.a x≠0 → HasDerivAt u (w x) x ∧ HasDerivAt w (scalarV C lam 0 (b.a x)*u x) x) ∧
      (∀ B : ℝ, ∃ n : ℕ, B < |u (t+(n:ℝ)*b.L)|) := by
  let S := zeroBlochS K lam b.M
  have hs := cycle_zeroBlochS b
  let q := zeroRegularQ2 b.a b.v S
  let r := zeroRegularR2 b.a b.v C K lam S
  let y := fun x => b.v x/b.a x
  let u := fun x => q x/b.a x
  let w := fun x => allEnergyW (b.a x) (b.v x) (allEnergyF (b.a x) (b.v x) C K 0) (q x) (r x)
  have hd : scalarPhasePrimitive b.a S b.L≠0 := by
    intro hz
    have he := cycle_zeroBloch_bridge b
    change (K+2*lam*b.M)*scalarPhasePrimitive b.a S b.L = _ at he
    rw [hz,mul_zero] at he
    exact hJ (by linarith)
  obtain ⟨t,ht,ha,hv⟩ := cycle_regular_nonzero_velocity b
  refine ⟨u,w,t,ht,ha,?_,?_⟩
  · intro x hx
    have hh := zeroRegular_basis_jet b.a b.v C K lam S x (ne_of_gt b.C_pos) hs.1 hs.2.1
      (b.friedmann x) (cycle_continuous b) (b.da x) (b.dv x)
    exact allEnergy_regular_to_scalar b.a b.v q r C K lam 0 x (ne_of_gt b.C_pos) hx (b.friedmann x) (b.da x) (b.dv x) hh.2.2.1 hh.2.2.2
  · exact triangular_plus_unbounded y u b.L (scalarPhasePrimitive b.a S b.L) t
      (fun x => (zeroRegular_scalar_period b x).1) (fun x => (zeroRegular_scalar_period b x).2) hd (div_ne_zero hv ha)

/-- A nonzero slope of the period map gives the familiar unbounded geometric sequence. -/
theorem geometric_sequence_unbounded (m x : ℝ) (hm : 1 < |m|) (hx : x≠0) :
    ∀ B : ℝ, ∃ n : ℕ, B < |m^n*x| := by
  intro B
  let r := |m|
  have hr : 1<r := hm
  have hr0 : 0<r := by linarith
  have hx0 : 0 < |x| := abs_pos.mpr hx
  have hp (n : ℕ) : 1+(n:ℝ)*(r-1)≤r^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,pow_succ]
      have hh := mul_le_mul_of_nonneg_right ih hr0.le
      have hnn : 0≤(n:ℝ) := Nat.cast_nonneg n
      nlinarith [mul_nonneg hnn (sq_nonneg (r-1))]
  obtain ⟨n,hn⟩ := exists_nat_gt ((B/|x|)/(r-1))
  have hn' := (div_lt_iff₀ (sub_pos.mpr hr)).1 hn
  have hB := (div_lt_iff₀ hx0).1 hn'
  have hh := mul_le_mul_of_nonneg_right (hp n) hx0.le
  refine ⟨n,?_⟩
  rw [abs_mul,abs_pow]
  change B < r^n * |x|
  nlinarith

/-! Actual tensor band-edge bases, their determinants, and their growth. -/
def IsTensorSolution (a : ℝ → ℝ) (lam T : ℝ) (y w : ℝ → ℝ) : Prop :=
  (∀ t, HasDerivAt y (w t) t) ∧ (∀ t, HasDerivAt w (tensorV (a t) lam T*y t) t)
def UniformlyBoundedReal (y : ℝ → ℝ) : Prop := ∃ B : ℝ, ∀ t, |y t|≤B

noncomputable def upperTensorY (a v : ℝ → ℝ) (S t : ℝ) : ℝ := tensorBlochY a v 0 S t
noncomputable def upperTensorW (a v : ℝ → ℝ) (K lam S t : ℝ) : ℝ := tensorBlochW a v K lam 0 S t
noncomputable def upperTensorZ (a v : ℝ → ℝ) (S t : ℝ) : ℝ :=
  tensorBlochScale a 0 S t*a t+upperTensorY a v S t*blochPrimitive a S t
noncomputable def upperTensorZJet (a v : ℝ → ℝ) (K lam S t : ℝ) : ℝ :=
  tensorBlochScale a 0 S t*(v t+tensorBlochRate (a t) (v t) 0 S*a t)+
  upperTensorW a v K lam S t*blochPrimitive a S t+upperTensorY a v S t*blochKernel (a t) S

/-- Both upper-edge trajectories solve the actual tensor equation. -/
theorem cycle_tensor_upper_basis {C K lam : ℝ} (b : RadiationCycle C K lam) :
    let S := zeroBlochS K lam b.M
    IsTensorSolution b.a lam (K+lam*b.M) (upperTensorY b.a b.v S) (upperTensorW b.a b.v K lam S) ∧
    IsTensorSolution b.a lam (K+lam*b.M) (upperTensorZ b.a b.v S) (upperTensorZJet b.a b.v K lam S) := by
  dsimp only
  let S := zeroBlochS K lam b.M
  have hs := cycle_zeroBlochS b
  have hr : C=S*(lam*S-K) := hs.2.1
  have hratio : C/S=lam*b.M := hs.2.2.2.2
  have hzero : C=S*(lam*S-K-(0:ℝ)^2) := by simpa using hr
  have h1 (x : ℝ) := tensorBloch_jet b.a b.v C K lam 0 S x hs.1 hzero (b.friedmann x) (cycle_continuous b) (b.da x) (b.dv x)
  have h2 (x : ℝ) := tensor_upper_edge_pair b.a b.v C K lam S x hs.1 hr (b.friedmann x) (cycle_continuous b) (b.da x) (b.dv x)
  change IsTensorSolution b.a lam (K+lam*b.M) (upperTensorY b.a b.v S) (upperTensorW b.a b.v K lam S) ∧
    IsTensorSolution b.a lam (K+lam*b.M) (upperTensorZ b.a b.v S) (upperTensorZJet b.a b.v K lam S)
  rw [← hratio]
  exact ⟨⟨fun x => (h1 x).1,fun x => (h1 x).2⟩,⟨fun x => (h2 x).1,fun x => (h2 x).2⟩⟩

/-- Nonzero initial determinant of the upper-edge basis. -/
theorem cycle_tensor_upper_wronskian {C K lam : ℝ} (b : RadiationCycle C K lam) :
    let S := zeroBlochS K lam b.M
    upperTensorY b.a b.v S 0*upperTensorZJet b.a b.v K lam S 0-
      upperTensorW b.a b.v K lam S 0*upperTensorZ b.a b.v S 0=C/S := by
  dsimp only
  let S := zeroBlochS K lam b.M
  have hS : 0<S := (cycle_zeroBlochS b).1
  change upperTensorY b.a b.v S 0*upperTensorZJet b.a b.v K lam S 0-
      upperTensorW b.a b.v K lam S 0*upperTensorZ b.a b.v S 0=C/S
  simp [upperTensorY,upperTensorW,upperTensorZ,upperTensorZJet,tensorBlochY,tensorBlochW,
    tensorBlochScale,tensorBlochRate,blochPrimitive,blochKernel,b.a_zero]
  calc
    _ = (b.v 0)^2/(Real.sqrt S)^2 := by ring
    _ = _ := by rw [cycle_velocity_sq_zero b,Real.sq_sqrt hS.le]

/-- At the upper edge, the companion is unbounded along a discrete set of times. -/
theorem cycle_tensor_upper_unbounded {C K lam : ℝ} (b : RadiationCycle C K lam) :
    ∃ y w : ℝ → ℝ, IsTensorSolution b.a lam (K+lam*b.M) y w ∧
      (∀ B : ℝ, ∃ n : ℕ, B < |y ((n:ℝ)*b.L)|) := by
  let S := zeroBlochS K lam b.M
  have hs := cycle_zeroBlochS b
  let Y := upperTensorY b.a b.v S
  let Z := upperTensorZ b.a b.v S
  have hy0 : Y 0≠0 := by
    have hh : Y 0=(Real.sqrt S)⁻¹*b.v 0 := by
      simp [Y,upperTensorY,tensorBlochY,tensorBlochScale,blochPrimitive,b.a_zero]
    rw [hh,b.v_zero]
    exact mul_ne_zero (ne_of_gt (inv_pos.mpr (Real.sqrt_pos.2 hs.1))) (ne_of_gt (Real.sqrt_pos.2 b.C_pos))
  have hP := blochPrimitive_pos b.a S b.L hs.1 b.L_pos (cycle_continuous b) (cycle_nonzero b)
  have hperiod (t : ℝ) := tensor_upper_edge_period b.a b.v S b.L t hs.1 b.da b.anti
  refine ⟨Z,upperTensorZJet b.a b.v K lam S,(cycle_tensor_upper_basis b).2,?_⟩
  intro B
  obtain ⟨n,hn⟩ := triangular_minus_unbounded Y Z b.L (blochPrimitive b.a S b.L) 0
    (fun t => (hperiod t).1) (fun t => (hperiod t).2) (ne_of_gt hP) hy0 B
  exact ⟨n,by simpa using hn⟩

/-- Every upper-edge solution is a combination of the two explicitly constructed modes. -/
theorem cycle_tensor_upper_all_linear {C K lam : ℝ} (b : RadiationCycle C K lam) (y w : ℝ → ℝ)
    (hy : IsTensorSolution b.a lam (K+lam*b.M) y w) :
    let S := zeroBlochS K lam b.M
    let Y := upperTensorY b.a b.v S
    let Z := upperTensorZ b.a b.v S
    ∃ A B : ℝ, ∀ t : ℝ, ∀ n : ℕ,
      y (t+(n:ℝ)*b.L)=(-1:ℝ)^n*(A*Y t+B*(Z t+(n:ℝ)*blochPrimitive b.a S b.L*Y t)) := by
  dsimp only
  let S := zeroBlochS K lam b.M
  let Y := upperTensorY b.a b.v S
  let W := upperTensorW b.a b.v K lam S
  let Z := upperTensorZ b.a b.v S
  let R := upperTensorZJet b.a b.v K lam S
  have hs := cycle_zeroBlochS b
  have hb := cycle_tensor_upper_basis b
  have hY : IsTensorSolution b.a lam (K+lam*b.M) Y W := hb.1
  have hZ : IsTensorSolution b.a lam (K+lam*b.M) Z R := hb.2
  have hd : Y 0*R 0-W 0*Z 0≠0 := by
    change upperTensorY b.a b.v S 0*upperTensorZJet b.a b.v K lam S 0-
      upperTensorW b.a b.v K lam S 0*upperTensorZ b.a b.v S 0≠0
    rw [cycle_tensor_upper_wronskian b]
    exact div_ne_zero (ne_of_gt b.C_pos) (ne_of_gt hs.1)
  obtain ⟨A,B,hAB⟩ := secondOrder_basis_on (fun t => tensorV (b.a t) lam (K+lam*b.M)) y w Y W Z R
    Set.univ isOpen_univ isPreconnected_univ 0 (Set.mem_univ _)
    (fun t _ => hy.1 t) (fun t _ => hy.2 t) (fun t _ => hY.1 t) (fun t _ => hY.2 t)
    (fun t _ => hZ.1 t) (fun t _ => hZ.2 t) hd
  have hp (t : ℝ) := tensor_upper_edge_period b.a b.v S b.L t hs.1 b.da b.anti
  refine ⟨A,B,?_⟩
  intro t n
  rw [(hAB _ (Set.mem_univ _)).1]
  have hyi := bloch_iterates Y b.L (-1) t (fun x => by
    change tensorBlochY b.a b.v 0 S (x+b.L) = (-1:ℝ)*tensorBlochY b.a b.v 0 S x
    rw [neg_one_mul]
    exact (hp x).1) n
  have hzi := triangular_iterates Y Z b.L (blochPrimitive b.a S b.L) t (fun x => (hp x).1) (fun x => (hp x).2) n
  change A*Y (t+(n:ℝ)*b.L)+B*Z (t+(n:ℝ)*b.L)=(-1:ℝ)^n*(A*Y t+B*(Z t+(n:ℝ)*blochPrimitive b.a S b.L*Y t))
  rw [hyi,hzi]
  ring

noncomputable def lowerTensorZ (a v : ℝ → ℝ) (lam t : ℝ) : ℝ := v t+lam*a t*squaredPrimitive a t
noncomputable def lowerTensorZJet (a v : ℝ → ℝ) (K lam t : ℝ) : ℝ :=
  -K*a t-2*lam*(a t)^3+lam*(v t*squaredPrimitive a t+a t*(a t)^2)

theorem cycle_tensor_lower_basis {C K lam : ℝ} (b : RadiationCycle C K lam) :
    IsTensorSolution b.a lam K b.a b.v ∧ IsTensorSolution b.a lam K (lowerTensorZ b.a b.v lam) (lowerTensorZJet b.a b.v K lam) := by
  constructor
  · exact ⟨b.da,fun t => (tensor_lower_edge_solution b.a b.v K lam t (b.da t) (b.dv t)).2⟩
  · have hj (t : ℝ) := tensor_lower_edge_pair b.a b.v (squaredPrimitive b.a) K lam t (b.da t) (b.dv t)
        (squaredPrimitive_deriv b.a t (cycle_continuous b))
    exact ⟨fun t => (hj t).1,fun t => (hj t).2⟩

theorem cycle_tensor_lower_wronskian {C K lam : ℝ} (b : RadiationCycle C K lam) :
    b.a 0*lowerTensorZJet b.a b.v K lam 0-b.v 0*lowerTensorZ b.a b.v lam 0= -C := by
  simp only [lowerTensorZ,lowerTensorZJet,b.a_zero,zero_mul,mul_zero,add_zero,zero_sub]
  nlinarith [cycle_velocity_sq_zero b]

theorem cycle_tensor_lower_period {C K lam : ℝ} (b : RadiationCycle C K lam) (t : ℝ) :
    lowerTensorZ b.a b.v lam (t+b.L)= -lowerTensorZ b.a b.v lam t-lam*squaredPrimitive b.a b.L*b.a t := by
  unfold lowerTensorZ
  rw [background_velocity_flip b.a b.v b.L t b.da b.anti,b.anti t,squaredPrimitive_period b.a b.L t (cycle_continuous b) b.anti]
  ring

theorem cycle_tensor_lower_unbounded {C K lam : ℝ} (b : RadiationCycle C K lam) :
    ∃ y w : ℝ → ℝ, ∃ t ∈ Set.Ioo 0 b.L, IsTensorSolution b.a lam K y w ∧
      (∀ B : ℝ, ∃ n : ℕ, B < |y (t+(n:ℝ)*b.L)|) := by
  have ht : b.L/2 ∈ Set.Ioo 0 b.L := ⟨by linarith [b.L_pos],by linarith [b.L_pos]⟩
  have hc : 0<lam*squaredPrimitive b.a b.L := mul_pos b.lam_pos (cycle_squaredPrimitive_pos b)
  refine ⟨lowerTensorZ b.a b.v lam,lowerTensorZJet b.a b.v K lam,b.L/2,ht,(cycle_tensor_lower_basis b).2,?_⟩
  exact triangular_minus_unbounded b.a (lowerTensorZ b.a b.v lam) b.L (lam*squaredPrimitive b.a b.L) (b.L/2)
    b.anti (cycle_tensor_lower_period b) (ne_of_gt hc) (ne_of_gt (b.positive _ ht))

/-- The open gap contains an actual unbounded mode, with an exponential multiplier. -/
theorem cycle_tensor_gap_unbounded {C K lam : ℝ} (b : RadiationCycle C K lam) (T : ℝ)
    (hK : 0≤K) (hlo : K<T) (hhi : T<K+lam*b.M) :
    ∃ y w : ℝ → ℝ, ∃ m : ℝ, m< -1 ∧ IsTensorSolution b.a lam T y w ∧
      y 0≠0 ∧ (∀ t, y (t+b.L)=m*y t) ∧ (∀ B : ℝ, ∃ n : ℕ, B < |y ((n:ℝ)*b.L)|) := by
  obtain ⟨y,w,m,hm,h0,hy,hw,hp,hi⟩ := tensor_gap_actual_mode b.a b.v C K lam b.M T b.L
    b.C_pos b.lam_pos b.M_pos hK b.L_pos b.turning hlo hhi b.a_zero (cycle_velocity_sq_zero b)
    b.da b.dv b.friedmann b.anti (cycle_nonzero b)
  have hm' : 1 < |m| := by rw [abs_of_neg (by linarith : m<0)]; linarith
  refine ⟨y,w,m,hm,⟨hy,hw⟩,h0,hp,?_⟩
  intro B
  obtain ⟨n,hn⟩ := geometric_sequence_unbounded m (y 0) hm' h0 B
  exact ⟨n,by rw [hi n]; exact hn⟩

/-- Above the gap, the existing invariant gives a true uniform bound. -/
theorem cycle_tensor_above_bounded {C K lam : ℝ} (b : RadiationCycle C K lam) (T : ℝ)
    (hK : 0≤K) (hT : K+lam*b.M<T) (y w : ℝ → ℝ) (hy : IsTensorSolution b.a lam T y w) :
    UniformlyBoundedReal y := by
  let A := Real.sqrt b.M
  have hA : 0<A := Real.sqrt_pos.2 b.M_pos
  have hA2 : A^2=b.M := Real.sq_sqrt b.M_pos.le
  have hC : C=K*A^2+lam*A^4 := by
    rw [show A^4=(A^2)^2 by ring,hA2]
    calc
      C = b.M*(K+lam*b.M) := b.turning
      _ = _ := by ring
  have ht : K+lam*A^2<T := by simpa [hA2] using hT
  have hbound (x : ℝ) : (b.a x)^2≤A^2 := by rw [hA2]; exact b.bound x
  let D := fun x => tensorD (b.a x) K lam T
  let d := fun x => tensorD1 (b.a x) (b.v x) lam
  let p := fun x => D x*w x-d x*y x/2
  let N := tensorN C K lam T
  let R := regularEnergy N (D 0) (y 0) (p 0)*(T-K)/N
  have hb (t : ℝ) : (y t)^2≤R := tensor_global_bound b.a b.v y w C K lam T A 0 t b.lam_pos hA hC hK ht hbound b.friedmann b.da b.dv hy.1 hy.2
  have hr : 0≤R := le_trans (sq_nonneg (y 0)) (hb 0)
  refine ⟨Real.sqrt R,?_⟩
  intro t
  have hR2 := Real.sq_sqrt hr
  have hR0 := Real.sqrt_nonneg R
  by_contra! hn
  have hp := mul_pos (sub_pos.mpr hn) (show 0 < |y t|+Real.sqrt R by linarith)
  nlinarith [sq_abs (y t),hb t]

/-- Assembled closed-universe physical threshold: every n>=3 mode is uniformly bounded
if and only if lam*M<8. Equality is a secular instability, not exponential growth. -/
theorem cycle_closed_tensor_bounded_iff {C lam : ℝ} (b : RadiationCycle C 1 lam) :
    (∀ n : ℕ, 3≤n → ∀ y w : ℝ → ℝ, IsTensorSolution b.a lam ((n:ℝ)^2) y w → UniformlyBoundedReal y) ↔
      lam*b.M<8 := by
  constructor
  · intro h
    by_contra! hn
    rcases eq_or_lt_of_le hn with he | hgt
    · obtain ⟨y,w,hy,hu⟩ := cycle_tensor_upper_unbounded b
      have hT : (3:ℝ)^2=1+lam*b.M := by linarith
      have hy' : IsTensorSolution b.a lam ((3:ℝ)^2) y w := by rw [hT]; exact hy
      obtain ⟨B,hB⟩ := h 3 (by norm_num) y w hy'
      obtain ⟨n,hn⟩ := hu B
      exact (not_lt_of_ge (hB _)) hn
    · have hhi : (3:ℝ)^2<1+lam*b.M := by linarith
      obtain ⟨y,w,m,_,hy,_,_,hu⟩ := cycle_tensor_gap_unbounded b ((3:ℝ)^2) (by norm_num) (by norm_num) hhi
      obtain ⟨B,hB⟩ := h 3 (by norm_num) y w hy
      obtain ⟨n,hn⟩ := hu B
      exact (not_lt_of_ge (hB _)) hn
  · intro h n hn y w hy
    have hn' : (3:ℝ)≤(n:ℝ) := by exact_mod_cast hn
    have hs : (3:ℝ)^2≤(n:ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hn') (by linarith : 0≤(n:ℝ)+3)]
    exact cycle_tensor_above_bounded b ((n:ℝ)^2) (by norm_num) (by linarith) y w hy

end LemScalar

namespace LemScalar
open Filter Topology

/-! Complex analytic germs.  Construct the primitives and inverse explicitly from
Mathlib's complex analysis, rather than assume a holomorphic extension. -/

theorem complex_local_primitive (g : ℂ → ℂ) (z : ℂ) (hg : AnalyticAt ℂ g z) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F z ∧ F z=0 ∧ ∀ᶠ w in 𝓝 z, HasDerivAt F (g w) w := by
  have hd : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ g w :=
    (Complex.analyticAt_iff_eventually_differentiableAt).1 hg
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.1 hd
  have hdiff : DifferentiableOn ℂ g (Metric.ball z ε) := fun w hw => (hball hw).differentiableWithinAt
  obtain ⟨F,hF⟩ := hdiff.isExactOn_ball
  have hFa : AnalyticAt ℂ F z := (Complex.analyticAt_iff_eventually_differentiableAt).2 (by
    filter_upwards [Metric.ball_mem_nhds z hε] with w hw
    exact (hF w hw).differentiableAt)
  refine ⟨fun w => F w-F z,hFa.sub analyticAt_const,sub_self _,?_⟩
  filter_upwards [Metric.ball_mem_nhds z hε] with w hw
  exact (hF w hw).sub_const (F z)

/-- The actual local analytic inverse, with both inverse identities. -/
theorem complex_local_inverse (F : ℂ → ℂ) (z : ℂ) (hF : AnalyticAt ℂ F z) (hd : deriv F z≠0) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A (F z) ∧ A (F z)=z ∧
      (∀ᶠ x in 𝓝 z, A (F x)=x) ∧ (∀ᶠ w in 𝓝 (F z), F (A w)=w) := by
  have hs : HasStrictDerivAt F (deriv F z) z := by
    exact (show ContDiffAt ℂ 1 F z from hF.contDiffAt).hasStrictDerivAt hF.differentiableAt.hasDerivAt (by norm_num)
  let e := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (deriv F z) hd)
  have hf : HasStrictFDerivAt F (e : ℂ →L[ℂ] ℂ) z := by
    exact hs.hasStrictFDerivAt
  let H := hf.toOpenPartialHomeomorph F
  have hz : z ∈ H.source := hf.mem_toOpenPartialHomeomorph_source
  have hH : (H : ℂ → ℂ) = F := by rfl
  have hFa : AnalyticAt ℂ (H : ℂ → ℂ) z := by rw [hH]; exact hF
  have hder : fderiv ℂ (H : ℂ → ℂ) z = (e : ℂ →L[ℂ] ℂ) := by rw [hH]; exact hf.hasFDerivAt.fderiv
  have hA : AnalyticAt ℂ (H.symm : ℂ → ℂ) (F z) := by
    have hh : AnalyticAt ℂ (H.symm : ℂ → ℂ) (H z) := by
      exact H.analyticAt_symm' hz hFa hder
    simpa only [hH] using hh
  let A : ℂ → ℂ := H.symm
  have hl : ∀ᶠ x in 𝓝 z, A (F x) = x := hf.eventually_left_inverse
  have hr : ∀ᶠ w in 𝓝 (F z), F (A w) = w := hf.eventually_right_inverse
  have hAt : A (F z) = z := H.left_inv hz
  exact ⟨A, hA, hAt, hl, hr⟩

/-- A square root germ with a prescribed nonzero initial value. -/
theorem complex_local_square_root (g : ℂ → ℂ) (z r : ℂ) (hg : AnalyticAt ℂ g z)
    (hr : r≠0) (hval : r^2=g z) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R z ∧ R z=r ∧ (∀ᶠ w in 𝓝 z, (R w)^2=g w) := by
  let F := fun w : ℂ => w^2
  have hFa : AnalyticAt ℂ F r := analyticAt_id.pow 2
  have hFd : HasDerivAt F (2*r) r := ((hasDerivAt_id r).pow 2).congr_deriv (by simp)
  have hn : deriv F r≠0 := by rw [hFd.deriv]; exact mul_ne_zero (by norm_num) hr
  obtain ⟨A,hA,hA0,_,hR⟩ := complex_local_inverse F r hFa hn
  have he : F r=g z := hval
  rw [he] at hA hA0 hR
  refine ⟨fun w => A (g w),hA.comp hg,hA0,?_⟩
  exact hg.continuousAt.tendsto.eventually hR

/-- Transfer equality of germs to equality of germs at every nearby point. -/
theorem complex_eventually_local_eq (f g : ℂ → ℂ) (z : ℂ) (h : f =ᶠ[𝓝 z] g) :
    ∀ᶠ w in 𝓝 z, f =ᶠ[𝓝 w] g := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.1 h
  filter_upwards [Metric.ball_mem_nhds z hε] with w hw
  filter_upwards [Metric.isOpen_ball.mem_nhds hw] with x hx
  exact hball hx

/-- Differentiate a square-root identity in a whole neighbourhood, not only at its centre. -/
theorem complex_square_root_jet (R g d : ℂ → ℂ) (z : ℂ) (hR : AnalyticAt ℂ R z) (hr : R z≠0)
    (hs : (fun w => (R w)^2) =ᶠ[𝓝 z] g) (hd : ∀ᶠ w in 𝓝 z, HasDerivAt g (d w) w) :
    ∀ᶠ w in 𝓝 z, HasDerivAt R (d w/(2*R w)) w := by
  have hRd := (Complex.analyticAt_iff_eventually_differentiableAt).1 hR
  have hn : ∀ᶠ w in 𝓝 z, R w≠0 := hR.continuousAt.eventually_ne hr
  filter_upwards [hRd,hn,complex_eventually_local_eq (fun w => (R w)^2) g z hs,hd] with w hw hn' he hd'
  have hD : HasDerivAt R (deriv R w) w := hw.hasDerivAt
  have hpow : HasDerivAt (fun x => (R x)^2) (2*R w*deriv R w) w := (hD.pow 2).congr_deriv (by simp)
  have hpow' := hpow.congr_of_eventuallyEq he.symm
  have hEq : 2*R w*deriv R w=d w := hpow'.unique hd'
  apply hD.congr_deriv
  apply (eq_div_iff (mul_ne_zero (by norm_num) hn')).2
  calc
    deriv R w*(2*R w)=2*R w*deriv R w := by ring
    _=d w := hEq

/-- Construct a complex analytic Friedmann crossing from C=v0², with no assumed
analytic extension of a real background. The origin is a simple zero. -/
theorem complex_background_crossing (C K lam v0 : ℂ) (hv0 : v0≠0) (hC : v0^2=C) :
    ∃ A V : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ AnalyticAt ℂ V 0 ∧ A 0=0 ∧ V 0=v0 ∧
      (∀ᶠ z in 𝓝 (0:ℂ), HasDerivAt A (V z) z ∧
        HasDerivAt V (-K*A z-2*lam*(A z)^3) z ∧ (V z)^2=C-K*(A z)^2-lam*(A z)^4) := by
  let g := fun w : ℂ => C-K*w^2-lam*w^4
  have hg : AnalyticAt ℂ g 0 := (analyticAt_const.sub (analyticAt_const.mul (analyticAt_id.pow 2))).sub (analyticAt_const.mul (analyticAt_id.pow 4))
  have hval : v0^2=g 0 := by simpa [g] using hC
  obtain ⟨R,hR,hR0,hRs⟩ := complex_local_square_root g 0 v0 hg hv0 hval
  have hRn : R 0≠0 := by rw [hR0]; exact hv0
  have hRi : AnalyticAt ℂ (fun w => (R w)⁻¹) 0 := hR.inv hRn
  obtain ⟨F,hFa,hF0,hF'⟩ := complex_local_primitive (fun w => (R w)⁻¹) 0 hRi
  have hF00 := Filter.Eventually.self_of_nhds hF'
  have hd : deriv F 0≠0 := by rw [hF00.deriv]; exact inv_ne_zero hRn
  obtain ⟨A,hA,hA0,_,hAr⟩ := complex_local_inverse F 0 hFa hd
  rw [hF0] at hA hA0 hAr
  let V := fun z => R (A z)
  have hRa : AnalyticAt ℂ R (A 0) := by rwa [hA0]
  have hVa : AnalyticAt ℂ V 0 := hRa.comp hA
  have hA' := (Complex.analyticAt_iff_eventually_differentiableAt).1 hA
  have hAt : Tendsto A (𝓝 (0:ℂ)) (𝓝 (0:ℂ)) := by simpa [hA0] using hA.continuousAt.tendsto
  have hFn : ∀ᶠ z in 𝓝 (0:ℂ), HasDerivAt F (V z)⁻¹ (A z) := hAt.eventually hF'
  have hV0 : V 0=v0 := by simp [V,hA0,hR0]
  have hVn : ∀ᶠ z in 𝓝 (0:ℂ), V z≠0 := hVa.continuousAt.eventually_ne (by rw [hV0]; exact hv0)
  have hAe : (fun z => F (A z)) =ᶠ[𝓝 (0:ℂ)] id := hAr
  have hAder : ∀ᶠ z in 𝓝 (0:ℂ), HasDerivAt A (V z) z := by
    filter_upwards [hA',hFn,hVn,complex_eventually_local_eq (fun z => F (A z)) id 0 hAe] with z hz hf hn he
    have ha := hz.hasDerivAt
    have hcomp := hf.comp z ha
    have hi := hcomp.congr_of_eventuallyEq he.symm
    have heq := hi.unique (hasDerivAt_id z)
    apply ha.congr_deriv
    calc
      deriv A z=V z*((V z)⁻¹*deriv A z) := by rw [← mul_assoc,mul_inv_cancel₀ hn,one_mul]
      _=V z := by rw [heq,mul_one]
  have hRder : ∀ᶠ w in 𝓝 (0:ℂ), HasDerivAt R ((-2*K*w-4*lam*w^3)/(2*R w)) w := by
    apply complex_square_root_jet R g (fun w => -2*K*w-4*lam*w^3) 0 hR hRn hRs
    filter_upwards [] with w
    have h := (((hasDerivAt_const w C).sub (((hasDerivAt_id w).pow 2).const_mul K)).sub (((hasDerivAt_id w).pow 4).const_mul lam))
    exact h.congr_deriv (by norm_num; ring)
  have hRe : ∀ᶠ z in 𝓝 (0:ℂ), HasDerivAt R ((-2*K*A z-4*lam*(A z)^3)/(2*V z)) (A z) := hAt.eventually hRder
  have hFried : ∀ᶠ z in 𝓝 (0:ℂ), (V z)^2=C-K*(A z)^2-lam*(A z)^4 := hAt.eventually hRs
  refine ⟨A,V,hA,hVa,hA0,hV0,?_⟩
  filter_upwards [hAder,hRe,hVn,hFried] with z ha hv hn hf
  refine ⟨ha,?_,hf⟩
  apply (hv.comp z ha).congr_deriv
  field_simp [hn]
  ring

/-- Phase functions for the normalized complex regular system, including N=0. -/
theorem complex_normalized_linear_germ (tau g : ℂ → ℂ) (N nu x0 y0 : ℂ)
    (ht : AnalyticAt ℂ tau 0) (ht0 : tau 0=0) (hnu : nu^2=N)
    (hd : ∀ᶠ z in 𝓝 (0:ℂ), HasDerivAt tau (g z) z) :
    ∃ X Y : ℂ → ℂ, AnalyticAt ℂ X 0 ∧ AnalyticAt ℂ Y 0 ∧ X 0=x0 ∧ Y 0=y0 ∧
      (∀ᶠ z in 𝓝 (0:ℂ), HasDerivAt X (g z*Y z) z ∧ HasDerivAt Y (-N*g z*X z) z) := by
  by_cases hn : nu=0
  · have hN : N=0 := by simpa [hn] using hnu.symm
    let X := fun z => x0+y0*tau z
    let Y := fun _ : ℂ => y0
    have hX : AnalyticAt ℂ X 0 := analyticAt_const.add (analyticAt_const.mul ht)
    refine ⟨X,Y,hX,analyticAt_const,by simp [X,ht0],rfl,?_⟩
    filter_upwards [hd] with z hz
    exact ⟨((hz.const_mul y0).const_add x0).congr_deriv (by simp [Y,mul_comm]),by simpa [Y,hN] using hasDerivAt_const z y0⟩
  · let c := fun z => Complex.cos (nu*tau z)
    let s := fun z => Complex.sin (nu*tau z)
    let X := fun z => x0*c z+(y0/nu)*s z
    let Y := fun z => y0*c z-nu*x0*s z
    have hc : AnalyticAt ℂ c 0 := Complex.analyticAt_cos.comp (analyticAt_const.mul ht)
    have hs : AnalyticAt ℂ s 0 := Complex.analyticAt_sin.comp (analyticAt_const.mul ht)
    have hX : AnalyticAt ℂ X 0 := (analyticAt_const.mul hc).add (analyticAt_const.mul hs)
    have hY : AnalyticAt ℂ Y 0 := (analyticAt_const.mul hc).sub (analyticAt_const.mul hs)
    refine ⟨X,Y,hX,hY,by simp [X,c,s,ht0],by simp [Y,c,s,ht0],?_⟩
    filter_upwards [hd] with z hz
    have harg := hz.const_mul nu
    have hcd : HasDerivAt c (-s z*(nu*g z)) z := by
      simpa only [c,s,Function.comp_def] using (Complex.hasDerivAt_cos (nu*tau z)).comp z harg
    have hsd : HasDerivAt s (c z*(nu*g z)) z := by
      simpa only [c,s,Function.comp_def] using (Complex.hasDerivAt_sin (nu*tau z)).comp z harg
    constructor
    · apply ((hcd.const_mul x0).add (hsd.const_mul (y0/nu))).congr_deriv
      dsimp [Y]
      field_simp [hn]
      ring
    · apply ((hcd.const_mul y0).sub (hsd.const_mul (nu*x0))).congr_deriv
      dsimp [X]
      rw [← hnu]
      field_simp [hn]
      ring

/-- Complex amplitude-phase construction through a simple zero, for arbitrary
regular initial data and either sign of the real energy (also complex energies). -/
theorem complex_regular_crossing_exists (C K lam E v0 q0 p0 : ℂ)
    (hv0 : v0≠0) (hC : v0^2=C) :
    ∃ A V q p : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ AnalyticAt ℂ V 0 ∧ AnalyticAt ℂ q 0 ∧ AnalyticAt ℂ p 0 ∧
      A 0=0 ∧ V 0=v0 ∧ q 0=q0 ∧ p 0=p0 ∧ MeromorphicAt (fun z => q z/A z) 0 ∧
      (∀ᶠ z in 𝓝 (0:ℂ),
        let D := (V z)^2+E*(A z)^2
        let d := 2*A z*V z*(E-K-2*lam*(A z)^2)
        HasDerivAt A (V z) z ∧ HasDerivAt V (-K*A z-2*lam*(A z)^3) z ∧
        (V z)^2=C-K*(A z)^2-lam*(A z)^4 ∧ D≠0 ∧
        HasDerivAt q (d/(2*D)*q z+(A z)^2/D*p z) z ∧
        HasDerivAt p (d/(2*D)*p z-E*((E-K)^2+4*C*lam)*(A z)^2/D*q z) z) := by
  obtain ⟨nu,hnu⟩ := IsAlgClosed.exists_pow_nat_eq (E*((E-K)^2+4*C*lam)) (n := 2) (by norm_num)
  obtain ⟨A,V,hA,hV,hA0,hV0,hbg⟩ := complex_background_crossing C K lam v0 hv0 hC
  let D := fun z => (V z)^2+E*(A z)^2
  let d := fun z => 2*A z*V z*(E-K-2*lam*(A z)^2)
  have hDa : AnalyticAt ℂ D 0 := (hV.pow 2).add (analyticAt_const.mul (hA.pow 2))
  have hD0 : v0^2=D 0 := by simp [D,hA0,hV0]
  obtain ⟨R,hR,hR0,hRs⟩ := complex_local_square_root D 0 v0 hDa hv0 hD0
  have hRn : R 0≠0 := by rw [hR0]; exact hv0
  have hDn : D 0≠0 := by rw [← hD0]; exact pow_ne_zero _ hv0
  let g := fun z => (A z)^2/D z
  have hg : AnalyticAt ℂ g 0 := (hA.pow 2).div hDa hDn
  obtain ⟨tau,ht,ht0,ht'⟩ := complex_local_primitive g 0 hg
  obtain ⟨X,Y,hX,hY,hX0,hY0,hXY⟩ := complex_normalized_linear_germ tau g (nu^2) nu (q0/v0) (p0/v0) ht ht0 rfl ht'
  let q := fun z => R z*X z
  let p := fun z => R z*Y z
  have hqa : AnalyticAt ℂ q 0 := hR.mul hX
  have hpa : AnalyticAt ℂ p 0 := hR.mul hY
  have hq0 : q 0=q0 := by dsimp [q]; rw [hR0,hX0]; field_simp [hv0]
  have hp0 : p 0=p0 := by dsimp [p]; rw [hR0,hY0]; field_simp [hv0]
  have hD' : ∀ᶠ z in 𝓝 (0:ℂ), HasDerivAt D (d z) z := by
    filter_upwards [hbg] with z hz
    exact (((hz.2.1.pow 2).add ((hz.1.pow 2).const_mul E))).congr_deriv (by dsimp [d]; norm_num; ring)
  have hR' := complex_square_root_jet R D d 0 hR hRn hRs hD'
  have hRne : ∀ᶠ z in 𝓝 (0:ℂ), R z≠0 := hR.continuousAt.eventually_ne hRn
  have hDne : ∀ᶠ z in 𝓝 (0:ℂ), D z≠0 := hDa.continuousAt.eventually_ne hDn
  refine ⟨A,V,q,p,hA,hV,hqa,hpa,hA0,hV0,hq0,hp0,crossing_meromorphic_quotient A q 0 hA hqa,?_⟩
  filter_upwards [hbg,hRs,hR',hRne,hDne,hXY] with z hb hrs hr' hrn hdn hxy
  dsimp only
  refine ⟨hb.1,hb.2.1,hb.2.2,hdn,?_,?_⟩
  -- Explicit changes avoid associativity-dependent definitional equality.
  · change HasDerivAt q (d z/(2*D z)*q z+g z*p z) z
    apply (hr'.mul hxy.1).congr_deriv
    dsimp [q,p]
    rw [← hrs]
    field_simp [hrn]
  · change HasDerivAt p (d z/(2*D z)*p z-E*((E-K)^2+4*C*lam)*(A z)^2/D z*q z) z
    rw [← hnu]
    apply (hr'.mul hxy.2).congr_deriv
    dsimp only [q,p,g]
    rw [← hrs]
    field_simp [hrn]; ring

end LemScalar

namespace LemScalar
open Filter Topology

/-! Algebraic identities are valid over the complex field as well. -/
noncomputable def complexAmpSq (a v E : ℂ) : ℂ := v^2 + E*a^2
noncomputable def complexPhaseSq (C K lam E : ℂ) : ℂ := E*((E-K)^2+4*C*lam)
noncomputable def complexAmpJet (a v E K lam : ℂ) : ℂ :=
  2*a*v*(E-K-2*lam*a^2)
noncomputable def complexScalarV (C lam E a : ℂ) : ℂ := 2*C/a^2-2*lam*a^2-E
noncomputable def complexScalarW (a v C lam D q p : ℂ) : ℂ :=
  (a^3*p-v*(C+lam*a^4)*q)/(a^2*D)

theorem complex_ampSq_deriv (a v : ℂ → ℂ) (E K lam t : ℂ)
    (ha : HasDerivAt a (v t) t)
    (hv : HasDerivAt v (-K*a t-2*lam*a t^3) t) :
    HasDerivAt (fun s => complexAmpSq (a s) (v s) E)
      (complexAmpJet (a t) (v t) E K lam) t := by
  unfold complexAmpSq complexAmpJet
  exact ((hv.pow 2).add ((ha.pow 2).const_mul E)).congr_deriv (by ring)

theorem complex_regular_frame_u (a v C K lam E q p : ℂ) (ha : a ≠ 0)
    (hD : complexAmpSq a v E ≠ 0) (hF : v^2 = C-K*a^2-lam*a^4) :
    ((complexAmpJet a v E K lam/(2*complexAmpSq a v E)*q+a^2/complexAmpSq a v E*p)*a-q*v)/a^2
      = complexScalarW a v C lam (complexAmpSq a v E) q p := by
  have hC : C = v^2+K*a^2+lam*a^4 := by linear_combination -hF
  unfold complexScalarW
  field_simp [ha, hD]
  rw [hC]
  unfold complexAmpSq complexAmpJet
  ring

set_option maxHeartbeats 3000000 in
theorem complex_regular_frame_w (a v C K lam E q p : ℂ) (ha : a ≠ 0)
    (hD : complexAmpSq a v E ≠ 0) (hF : v^2 = C-K*a^2-lam*a^4) :
    let D := complexAmpSq a v E
    let d := complexAmpJet a v E K lam
    let N := complexPhaseSq C K lam E
    let Q := d/(2*D)*q+a^2/D*p
    let P := d/(2*D)*p-N*a^2/D*q
    (((3*a^2*v)*p+a^3*P-(((-K*a-2*lam*a^3)*(C+lam*a^4)+v*(4*lam*a^3*v))*q+v*(C+lam*a^4)*Q))*(a^2*D)
       -(a^3*p-v*(C+lam*a^4)*q)*(2*a*v*D+a^2*d))/(a^2*D)^2
      = complexScalarV C lam E a*(q/a) := by
  dsimp only
  have hC : C = v^2+K*a^2+lam*a^4 := by linear_combination -hF
  unfold complexScalarV
  field_simp [ha, hD]
  rw [hC]
  unfold complexAmpSq complexAmpJet complexPhaseSq
  ring

theorem complex_regular_to_scalar (a v q p : ℂ → ℂ) (C K lam E t : ℂ)
    (ha0 : a t ≠ 0) (hD : complexAmpSq (a t) (v t) E ≠ 0)
    (hF : (v t)^2 = C-K*(a t)^2-lam*(a t)^4)
    (ha : HasDerivAt a (v t) t)
    (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t)
    (hq : HasDerivAt q (complexAmpJet (a t) (v t) E K lam/(2*complexAmpSq (a t) (v t) E)*q t
       +(a t)^2/complexAmpSq (a t) (v t) E*p t) t)
    (hp : HasDerivAt p (complexAmpJet (a t) (v t) E K lam/(2*complexAmpSq (a t) (v t) E)*p t
       -complexPhaseSq C K lam E*(a t)^2/complexAmpSq (a t) (v t) E*q t) t) :
    HasDerivAt (fun s => q s/a s) (complexScalarW (a t) (v t) C lam (complexAmpSq (a t) (v t) E) (q t) (p t)) t ∧
    HasDerivAt (fun s => complexScalarW (a s) (v s) C lam (complexAmpSq (a s) (v s) E) (q s) (p s))
      (complexScalarV C lam E (a t)*(q t/a t)) t := by
  have hd := complex_ampSq_deriv a v E K lam t ha hv
  have hb : HasDerivAt (fun s => C+lam*(a s)^4) (4*lam*(a t)^3*v t) t :=
    ((hasDerivAt_const t C).add ((ha.pow 4).const_mul lam)).congr_deriv (by ring)
  have hn := ((ha.pow 3).mul hp).sub ((hv.mul hb).mul hq)
  have ht := (ha.pow 2).mul hd
  constructor
  · exact (hq.div ha ha0).congr_deriv (complex_regular_frame_u (a t) (v t) C K lam E (q t) (p t) ha0 hD hF)
  · unfold complexScalarW
    apply (hn.div ht (mul_ne_zero (pow_ne_zero 2 ha0) hD)).congr_deriv
    have hh := complex_regular_frame_w (a t) (v t) C K lam E (q t) (p t) ha0 hD hF
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply] at *
    convert hh using 1; ring

/-- Unconditional local meromorphic scalar solution at every crossing. All complex
initial states and all complex spectral parameters are covered. -/
theorem complex_meromorphic_scalar_crossing (C K lam E v0 q0 p0 : ℂ)
    (hv0 : v0≠0) (hC : v0^2=C) :
    ∃ A V q p : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ AnalyticAt ℂ V 0 ∧ AnalyticAt ℂ q 0 ∧ AnalyticAt ℂ p 0 ∧
      A 0=0 ∧ V 0=v0 ∧ q 0=q0 ∧ p 0=p0 ∧ HasDerivAt A v0 0 ∧ MeromorphicAt (fun z => q z/A z) 0 ∧
      (∀ᶠ z in 𝓝 (0:ℂ), z≠0 → A z≠0 ∧
        HasDerivAt (fun w => q w/A w) (complexScalarW (A z) (V z) C lam (complexAmpSq (A z) (V z) E) (q z) (p z)) z ∧
        HasDerivAt (fun w => complexScalarW (A w) (V w) C lam (complexAmpSq (A w) (V w) E) (q w) (p w))
          (complexScalarV C lam E (A z)*(q z/A z)) z) := by
  obtain ⟨A,V,q,p,hA,hV,hq,hp,hA0,hV0,hq0,hp0,hm,hj⟩ := complex_regular_crossing_exists C K lam E v0 q0 p0 hv0 hC
  have h0 := Filter.Eventually.self_of_nhds hj
  dsimp only at h0
  have hAd : HasDerivAt A v0 0 := by simpa [hV0] using h0.1
  have hn : deriv A 0≠0 := by rw [hAd.deriv]; exact hv0
  obtain ⟨F,_,_,hleft,_⟩ := complex_local_inverse A 0 hA hn
  have hleft0 := Filter.Eventually.self_of_nhds hleft
  refine ⟨A,V,q,p,hA,hV,hq,hp,hA0,hV0,hq0,hp0,hAd,hm,?_⟩
  filter_upwards [hj,hleft] with z hz hl hz0
  have haz : A z≠0 := by
    intro he
    rw [he,← hA0,hleft0] at hl
    exact hz0 hl.symm
  refine ⟨haz,?_⟩
  exact complex_regular_to_scalar A V q p C K lam E z haz hz.2.2.2.1 hz.2.2.1 hz.1 hz.2.1 hz.2.2.2.2.1 hz.2.2.2.2.2

end LemScalar

namespace LemScalar
open Filter Topology

/-! Identify the constructed complex germ with the original real trajectory.
Use local ODE uniqueness on the actual joint background and state. -/
noncomputable def crossingVectorField (C K lam E : ℂ) (x : ℂ × ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ × ℂ :=
  let a := x.1
  let v := x.2.1
  let q := x.2.2.1
  let p := x.2.2.2
  let D := complexAmpSq a v E
  let d := complexAmpJet a v E K lam
  let N := complexPhaseSq C K lam E
  (v,-K*a-2*lam*a^3,d/(2*D)*q+a^2/D*p,d/(2*D)*p-N*a^2/D*q)

theorem crossingVectorField_contDiffAt (C K lam E : ℂ) (x : ℂ × ℂ × ℂ × ℂ)
    (hd : complexAmpSq x.1 x.2.1 E≠0) : ContDiffAt ℝ 1 (crossingVectorField C K lam E) x := by
  have hd' : x.2.1^2+E*x.1^2≠0 := hd
  have hd'' : 2*(x.2.1^2+E*x.1^2)≠0 := mul_ne_zero (by norm_num) hd'
  unfold crossingVectorField complexAmpSq complexAmpJet complexPhaseSq
  dsimp only
  apply ContDiffAt.restrict_scalars ℝ (𝕜' := ℂ)
  fun_prop (disch := assumption)

/-- Local uniqueness in a neighbourhood of the actual initial state, not global Lipschitzness. -/
theorem crossingVectorField_real_unique (C K lam E : ℂ) (f g : ℝ → ℂ × ℂ × ℂ × ℂ)
    (he : f 0=g 0) (hd : complexAmpSq (f 0).1 (f 0).2.1 E≠0)
    (hf : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt f (crossingVectorField C K lam E (f t)) t)
    (hg : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt g (crossingVectorField C K lam E (g t)) t) :
    f =ᶠ[𝓝 (0:ℝ)] g := by
  obtain ⟨B,U,hU,hLip⟩ := (crossingVectorField_contDiffAt C K lam E (f 0) hd).exists_lipschitzOnWith
  have hf0 := Filter.Eventually.self_of_nhds hf
  have hg0 := Filter.Eventually.self_of_nhds hg
  have hfm : ∀ᶠ t in 𝓝 (0:ℝ), f t ∈ U := hf0.continuousAt.preimage_mem_nhds hU
  have hUg : U∈𝓝 (g 0) := by rwa [← he]
  have hgm : ∀ᶠ t in 𝓝 (0:ℝ), g t ∈ U := hg0.continuousAt.preimage_mem_nhds hUg
  exact ODE_solution_unique_of_eventually (v := fun _ => crossingVectorField C K lam E) (s := fun _ => U)
    (Filter.Eventually.of_forall (fun _ => hLip)) (hf.and hfm) (hg.and hgm) he

/-- The complex trajectory is an extension of any real amplitude-frame trajectory
with the same crossing data. The data are the same real state, not an analytic hypothesis. -/
theorem complex_crossing_matches_real (a v q p : ℝ → ℝ) (C K lam E : ℝ)
    (ha0 : a 0=0) (hv0 : v 0≠0) (hC : (v 0)^2=C)
    (hreal : ∀ᶠ t in 𝓝 (0:ℝ),
      let D := ampSq (a t) (v t) E
      let d := ampJet (a t) (v t) E K lam
      HasDerivAt a (v t) t ∧ HasDerivAt v (-K*a t-2*lam*(a t)^3) t ∧
      HasDerivAt q (d/(2*D)*q t+(a t)^2/D*p t) t ∧
      HasDerivAt p (d/(2*D)*p t-phaseSq C K lam E*(a t)^2/D*q t) t) :
    ∃ A V Q P : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ AnalyticAt ℂ V 0 ∧ AnalyticAt ℂ Q 0 ∧ AnalyticAt ℂ P 0 ∧
      MeromorphicAt (fun z => Q z/A z) 0 ∧
      (∀ᶠ (t : ℝ) in 𝓝 (0:ℝ), A (t:ℂ)=(a t:ℂ) ∧ V (t:ℂ)=(v t:ℂ) ∧ Q (t:ℂ)=(q t:ℂ) ∧ P (t:ℂ)=(p t:ℂ)) := by
  have hv0' : (v 0:ℂ)≠0 := by exact_mod_cast hv0
  have hC' : (v 0:ℂ)^2=(C:ℂ) := by exact_mod_cast hC
  obtain ⟨A,V,Q,P,hA,hV,hQ,hP,hA0,hV0,hQ0,hP0,hm,hcomplex⟩ :=
    complex_regular_crossing_exists (C:ℂ) (K:ℂ) (lam:ℂ) (E:ℂ) (v 0:ℂ) (q 0:ℂ) (p 0:ℂ) hv0' hC'
  let f := fun t : ℝ => (A (t:ℂ),V (t:ℂ),Q (t:ℂ),P (t:ℂ))
  let g := fun t : ℝ => ((a t:ℂ),(v t:ℂ),(q t:ℂ),(p t:ℂ))
  have hf : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt f (crossingVectorField (C:ℂ) (K:ℂ) (lam:ℂ) (E:ℂ) (f t)) t := by
    have hco : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝 0) (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.continuousAt (x := (0:ℝ))).tendsto
    filter_upwards [hco.eventually hcomplex] with t ht
    dsimp only at ht
    exact (ht.1.comp_ofReal).prodMk ((ht.2.1.comp_ofReal).prodMk ((ht.2.2.2.2.1.comp_ofReal).prodMk (ht.2.2.2.2.2.comp_ofReal)))
  have hg : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt g (crossingVectorField (C:ℂ) (K:ℂ) (lam:ℂ) (E:ℂ) (g t)) t := by
    filter_upwards [hreal] with t ht
    dsimp only at ht
    have hj := (ht.1.ofReal_comp).prodMk ((ht.2.1.ofReal_comp).prodMk ((ht.2.2.1.ofReal_comp).prodMk (ht.2.2.2.ofReal_comp)))
    simpa [g,crossingVectorField,ampSq,ampJet,phaseSq,complexAmpSq,complexAmpJet,complexPhaseSq] using hj
  have he : f 0=g 0 := by simp [f,g,hA0,hV0,hQ0,hP0,ha0]
  have hn : complexAmpSq (f 0).1 (f 0).2.1 (E:ℂ)≠0 := by
    simpa [f,complexAmpSq,hA0,hV0] using pow_ne_zero 2 hv0'
  have hh := crossingVectorField_real_unique (C:ℂ) (K:ℂ) (lam:ℂ) (E:ℂ) f g he hn hf hg
  refine ⟨A,V,Q,P,hA,hV,hQ,hP,hm,?_⟩
  filter_upwards [hh] with t ht
  exact ⟨congrArg Prod.fst ht,congrArg (fun x => x.2.1) ht,congrArg (fun x => x.2.2.1) ht,congrArg (fun x => x.2.2.2) ht⟩

end LemScalar

namespace LemScalar
open Filter Topology

/-- At every real energy the two regular frames are related by a nonsingular shear
at a crossing; no global positivity of D is needed here. -/
theorem amplitude_allEnergy_shear (a v C K lam E : ℝ) (hC : C≠0)
    (hF : v^2=C-K*a^2-lam*a^4) :
    let D := ampSq a v E
    let d := ampJet a v E K lam
    let f := allEnergyF a v C K E
    D*f-d/2=a^2*allEnergyL a v C K lam E := by
  dsimp only
  unfold ampSq ampJet allEnergyF allEnergyL
  field_simp [hC]
  rw [hF]
  ring

/-- A nontrivial negative exponent gives an actual unbounded scalar trajectory
at regular phases, not just a matrix eigenvalue. -/
theorem cycle_scalar_negative_growth {C K lam : ℝ} (b : RadiationCycle C K lam) (h S : ℝ)
    (hS : 0 < S) (hr : C=S*(lam*S-K-h^2)) (hg : 0 < h*scalarPhasePrimitive b.a S b.L) :
    ∃ u w : ℝ → ℝ, ∃ t ∈ Set.Ioo 0 b.L, ∃ m : ℝ, (1 < m) ∧ b.a t ≠ 0 ∧
      (∀ x, b.a x≠0 → HasDerivAt u (w x) x ∧ HasDerivAt w (scalarV C lam (-h^2) (b.a x)*u x) x) ∧
      (∀ x, u (x+b.L)=m*u x) ∧ (∀ B : ℝ, ∃ n : ℕ, B < |u (t+(n:ℝ)*b.L)|) := by
  let q := scalarBlochQ b.a b.v h S
  let r := scalarBlochR b.a b.v C K lam h S
  let u := fun x => q x/b.a x
  let w := fun x => allEnergyW (b.a x) (b.v x) (allEnergyF (b.a x) (b.v x) C K (-h^2)) (q x) (r x)
  let m := Real.exp (h*scalarPhasePrimitive b.a S b.L)
  have hm : 1 < m := Real.one_lt_exp_iff.mpr hg
  have hp : ∀ x, u (x+b.L)=m*u x := fun x => scalarBloch_period b.a b.v h S b.L x hS b.da b.anti
  have hv : 0 < b.v 0+h*b.a 0 := by rw [b.a_zero,b.v_zero]; simpa using Real.sqrt_pos.2 b.C_pos
  have hc : ContinuousAt (fun x => b.v x+h*b.a x) 0 := (b.dv 0).continuousAt.add (continuousAt_const.mul (b.da 0).continuousAt)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.1 (hc.preimage_mem_nhds (Ioi_mem_nhds hv))
  let t := min (ε/2) (b.L/2)
  have ht0 : 0 < t := lt_min (by linarith) (by linarith [b.L_pos])
  have htL : t < b.L := lt_of_le_of_lt (min_le_right _ _) (by linarith [b.L_pos])
  have htε : t < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have ht : t∈Set.Ioo 0 b.L := ⟨ht0,htL⟩
  have ht' : t∈Metric.ball (0:ℝ) ε := by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht0]; exact htε
  have hvt : 0 < b.v t+h*b.a t := hball ht'
  have hat : b.a t≠0 := ne_of_gt (b.positive t ht)
  have hut : u t≠0 := by
    change scalarBlochQ b.a b.v h S t/b.a t≠0
    apply div_ne_zero _ hat
    unfold scalarBlochQ
    exact mul_ne_zero (ne_of_gt (Real.exp_pos _)) (ne_of_gt hvt)
  refine ⟨u,w,t,ht,m,hm,hat,?_,hp,?_⟩
  · intro x hx
    have hj := scalarBloch_regular_jet b.a b.v C K lam h S x (ne_of_gt b.C_pos) hS hr (b.friedmann x) (cycle_continuous b) (b.da x) (b.dv x)
    exact allEnergy_regular_to_scalar b.a b.v q r C K lam (-h^2) x (ne_of_gt b.C_pos) hx (b.friedmann x) (b.da x) (b.dv x) hj.1 hj.2
  · intro B
    have hm' : 1 < |m| := by rw [abs_of_pos (by linarith : 0 < m)]; exact hm
    obtain ⟨n,hn⟩ := geometric_sequence_unbounded m (u t) hm' hut B
    exact ⟨n,by rw [bloch_iterates u b.L m t hp n]; exact hn⟩

/-- Complete lower-edge growth formula, including the physical flat zero mode. -/
theorem cycle_tensor_lower_all_linear {C K lam : ℝ} (b : RadiationCycle C K lam) (y w : ℝ → ℝ)
    (hy : IsTensorSolution b.a lam K y w) :
    ∃ A B : ℝ, ∀ t : ℝ, ∀ n : ℕ, y (t+(n:ℝ)*b.L)=(-1:ℝ)^n*
      (A*b.a t+B*(lowerTensorZ b.a b.v lam t+(n:ℝ)*(lam*squaredPrimitive b.a b.L)*b.a t)) := by
  let Z := lowerTensorZ b.a b.v lam
  let R := lowerTensorZJet b.a b.v K lam
  have hB := cycle_tensor_lower_basis b
  have hd : b.a 0*R 0-b.v 0*Z 0≠0 := by
    change b.a 0*lowerTensorZJet b.a b.v K lam 0-b.v 0*lowerTensorZ b.a b.v lam 0≠0
    rw [cycle_tensor_lower_wronskian b]
    exact neg_ne_zero.mpr (ne_of_gt b.C_pos)
  obtain ⟨A,B,hAB⟩ := secondOrder_basis_on (fun t => tensorV (b.a t) lam K) y w b.a b.v Z R
    Set.univ isOpen_univ isPreconnected_univ 0 (Set.mem_univ _)
    (fun t _ => hy.1 t) (fun t _ => hy.2 t) (fun t _ => hB.1.1 t) (fun t _ => hB.1.2 t)
    (fun t _ => hB.2.1 t) (fun t _ => hB.2.2 t) hd
  refine ⟨A,B,?_⟩
  intro t n
  rw [(hAB (t+(n:ℝ)*b.L) (Set.mem_univ _)).1]
  rw [bloch_iterates b.a b.L (-1) t (fun x => by simpa using b.anti x) n]
  rw [triangular_iterates b.a Z b.L (lam*squaredPrimitive b.a b.L) t b.anti (cycle_tensor_lower_period b) n]
  ring

/-- Flat physical tensor threshold including the actual edge cases. -/
theorem cycle_flat_tensor_bounded_iff {C lam : ℝ} (b : RadiationCycle C 0 lam) (T : ℝ) (hT : 0≤T) :
    (∀ y w : ℝ → ℝ, IsTensorSolution b.a lam T y w → UniformlyBoundedReal y) ↔ lam*b.M<T := by
  constructor
  · intro h
    by_contra! hn
    rcases eq_or_lt_of_le hT with h0 | h0
    · obtain ⟨y,w,t,_,hy,hu⟩ := cycle_tensor_lower_unbounded b
      have hy' : IsTensorSolution b.a lam T y w := by rw [← h0]; exact hy
      obtain ⟨B,hB⟩ := h y w hy'
      obtain ⟨n,hh⟩ := hu B
      exact (not_lt_of_ge (hB _)) hh
    · rcases eq_or_lt_of_le hn with he | he
      · obtain ⟨y,w,hy,hu⟩ := cycle_tensor_upper_unbounded b
        have hy' : IsTensorSolution b.a lam T y w := by rw [he]; simpa using hy
        obtain ⟨B,hB⟩ := h y w hy'
        obtain ⟨n,hh⟩ := hu B
        exact (not_lt_of_ge (hB _)) hh
      · obtain ⟨y,w,m,_,hy,_,_,hu⟩ := cycle_tensor_gap_unbounded b T (by norm_num) h0 (by simpa using he)
        obtain ⟨B,hB⟩ := h y w hy
        obtain ⟨n,hh⟩ := hu B
        exact (not_lt_of_ge (hB _)) hh
  · intro ht y w hy
    exact cycle_tensor_above_bounded b T (by norm_num) (by simpa using ht) y w hy

end LemScalar

namespace LemScalar
open Filter Topology

/-- The actual differential change of regular frame at every point with D≠0.
The all-energy state is defined even when D vanishes away from the crossing. -/
theorem allEnergy_to_amplitude_jet (a v q r : ℝ → ℝ) (C K lam E t : ℝ)
    (hC : C≠0) (hD : ampSq (a t) (v t) E≠0)
    (hF : (v t)^2=C-K*(a t)^2-lam*(a t)^4)
    (ha : HasDerivAt a (v t) t) (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t)
    (hq : HasDerivAt q (allEnergyF (a t) (v t) C K E*q t+(a t)^2*r t) t)
    (hr : HasDerivAt r (-allEnergyB (a t) (v t) C K lam E*q t-allEnergyF (a t) (v t) C K E*r t) t) :
    let D := fun x => ampSq (a x) (v x) E
    let d := ampJet (a t) (v t) E K lam
    let p := fun x => D x*r x+allEnergyL (a x) (v x) C K lam E*q x
    HasDerivAt q (d/(2*D t)*q t+(a t)^2/D t*p t) t ∧
    HasDerivAt p (d/(2*D t)*p t-phaseSq C K lam E*(a t)^2/D t*q t) t := by
  dsimp only
  have hi := allEnergy_form_identities (a t) (v t) C K lam E hC hF
  have hdet := allEnergy_form_det (a t) (v t) C K lam E hC hF
  dsimp only at hi
  have hd := ampSq_deriv a v E K lam t ha hv
  have hl := allEnergyL_deriv a v C K lam E t ha hv
  constructor
  · apply hq.congr_deriv
    field_simp [hD]
    linear_combination -q t*hi.1
  · apply ((hd.mul hr).add (hl.mul hq)).congr_deriv
    change ampJet (a t) (v t) E K lam*r t+ampSq (a t) (v t) E*(-allEnergyB (a t) (v t) C K lam E*q t-allEnergyF (a t) (v t) C K E*r t)+
      (allEnergyLJet (a t) (v t) C K lam E*q t+allEnergyL (a t) (v t) C K lam E*(allEnergyF (a t) (v t) C K E*q t+(a t)^2*r t)) = _
    field_simp [hD]
    linear_combination (ampSq (a t) (v t) E*r t-allEnergyL (a t) (v t) C K lam E*q t)*hi.1+
      2*ampSq (a t) (v t) E*q t*hi.2.1-2*(a t)^2*q t*hdet

/-- The complex extension is attached to the global all-energy frame, including E=0 and E<0. -/
theorem allEnergy_complex_crossing {C K lam : ℝ} (b : RadiationCycle C K lam) (E : ℝ) (q r : ℝ → ℝ)
    (hq : ∀ t, HasDerivAt q (allEnergyF (b.a t) (b.v t) C K E*q t+(b.a t)^2*r t) t)
    (hr : ∀ t, HasDerivAt r (-allEnergyB (b.a t) (b.v t) C K lam E*q t-allEnergyF (b.a t) (b.v t) C K E*r t) t) :
    ∃ A Q : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ AnalyticAt ℂ Q 0 ∧ MeromorphicAt (fun z => Q z/A z) 0 ∧
      (∀ᶠ (t : ℝ) in 𝓝 (0:ℝ), A (t:ℂ)=(b.a t:ℂ) ∧ Q (t:ℂ)=(q t:ℂ) ∧ Q (t:ℂ)/A (t:ℂ)=((q t/b.a t:ℝ):ℂ)) := by
  let D := fun t => ampSq (b.a t) (b.v t) E
  let p := fun t => D t*r t+allEnergyL (b.a t) (b.v t) C K lam E*q t
  have hD0 : D 0=C := by simp [D,ampSq,b.a_zero,cycle_velocity_sq_zero b]
  have hD : D 0≠0 := by rw [hD0]; exact ne_of_gt b.C_pos
  have hD' : ContinuousAt D 0 := (ampSq_deriv b.a b.v E K lam 0 (b.da 0) (b.dv 0)).continuousAt
  have hDn : ∀ᶠ t in 𝓝 (0:ℝ), D t≠0 := hD'.eventually_ne hD
  have hj : ∀ᶠ t in 𝓝 (0:ℝ),
    let D := ampSq (b.a t) (b.v t) E
    let d := ampJet (b.a t) (b.v t) E K lam
    HasDerivAt b.a (b.v t) t ∧ HasDerivAt b.v (-K*b.a t-2*lam*(b.a t)^3) t ∧
    HasDerivAt q (d/(2*D)*q t+(b.a t)^2/D*p t) t ∧ HasDerivAt p (d/(2*D)*p t-phaseSq C K lam E*(b.a t)^2/D*q t) t := by
    filter_upwards [hDn] with t ht
    have h := allEnergy_to_amplitude_jet b.a b.v q r C K lam E t (ne_of_gt b.C_pos) ht (b.friedmann t) (b.da t) (b.dv t) (hq t) (hr t)
    exact ⟨b.da t,b.dv t,h.1,h.2⟩
  have hv0 : b.v 0≠0 := by rw [b.v_zero]; exact ne_of_gt (Real.sqrt_pos.2 b.C_pos)
  obtain ⟨A,V,Q,P,hA,_,hQ,_,hm,he⟩ := complex_crossing_matches_real b.a b.v q p C K lam E b.a_zero hv0 (cycle_velocity_sq_zero b) hj
  refine ⟨A,Q,hA,hQ,hm,?_⟩
  filter_upwards [he] with t ht
  exact ⟨ht.1,ht.2.2.1,by rw [ht.1,ht.2.2.1]; norm_cast⟩

/-- Both negative branches are genuine global real solutions; at the exceptional
root their common period map is the identity. -/
theorem cycle_negative_exception_period {C K lam : ℝ} (b : RadiationCycle C K lam) (h S : ℝ)
    (hh : 0<h) (hS : 0<S) (hr : C=S*(lam*S-K-h^2))
    (hj : scalarPhasePrimitive b.a S b.L=0) (q r : ℝ → ℝ)
    (hq : ∀ t, HasDerivAt q (allEnergyF (b.a t) (b.v t) C K (-h^2)*q t+(b.a t)^2*r t) t)
    (hr' : ∀ t, HasDerivAt r (-allEnergyB (b.a t) (b.v t) C K lam (-h^2)*q t-allEnergyF (b.a t) (b.v t) C K (-h^2)*r t) t) :
    ∀ t, q (t+b.L)/b.a (t+b.L)=q t/b.a t := by
  let f := fun t => allEnergyF (b.a t) (b.v t) C K (-h^2)
  let B := fun t => allEnergyB (b.a t) (b.v t) C K lam (-h^2)
  let q1 := scalarBlochQ b.a b.v h S
  let r1 := scalarBlochR b.a b.v C K lam h S
  let q2 := scalarBlochQ b.a b.v (-h) S
  let r2 := scalarBlochR b.a b.v C K lam (-h) S
  have hr2 : C=S*(lam*S-K-(-h)^2) := by simpa using hr
  have h1 (t : ℝ) := scalarBloch_regular_jet b.a b.v C K lam h S t (ne_of_gt b.C_pos) hS hr (b.friedmann t) (cycle_continuous b) (b.da t) (b.dv t)
  have h2 (t : ℝ) := scalarBloch_regular_jet b.a b.v C K lam (-h) S t (ne_of_gt b.C_pos) hS hr2 (b.friedmann t) (cycle_continuous b) (b.da t) (b.dv t)
  have hq1 (t : ℝ) : HasDerivAt q1 (f t*q1 t+(b.a t)^2*r1 t) t := (h1 t).1
  have hp1 (t : ℝ) : HasDerivAt r1 (-B t*q1 t-f t*r1 t) t := (h1 t).2
  have hq2 (t : ℝ) : HasDerivAt q2 (f t*q2 t+(b.a t)^2*r2 t) t := by simpa [f] using (h2 t).1
  have hp2 (t : ℝ) : HasDerivAt r2 (-B t*q2 t-f t*r2 t) t := by simpa [f,B] using (h2 t).2
  let D := q1 0*r2 0-r1 0*q2 0
  have hd : D≠0 := by
    dsimp [D,q1,q2,r1,r2]
    rw [scalarBloch_wronskian_zero b.a b.v C K lam h S (ne_of_gt b.C_pos) hS b.a_zero (cycle_velocity_sq_zero b) hr]
    have hp : 0<C/S+lam*S := add_pos (div_pos b.C_pos hS) (mul_pos b.lam_pos hS)
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hh)) (ne_of_gt hp)
  let X := q 0*r2 0-r 0*q2 0
  let Y := q1 0*r 0-r1 0*q 0
  have hs (t : ℝ) : q t*D=X*q1 t+Y*q2 t :=
    (allEnergy_basis_spans b.a f B q r q1 r1 q2 r2 0 t hq hr' hq1 hp1 hq2 hp2).1
  have hphase : 2*blochPrimitive b.a S b.L-b.L=0 := hj
  have hp (t : ℝ) : q1 (t+b.L)/b.a (t+b.L)=q1 t/b.a t ∧ q2 (t+b.L)/b.a (t+b.L)=q2 t/b.a t := by
    constructor
    · simpa [q1,hphase] using scalarBloch_period b.a b.v h S b.L t hS b.da b.anti
    · simpa [q2,hphase] using scalarBloch_period b.a b.v (-h) S b.L t hS b.da b.anti
  intro t
  have hs' (x : ℝ) : q x=(X*q1 x+Y*q2 x)/D := (eq_div_iff hd).2 (hs x)
  rw [hs' (t+b.L),hs' t]
  have hal (x : ℝ) : (X*q1 x+Y*q2 x)/D/b.a x=(X*(q1 x/b.a x)+Y*(q2 x/b.a x))/D := by
    simp only [div_eq_mul_inv]
    ring
  rw [hal (t+b.L),hal t,(hp t).1,(hp t).2]

/-- All canonical zero-mode solutions are periodic when the secular drift is zero. -/
theorem cycle_zero_scalar_no_drift {C K lam : ℝ} (b : RadiationCycle C K lam)
    (hj : K*b.L+2*lam*squaredPrimitive b.a b.L=0) (q r : ℝ → ℝ)
    (hq : ∀ t, HasDerivAt q (allEnergyF (b.a t) (b.v t) C K 0*q t+(b.a t)^2*r t) t)
    (hr : ∀ t, HasDerivAt r (-allEnergyB (b.a t) (b.v t) C K lam 0*q t-allEnergyF (b.a t) (b.v t) C K 0*r t) t) :
    ∀ t, q (t+b.L)/b.a (t+b.L)=q t/b.a t := by
  let S := zeroBlochS K lam b.M
  have hs := cycle_zeroBlochS b
  let f := fun t => allEnergyF (b.a t) (b.v t) C K 0
  let B := fun t => allEnergyB (b.a t) (b.v t) C K lam 0
  let q1 := b.v
  let r1 := fun t => zeroRegularR1 (b.a t) C K lam
  let q2 := zeroRegularQ2 b.a b.v S
  let r2 := zeroRegularR2 b.a b.v C K lam S
  have h (t : ℝ) := zeroRegular_basis_jet b.a b.v C K lam S t (ne_of_gt b.C_pos) hs.1 hs.2.1 (b.friedmann t) (cycle_continuous b) (b.da t) (b.dv t)
  let D := q1 0*r2 0-r1 0*q2 0
  let X := q 0*r2 0-r 0*q2 0
  let Y := q1 0*r 0-r1 0*q 0
  have hd : D≠0 := by
    change b.v 0*zeroRegularR2 b.a b.v C K lam S 0-zeroRegularR1 (b.a 0) C K lam*zeroRegularQ2 b.a b.v S 0≠0
    rw [cycle_zeroRegular_wronskian b]
    exact ne_of_gt hs.2.2.2.1
  have hh (t : ℝ) : q t*D=X*q1 t+Y*q2 t := (allEnergy_basis_spans b.a f B q r q1 r1 q2 r2 0 t hq hr
    (fun x => (h x).1) (fun x => (h x).2.1) (fun x => (h x).2.2.1) (fun x => (h x).2.2.2)).1
  have hJ : scalarPhasePrimitive b.a S b.L=0 := by
    have he := cycle_zeroBloch_bridge b
    change (K+2*lam*b.M)*scalarPhasePrimitive b.a S b.L=-(K*b.L+2*lam*squaredPrimitive b.a b.L) at he
    rw [hj,neg_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (ne_of_gt hs.2.2.2.1)
  have hp (t : ℝ) : q1 (t+b.L)/b.a (t+b.L)=q1 t/b.a t ∧ q2 (t+b.L)/b.a (t+b.L)=q2 t/b.a t := by
    have he := zeroRegular_scalar_period b t
    exact ⟨he.1,by simpa [q2,S,hJ] using he.2⟩
  intro t
  have hs' (x : ℝ) : q x=(X*q1 x+Y*q2 x)/D := (eq_div_iff hd).2 (hh x)
  rw [hs' (t+b.L),hs' t]
  have hal (x : ℝ) : (X*q1 x+Y*q2 x)/D/b.a x=(X*(q1 x/b.a x)+Y*(q2 x/b.a x))/D := by
    simp only [div_eq_mul_inv]
    ring
  rw [hal (t+b.L),hal t,(hp t).1,(hp t).2]

end LemScalar

#print axioms LemScalar.radiationCycle_exists
#print axioms LemScalar.cycle_continuous
#print axioms LemScalar.cycle_nonzero
#print axioms LemScalar.cycle_velocity_sq_zero
#print axioms LemScalar.squaredPrimitive_deriv
#print axioms LemScalar.squaredPrimitive_period
#print axioms LemScalar.cycle_squaredPrimitive_pos
#print axioms LemScalar.cycle_zeroBlochS
#print axioms LemScalar.scalarPhasePrimitive_deriv
#print axioms LemScalar.zeroBloch_bridge_jet
#print axioms LemScalar.cycle_zeroBloch_bridge
#print axioms LemScalar.blochPrimitive_clamped_continuous
#print axioms LemScalar.cycle_blochPrimitive_lt_half
#print axioms LemScalar.negative_root_gt_zero_root
#print axioms LemScalar.negative_root_from_S
#print axioms LemScalar.negative_exception_exists_iff
#print axioms LemScalar.negative_exception_real_criterion
#print axioms LemScalar.negative_exception_energy_unique
#print axioms LemScalar.negative_exception_absent_nonnegative_curvature
#print axioms LemScalar.secondOrder_wronskian_on
#print axioms LemScalar.secondOrder_basis_on
#print axioms LemScalar.secondOrder_zero_unique_on
#print axioms LemScalar.zeroRegularRpart_deriv
#print axioms LemScalar.zeroRegular_part_equations
#print axioms LemScalar.zeroRegular_basis_jet
#print axioms LemScalar.cycle_zeroRegular_wronskian
#print axioms LemScalar.zero_regular_global_exists
#print axioms LemScalar.cycle_scalar_global_cauchy
#print axioms LemScalar.cycle_scalar_interval_complete
#print axioms LemScalar.scalarPhasePrimitive_period
#print axioms LemScalar.zeroRegular_scalar_period
#print axioms LemScalar.affine_sequence_unbounded
#print axioms LemScalar.triangular_plus_iterates
#print axioms LemScalar.triangular_plus_unbounded
#print axioms LemScalar.triangular_minus_unbounded
#print axioms LemScalar.cycle_regular_nonzero_velocity
#print axioms LemScalar.cycle_zero_scalar_secular
#print axioms LemScalar.geometric_sequence_unbounded
#print axioms LemScalar.cycle_tensor_upper_basis
#print axioms LemScalar.cycle_tensor_upper_wronskian
#print axioms LemScalar.cycle_tensor_upper_unbounded
#print axioms LemScalar.cycle_tensor_upper_all_linear
#print axioms LemScalar.cycle_tensor_lower_basis
#print axioms LemScalar.cycle_tensor_lower_wronskian
#print axioms LemScalar.cycle_tensor_lower_period
#print axioms LemScalar.cycle_tensor_lower_unbounded
#print axioms LemScalar.cycle_tensor_gap_unbounded
#print axioms LemScalar.cycle_tensor_above_bounded
#print axioms LemScalar.cycle_closed_tensor_bounded_iff
#print axioms LemScalar.complex_local_primitive
#print axioms LemScalar.complex_local_inverse
#print axioms LemScalar.complex_local_square_root
#print axioms LemScalar.complex_eventually_local_eq
#print axioms LemScalar.complex_square_root_jet
#print axioms LemScalar.complex_background_crossing
#print axioms LemScalar.complex_normalized_linear_germ
#print axioms LemScalar.complex_regular_crossing_exists
#print axioms LemScalar.complex_ampSq_deriv
#print axioms LemScalar.complex_regular_frame_u
#print axioms LemScalar.complex_regular_frame_w
#print axioms LemScalar.complex_regular_to_scalar
#print axioms LemScalar.complex_meromorphic_scalar_crossing
#print axioms LemScalar.crossingVectorField_contDiffAt
#print axioms LemScalar.crossingVectorField_real_unique
#print axioms LemScalar.complex_crossing_matches_real
#print axioms LemScalar.amplitude_allEnergy_shear
#print axioms LemScalar.cycle_scalar_negative_growth
#print axioms LemScalar.cycle_tensor_lower_all_linear
#print axioms LemScalar.cycle_flat_tensor_bounded_iff
#print axioms LemScalar.allEnergy_to_amplitude_jet
#print axioms LemScalar.allEnergy_complex_crossing
#print axioms LemScalar.cycle_negative_exception_period
#print axioms LemScalar.cycle_zero_scalar_no_drift


namespace LemScalar

/-! FG6: stationary KdV and the algebraic scalar/tensor spectral correspondence.
The identities below are jet identities; no claim about equivalence of Floquet
multipliers, or about a global morphism of projective curves, is made here. -/

theorem fg6_kdv_squared_eigenfunction (V V1 V3 E K : ℝ)
    (h : V3 - 6*V*V1 + 4*K*V1 = 0) :
    V3/2 - 4*(V-E)*(V1/2) - 2*V1*(E-K+V/2) = 0 := by
  linear_combination h/2

/-- The stationary KdV commutator coefficient in the third-order Lax operator. -/
theorem fg6_kdv_lax_coefficients (V V1 V2 V3 K : ℝ)
    (h : V3 - 6*V*V1 + 4*K*V1 = 0) :
    -3*V1 + 2*(3*V1/2) = 0 ∧ -3*V2 + 3*V2/2 + 2*(3*V2/4) = 0 ∧
    -V3/4 + (3*V/2-K)*V1 = 0 := by
  refine ⟨by ring, by ring, ?_⟩
  linear_combination -h/4

/-- Restriction of the third-order commuting operator to the two-dimensional
solution jet: its square is the negative spectral polynomial times identity. -/
theorem fg6_spectral_jet_square (R R1 R2 V E N : ℝ)
    (h : R1^2 - 2*R*R2 + 4*(V-E)*R^2 = -4*N) (u w : ℝ) :
    let U := R1/2*u-R*w
    let W := (R2/2-R*(V-E))*u-R1/2*w
    R1/2*U-R*W = -N*u ∧
      (R2/2-R*(V-E))*U-R1/2*W = -N*w := by
  dsimp only
  constructor
  · linear_combination u*h/4
  · linear_combination w*h/4

/-- Energy translation of the tensor spectral cubic. -/
theorem fg6_tensor_cubic_translation (x C K lam : ℝ) :
    ((x+K)-K)*((x+K)^2-K*(x+K)-C*lam) = x*(x^2+K*x-C*lam) := by ring

/-- The affine rational 2-isogeny identity away from x=0. -/
theorem fg6_isogeny_affine (x y C K lam : ℂ) (hx : x ≠ 0)
    (hy : y^2 = x*(x^2+K*x-C*lam)) :
    let X := x+K-C*lam/x
    let Y := y*(1+C*lam/x^2)
    Y^2 = X*(X^2-2*K*X+K^2+4*C*lam) := by
  dsimp only
  calc
    (y*(1+C*lam/x^2))^2 = (y^2)*(1+C*lam/x^2)^2 := by ring
    _ = (x*(x^2+K*x-C*lam))*(1+C*lam/x^2)^2 := by rw [hy]
    _ = _ := by field_simp [hx]; ring

/-- The quotient coordinate is the square of the original slope y/x. -/
theorem fg6_isogeny_x_coordinate (x y C K lam : ℂ) (hx : x ≠ 0)
    (hy : y^2 = x*(x^2+K*x-C*lam)) :
    (y/x)^2 = x+K-C*lam/x := by
  rw [div_pow, hy]
  field_simp [hx]

end LemScalar

#print axioms LemScalar.fg6_kdv_squared_eigenfunction
#print axioms LemScalar.fg6_kdv_lax_coefficients
#print axioms LemScalar.fg6_spectral_jet_square
#print axioms LemScalar.fg6_tensor_cubic_translation
#print axioms LemScalar.fg6_isogeny_affine
#print axioms LemScalar.fg6_isogeny_x_coordinate

namespace LemScalar

/-- Integrated and differentiated stationary KdV identities for the tensor potential.
All displayed jets follow from a'=v and v'=-K*a-2*lam*a^3. -/
theorem fg6_tensor_kdv (a v C K lam : ℝ)
    (hF : v^2 = C-K*a^2-lam*a^4) :
    let V := -2*lam*a^2
    let V1 := -4*lam*a*v
    let V2 := 4*K*a^2*lam+8*a^4*lam^2-4*lam*v^2
    let V3 := 16*K*a*lam*v+48*a^3*lam^2*v
    V2-3*V^2+4*K*V = -4*C*lam ∧ V3-6*V*V1+4*K*V1 = 0 := by
  dsimp only
  constructor
  · rw [hF]
    ring
  · ring

/-- The scalar potential has the same KdV constant of motion parameter K,
with a different integrated constant and a pole at a=0. -/
theorem fg6_scalar_kdv (a v C K lam : ℝ) (ha : a ≠ 0)
    (hF : v^2 = C-K*a^2-lam*a^4) :
    let V := 2*C/a^2-2*lam*a^2
    let V1 := -4*C*v/a^3-4*a*lam*v
    let V2 := 4*C*K/a^2+8*C*lam+12*C*v^2/a^4+4*K*a^2*lam+8*a^4*lam^2-4*lam*v^2
    let V3 := -32*C*K*v/a^3-48*C*lam*v/a-48*C*v^3/a^5+16*K*a*lam*v+48*a^3*lam^2*v
    V2-3*V^2+4*K*V = 16*C*lam ∧ V3-6*V*V1+4*K*V1 = 0 := by
  dsimp only
  constructor
  · rw [hF]
    field_simp [ha]; ring
  · rw [show v^3 = v*(v^2) by ring, hF]
    field_simp [ha]; ring

end LemScalar

#print axioms LemScalar.fg6_tensor_kdv
#print axioms LemScalar.fg6_scalar_kdv

/-! FG9: constructive consolidation.  The original 233 audited declarations
are retained verbatim.  No elliptic-function identification is assumed. -/
namespace LemScalar
open Filter Topology

/-- One regular frame for every real energy, including the singular scalar slices. -/
def CycleRegular {C K lam : ℝ} (b : RadiationCycle C K lam) (E : ℝ)
    (q r : ℝ → ℝ) : Prop :=
  (∀ t, HasDerivAt q (allEnergyF (b.a t) (b.v t) C K E*q t+(b.a t)^2*r t) t) ∧
  (∀ t, HasDerivAt r (-allEnergyB (b.a t) (b.v t) C K lam E*q t-allEnergyF (b.a t) (b.v t) C K E*r t) t)

/-- The inverse shear is nonsingular wherever the positive-energy amplitude is nonzero. -/
theorem fg9_inverse_shear_algebra (D d L L1 Q B f N a q r : ℝ) (hD : D ≠ 0)
    (h1 : d-2*f*D+2*a^2*L=0) (h2 : L1+a^2*Q-B*D=0)
    (h3 : D*Q-L^2=N) :
    d/(2*D)*q+a^2/D*(D*r+L*q)=f*q+a^2*r ∧
    (d/(2*D)*(D*r+L*q)-N*a^2/D*q-L1*q-L*(f*q+a^2*r)-d*r)/D = -B*q-f*r := by
  have hd : d=2*f*D-2*a^2*L := by linarith
  have hL1 : L1=B*D-a^2*Q := by linarith
  constructor
  · rw [hd]
    field_simp [hD]; ring
  · rw [hd, hL1, ← h3]
    field_simp [hD]; ring

/-- Actual inverse change of dynamical frame. -/
theorem fg9_amplitude_to_allEnergy {C K lam : ℝ} (b : RadiationCycle C K lam)
    (E : ℝ) (hE : 0<E) (q p : ℝ → ℝ)
    (hq : ∀ t, HasDerivAt q (ampJet (b.a t) (b.v t) E K lam/(2*ampSq (b.a t) (b.v t) E)*q t+(b.a t)^2/ampSq (b.a t) (b.v t) E*p t) t)
    (hp : ∀ t, HasDerivAt p (ampJet (b.a t) (b.v t) E K lam/(2*ampSq (b.a t) (b.v t) E)*p t-phaseSq C K lam E*(b.a t)^2/ampSq (b.a t) (b.v t) E*q t) t) :
    CycleRegular b E q (fun t => (p t-allEnergyL (b.a t) (b.v t) C K lam E*q t)/ampSq (b.a t) (b.v t) E) := by
  let D := fun t => ampSq (b.a t) (b.v t) E
  let d := fun t => ampJet (b.a t) (b.v t) E K lam
  let L := fun t => allEnergyL (b.a t) (b.v t) C K lam E
  let L1 := fun t => allEnergyLJet (b.a t) (b.v t) C K lam E
  let f := fun t => allEnergyF (b.a t) (b.v t) C K E
  let B := fun t => allEnergyB (b.a t) (b.v t) C K lam E
  let N := phaseSq C K lam E
  let r := fun t => (p t-L t*q t)/D t
  have hD (t : ℝ) : D t≠0 := ne_of_gt (ampSq_pos (b.a t) (b.v t) C K lam E b.C_pos hE (b.friedmann t))
  have hpr (t : ℝ) : p t=D t*r t+L t*q t := by
    dsimp only [r]
    field_simp [hD t]; ring
  have hi (t : ℝ) := allEnergy_form_identities (b.a t) (b.v t) C K lam E (ne_of_gt b.C_pos) (b.friedmann t)
  have hj (t : ℝ) := allEnergy_form_det (b.a t) (b.v t) C K lam E (ne_of_gt b.C_pos) (b.friedmann t)
  have hal (t : ℝ) := fg9_inverse_shear_algebra (D t) (d t) (L t) (L1 t) (allEnergyQ (b.a t) C K lam E) (B t) (f t) N (b.a t) (q t) (r t) (hD t) (hi t).1 (hi t).2.1 (hj t)
  have hq' (t : ℝ) : HasDerivAt q (f t*q t+(b.a t)^2*r t) t := by
    have hh : HasDerivAt q (d t/(2*D t)*q t+(b.a t)^2/D t*p t) t := hq t
    rw [hpr t, (hal t).1] at hh
    exact hh
  refine ⟨hq', ?_⟩
  intro t
  have hd : HasDerivAt D (d t) t := ampSq_deriv b.a b.v E K lam t (b.da t) (b.dv t)
  have hl : HasDerivAt L (L1 t) t := allEnergyL_deriv b.a b.v C K lam E t (b.da t) (b.dv t)
  have hpt : HasDerivAt p (d t/(2*D t)*p t-N*(b.a t)^2/D t*q t) t := hp t
  have hn := hpt.sub (hl.mul (hq' t))
  have ht := hn.div hd (hD t)
  change HasDerivAt r (-B t*q t-f t*r t) t
  apply ht.congr_deriv
  change ((d t/(2*D t)*p t-N*(b.a t)^2/D t*q t-(L1 t*q t+L t*(f t*q t+(b.a t)^2*r t)))*D t-(p t-L t*q t)*d t)/(D t)^2 = _
  rw [hpr t]
  calc
    _ = (d t/(2*D t)*(D t*r t+L t*q t)-N*(b.a t)^2/D t*q t-L1 t*q t-L t*(f t*q t+(b.a t)^2*r t)-d t*r t)/D t := by field_simp [hD t]; ring
    _ = _ := (hal t).2

/-- Arbitrary regular initial data for positive, zero and negative energy in a single frame. -/
theorem fg9_regular_exists {C K lam : ℝ} (b : RadiationCycle C K lam) (E s q0 r0 : ℝ) :
    ∃ q r : ℝ → ℝ, q s=q0 ∧ r s=r0 ∧ CycleRegular b E q r := by
  rcases lt_trichotomy E 0 with hn | hz | hp
  · exact negative_regular_global_exists b.a b.v C K lam E s q0 r0 b.C_pos b.lam_pos hn b.a_zero (cycle_velocity_sq_zero b) b.da b.dv b.friedmann
  · subst E
    exact zero_regular_global_exists b s q0 r0
  · let D := fun t => ampSq (b.a t) (b.v t) E
    let d := fun t => ampJet (b.a t) (b.v t) E K lam
    let N := phaseSq C K lam E
    let nu := Real.sqrt N
    have hN : 0<N := phaseSq_pos C K lam E b.C_pos b.lam_pos hp
    have hnu : 0<nu := Real.sqrt_pos.2 hN
    have hnu2 : nu^2=N := Real.sq_sqrt hN.le
    have hD (t : ℝ) : 0<D t := ampSq_pos (b.a t) (b.v t) C K lam E b.C_pos hp (b.friedmann t)
    have hd (t : ℝ) : HasDerivAt D (d t) t := ampSq_deriv b.a b.v E K lam t (b.da t) (b.dv t)
    obtain ⟨q,p,hq0,hp0,hq,hp'⟩ := regularFlow_exists D b.a d nu s q0 (D s*r0+allEnergyL (b.a s) (b.v s) C K lam E*q0) hnu hD hd (cycle_continuous b)
    rw [hnu2] at hp'
    refine ⟨q,fun t => (p t-allEnergyL (b.a t) (b.v t) C K lam E*q t)/D t,hq0,?_,fg9_amplitude_to_allEnergy b E hp q p hq hp'⟩
    change (p s-allEnergyL (b.a s) (b.v s) C K lam E*q s)/D s=r0
    rw [hp0,hq0]
    field_simp [ne_of_gt (hD s)]; ring

/-- Uniqueness for every real energy; no sign or nonvanishing requirement on a. -/
theorem fg9_regular_unique {C K lam : ℝ} (b : RadiationCycle C K lam) (E s t : ℝ)
    (q r Q R : ℝ → ℝ) (hqr : CycleRegular b E q r) (hQR : CycleRegular b E Q R)
    (hq : q s=Q s) (hr : r s=R s) : q t=Q t ∧ r t=R t := by
  obtain ⟨q1,r1,h11,h12,h1⟩ := fg9_regular_exists b E s 1 0
  obtain ⟨q2,r2,h21,h22,h2⟩ := fg9_regular_exists b E s 0 1
  let f := fun x => allEnergyF (b.a x) (b.v x) C K E
  let B := fun x => allEnergyB (b.a x) (b.v x) C K lam E
  have hx := allEnergy_basis_spans b.a f B q r q1 r1 q2 r2 s t hqr.1 hqr.2 h1.1 h1.2 h2.1 h2.2
  have hy := allEnergy_basis_spans b.a f B Q R q1 r1 q2 r2 s t hQR.1 hQR.2 h1.1 h1.2 h2.1 h2.2
  dsimp only at hx hy
  simp only [h11,h12,h21,h22,mul_one,mul_zero,zero_mul,sub_zero,one_mul] at hx hy
  rw [hq,hr] at hx
  exact ⟨hx.1.trans hy.1.symm,hx.2.trans hy.2.symm⟩

/-- Scalar data at a regular phase uniquely fix the global regular continuation. -/
theorem fg9_scalar_canonical_cauchy {C K lam : ℝ} (b : RadiationCycle C K lam) (E s u0 w0 : ℝ) (hs : b.a s≠0) :
    ∃ q r : ℝ → ℝ, CycleRegular b E q r ∧ q s/b.a s=u0 ∧
      allEnergyW (b.a s) (b.v s) (allEnergyF (b.a s) (b.v s) C K E) (q s) (r s)=w0 ∧
      (∀ t, b.a t≠0 → HasDerivAt (fun x => q x/b.a x) (allEnergyW (b.a t) (b.v t) (allEnergyF (b.a t) (b.v t) C K E) (q t) (r t)) t ∧
        HasDerivAt (fun x => allEnergyW (b.a x) (b.v x) (allEnergyF (b.a x) (b.v x) C K E) (q x) (r x)) (scalarV C lam E (b.a t)*(q t/b.a t)) t) ∧
      (∀ Q R : ℝ → ℝ, CycleRegular b E Q R → Q s/b.a s=u0 →
        allEnergyW (b.a s) (b.v s) (allEnergyF (b.a s) (b.v s) C K E) (Q s) (R s)=w0 → ∀ t, Q t=q t ∧ R t=r t) := by
  let f := allEnergyF (b.a s) (b.v s) C K E
  obtain ⟨q,r,hq,hr,h⟩ := fg9_regular_exists b E s (b.a s*u0) (allEnergyR (b.a s) (b.v s) f u0 w0)
  have hu : q s/b.a s=u0 := by rw [hq]; field_simp [hs]
  have hw : allEnergyW (b.a s) (b.v s) f (q s) (r s)=w0 := by
    rw [hq,hr]
    exact (allEnergy_frame_inverse (b.a s) (b.v s) f u0 w0 0 0 hs).2.1
  refine ⟨q,r,h,hu,hw,?_,?_⟩
  · intro t ht
    exact allEnergy_regular_to_scalar b.a b.v q r C K lam E t (ne_of_gt b.C_pos) ht (b.friedmann t) (b.da t) (b.dv t) (h.1 t) (h.2 t)
  · intro Q R hQR hU hW t
    have hq' : Q s=q s := by
      have hh := (allEnergy_frame_inverse (b.a s) (b.v s) f 0 0 (Q s) (R s) hs).2.2.1
      rw [hU,← hq] at hh
      exact hh.symm
    have hr' : R s=r s := by
      have hh : allEnergyR (b.a s) (b.v s) f (Q s/b.a s) (allEnergyW (b.a s) (b.v s) f (Q s) (R s))=R s := (allEnergy_frame_inverse (b.a s) (b.v s) f 0 0 (Q s) (R s) hs).2.2.2
      change allEnergyW (b.a s) (b.v s) f (Q s) (R s)=w0 at hW
      rw [hU,hW,← hr] at hh
      exact hh.symm
    exact fg9_regular_unique b E s t Q R q r hQR h hq' hr'

/-- The zero set is periodic even though the background itself is antiperiodic. -/
theorem fg9_square_periodic {C K lam : ℝ} (b : RadiationCycle C K lam) :
    Function.Periodic (fun t => (b.a t)^2) b.L := by
  intro t
  change (b.a (t+b.L))^2=(b.a t)^2
  rw [b.anti t]
  ring

theorem fg9_square_integer_period {C K lam : ℝ} (b : RadiationCycle C K lam) (s : ℝ) (n : ℤ) :
    (b.a (s+(n:ℝ)*b.L))^2=(b.a s)^2 := by
  have h := (fg9_square_periodic b).int_mul n
  simpa [zsmul_eq_mul] using h s

/-- The stated half-cycle is the exact separation of the real zero crossings. -/
theorem fg9_zero_lattice {C K lam : ℝ} (b : RadiationCycle C K lam) (t : ℝ) :
    b.a t=0 ↔ ∃ n : ℤ, t=(n:ℝ)*b.L := by
  constructor
  · intro ht
    let n : ℤ := ⌊t/b.L⌋
    let s := t-(n:ℝ)*b.L
    have hn : (n:ℝ)≤t/b.L := Int.floor_le _
    have hn' : t/b.L<(n:ℝ)+1 := Int.lt_floor_add_one _
    have hs : 0 ≤ s := by dsimp [s]; linarith [(le_div_iff₀ b.L_pos).mp hn]
    have hs' : s<b.L := by dsimp [s]; linarith [(div_lt_iff₀ b.L_pos).mp hn']
    have he : s+(n:ℝ)*b.L=t := by dsimp [s]; ring
    have hsq := fg9_square_integer_period b s n
    rw [he,ht] at hsq
    have hz : b.a s=0 := by nlinarith [hsq]
    have hs0 : s=0 := by
      by_contra hne
      exact (ne_of_gt (b.positive s ⟨lt_of_le_of_ne hs (Ne.symm hne),hs'⟩)) hz
    exact ⟨n,by dsimp [s] at hs0; linarith⟩
  · rintro ⟨n,rfl⟩
    have h := fg9_square_integer_period b 0 n
    rw [zero_add,b.a_zero] at h
    nlinarith [h]

/-- All real crossings are simple, including those with negative velocity. -/
theorem fg9_crossing_simple {C K lam : ℝ} (b : RadiationCycle C K lam) (s : ℝ) (hs : b.a s=0) :
    (b.v s)^2=C ∧ b.v s≠0 := by
  have h := b.friedmann s
  rw [hs] at h
  norm_num at h
  exact ⟨h,by intro hz; rw [hz] at h; norm_num at h; linarith [b.C_pos]⟩

/-- Fixed-phase bound for the Bardeen potential Phi=q/a^3.  All integer periods,
not only forward iterates, are included. -/
theorem fg9_positive_physical_bound {C K lam : ℝ} (b : RadiationCycle C K lam) (E s : ℝ)
    (hE : 0<E) (hs : b.a s≠0) (q r : ℝ → ℝ) (h : CycleRegular b E q r) :
    ∃ B : ℝ, ∀ n : ℤ, (q (s+(n:ℝ)*b.L)/(b.a (s+(n:ℝ)*b.L))^3)^2≤B := by
  let D := fun t => ampSq (b.a t) (b.v t) E
  let p := fun t => D t*r t+allEnergyL (b.a t) (b.v t) C K lam E*q t
  have hj (t : ℝ) := allEnergy_to_amplitude_jet b.a b.v q r C K lam E t (ne_of_gt b.C_pos) (ne_of_gt (ampSq_pos (b.a t) (b.v t) C K lam E b.C_pos hE (b.friedmann t))) (b.friedmann t) (b.da t) (b.dv t) (h.1 t) (h.2 t)
  let J := regularEnergy (phaseSq C K lam E) (D s) (q s) (p s)
  let B := J*(C+(E-K)^2/(4*lam))/phaseSq C K lam E
  refine ⟨B/(b.a s)^6,?_⟩
  intro n
  let t := s+(n:ℝ)*b.L
  have hB : (q t)^2≤B := (background_global_bound b.a b.v q p C K lam E s t b.C_pos b.lam_pos hE b.friedmann b.da b.dv (fun x => (hj x).1) (fun x => (hj x).2)).1
  have hsq : (b.a t)^2=(b.a s)^2 := fg9_square_integer_period b s n
  have h6 : (b.a t)^6=(b.a s)^6 := by calc
    (b.a t)^6 = ((b.a t)^2)^3 := by ring
    _ = ((b.a s)^2)^3 := by rw [hsq]
    _ = _ := by ring
  change (q t/(b.a t)^3)^2≤B/(b.a s)^6
  rw [div_pow, ← pow_mul]
  change (q t)^2/(b.a t)^6≤B/(b.a s)^6
  rw [h6]
  exact div_le_div_of_nonneg_right hB (by positivity)

/-- The physical mode ranges in the paper imply positive scalar energy. -/
theorem fg9_physical_energies (k n q : ℝ) (hk : 0<k) (hn : 3≤n) :
    0<k^2/3 ∧ 0<(n^2-1)/3 ∧ 0<(q^2+1)/3 := by
  refine ⟨by positivity,?_,by positivity⟩
  nlinarith

/-- Differential Bardeen reduction from the stated radiation perturbation equation.
This is a variable substitution, not a derivation of the Einstein field equations. -/
theorem fg9_bardeen_reduction (a v Phi psi : ℝ → ℝ) (C K lam E t : ℝ)
    (ha0 : a t≠0) (hF : (v t)^2=C-K*(a t)^2-lam*(a t)^4)
    (ha : HasDerivAt a (v t) t) (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t)
    (hPhi : HasDerivAt Phi (psi t) t)
    (hpsi : HasDerivAt psi (-4*(v t/a t)*psi t-(E+2*((-K*a t-2*lam*(a t)^3)*a t-(v t)^2)/(a t)^2+2*((v t/a t)^2-K))*Phi t) t) :
    let u := fun x => (a x)^2*Phi x
    let w := fun x => 2*a x*v x*Phi x+(a x)^2*psi x
    HasDerivAt u (w t) t ∧ HasDerivAt w (scalarV C lam E (a t)*u t) t := by
  dsimp only
  constructor
  · have h := (ha.pow 2).mul hPhi
    change HasDerivAt (fun x => (a x)^2*Phi x) _ t at h
    apply h.congr_deriv
    simp only [Pi.pow_apply]
    ring
  · have h := (((ha.mul hv).const_mul 2).mul hPhi).add ((ha.pow 2).mul hpsi)
    change HasDerivAt (fun x => 2*(a x*v x)*Phi x+(a x)^2*psi x) _ t at h
    have hf : (fun x => 2*(a x*v x)*Phi x+(a x)^2*psi x) =
        (fun x => 2*a x*v x*Phi x+(a x)^2*psi x) := by
      funext x
      ring
    rw [hf] at h
    apply h.congr_deriv
    simp only [Pi.mul_apply, Pi.pow_apply]
    calc
      _ = (2*(v t)^2+2*K*(a t)^2-E*(a t)^2)*Phi t := by
        field_simp [ha0]; ring
      _ = _ := by
        rw [hF]
        unfold scalarV
        field_simp [ha0]; ring

/-- The complex residue is a genuine punctured-neighbourhood limit. -/
theorem fg9_complex_residue (A Q : ℂ → ℂ) (s v : ℂ)
    (ha : HasDerivAt A v s) (ha0 : A s=0) (hv : v≠0) (hq : ContinuousAt Q s) :
    Tendsto (fun z => (z-s)*(Q z/A z)) (𝓝[≠] s) (𝓝 (Q s/v)) := by
  have hs : Tendsto (fun z => A z/(z-s)) (𝓝[≠] s) (𝓝 v) := by
    simpa only [slope_fun_def_field,ha0,sub_zero] using ha.tendsto_slope
  have hq' : Tendsto Q (𝓝[≠] s) (𝓝 (Q s)) := hq.mono_left nhdsWithin_le_nhds
  apply (hq'.div hs hv).congr'
  filter_upwards with z
  change Q z/(A z/(z-s))=(z-s)*(Q z/A z)
  rw [div_div_eq_mul_div,← mul_div_assoc,mul_comm (Q z) (z-s)]

end LemScalar

namespace LemScalar
open Filter Topology

/-- Translate the actual real-to-complex matching proof to every simple real zero.
The complex coordinate z is measured from the crossing s. -/
theorem fg9_all_crossings {C K lam : ℝ} (b : RadiationCycle C K lam) (E s : ℝ) (hs : b.a s=0)
    (q r : ℝ → ℝ) (h : CycleRegular b E q r) :
    ∃ A Q : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ AnalyticAt ℂ Q 0 ∧ MeromorphicAt (fun z => Q z/A z) 0 ∧
      (∀ᶠ (t : ℝ) in 𝓝 (0:ℝ), A (t:ℂ)=(b.a (t+s):ℂ) ∧ Q (t:ℂ)=(q (t+s):ℂ) ∧ Q (t:ℂ)/A (t:ℂ)=((q (t+s)/b.a (t+s):ℝ):ℂ)) := by
  let a := fun t : ℝ => b.a (t+s)
  let v := fun t : ℝ => b.v (t+s)
  let q' := fun t : ℝ => q (t+s)
  let r' := fun t : ℝ => r (t+s)
  have ha (t : ℝ) : HasDerivAt a (v t) t := by
    simpa [Function.comp_def,a,v] using (b.da (t+s)).comp t ((hasDerivAt_id t).add_const s)
  have hv (t : ℝ) : HasDerivAt v (-K*a t-2*lam*(a t)^3) t := by
    simpa [Function.comp_def,a,v] using (b.dv (t+s)).comp t ((hasDerivAt_id t).add_const s)
  have hq (t : ℝ) : HasDerivAt q' (allEnergyF (a t) (v t) C K E*q' t+(a t)^2*r' t) t := by
    simpa [Function.comp_def,a,v,q',r'] using (h.1 (t+s)).comp t ((hasDerivAt_id t).add_const s)
  have hr (t : ℝ) : HasDerivAt r' (-allEnergyB (a t) (v t) C K lam E*q' t-allEnergyF (a t) (v t) C K E*r' t) t := by
    simpa [Function.comp_def,a,v,q',r'] using (h.2 (t+s)).comp t ((hasDerivAt_id t).add_const s)
  have hF (t : ℝ) : (v t)^2=C-K*(a t)^2-lam*(a t)^4 := b.friedmann (t+s)
  have ha0 : a 0=0 := by simpa [a] using hs
  have hv2 : (v 0)^2=C := by simpa [v] using (fg9_crossing_simple b s hs).1
  have hv0 : v 0≠0 := by simpa [v] using (fg9_crossing_simple b s hs).2
  let D := fun t => ampSq (a t) (v t) E
  let p := fun t => D t*r' t+allEnergyL (a t) (v t) C K lam E*q' t
  have hD0 : D 0=C := by simp [D,ampSq,ha0,hv2]
  have hD : D 0≠0 := by rw [hD0]; exact ne_of_gt b.C_pos
  have hDc : ContinuousAt D 0 := (ampSq_deriv a v E K lam 0 (ha 0) (hv 0)).continuousAt
  have hDn : ∀ᶠ t in 𝓝 (0:ℝ), D t≠0 := hDc.eventually_ne hD
  have hj : ∀ᶠ t in 𝓝 (0:ℝ),
    let D := ampSq (a t) (v t) E
    let d := ampJet (a t) (v t) E K lam
    HasDerivAt a (v t) t ∧ HasDerivAt v (-K*a t-2*lam*(a t)^3) t ∧
    HasDerivAt q' (d/(2*D)*q' t+(a t)^2/D*p t) t ∧ HasDerivAt p (d/(2*D)*p t-phaseSq C K lam E*(a t)^2/D*q' t) t := by
    filter_upwards [hDn] with t ht
    have hh := allEnergy_to_amplitude_jet a v q' r' C K lam E t (ne_of_gt b.C_pos) ht (hF t) (ha t) (hv t) (hq t) (hr t)
    exact ⟨ha t,hv t,hh.1,hh.2⟩
  obtain ⟨A,V,Q,P,hA,_,hQ,_,hm,he⟩ := complex_crossing_matches_real a v q' p C K lam E ha0 hv0 hv2 hj
  refine ⟨A,Q,hA,hQ,hm,?_⟩
  filter_upwards [he] with t ht
  exact ⟨ht.1,ht.2.2.1,by rw [ht.1,ht.2.2.1]; norm_cast⟩

/-- A single end-to-end statement for all scalar Cauchy data and all crossings. -/
theorem fg9_scalar_canonical_meromorphic {C K lam : ℝ} (b : RadiationCycle C K lam) (E s u0 w0 : ℝ) (hs : b.a s≠0) :
    ∃ q r : ℝ → ℝ, CycleRegular b E q r ∧ q s/b.a s=u0 ∧
      allEnergyW (b.a s) (b.v s) (allEnergyF (b.a s) (b.v s) C K E) (q s) (r s)=w0 ∧
      (∀ t, b.a t≠0 → HasDerivAt (fun x => q x/b.a x) (allEnergyW (b.a t) (b.v t) (allEnergyF (b.a t) (b.v t) C K E) (q t) (r t)) t ∧
        HasDerivAt (fun x => allEnergyW (b.a x) (b.v x) (allEnergyF (b.a x) (b.v x) C K E) (q x) (r x)) (scalarV C lam E (b.a t)*(q t/b.a t)) t) ∧
      (∀ Q R : ℝ → ℝ, CycleRegular b E Q R → Q s/b.a s=u0 →
        allEnergyW (b.a s) (b.v s) (allEnergyF (b.a s) (b.v s) C K E) (Q s) (R s)=w0 → ∀ t, Q t=q t ∧ R t=r t) ∧
      (∀ t, b.a t=0 → ∃ A Q : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ AnalyticAt ℂ Q 0 ∧ MeromorphicAt (fun z => Q z/A z) 0 ∧
        (∀ᶠ (x : ℝ) in 𝓝 (0:ℝ), A (x:ℂ)=(b.a (x+t):ℂ) ∧ Q (x:ℂ)=(q (x+t):ℂ) ∧ Q (x:ℂ)/A (x:ℂ)=((q (x+t)/b.a (x+t):ℝ):ℂ))) := by
  obtain ⟨q,r,h,hu,hw,hd,hn⟩ := fg9_scalar_canonical_cauchy b E s u0 w0 hs
  exact ⟨q,r,h,hu,hw,hd,hn,fun t ht => fg9_all_crossings b E t ht q r h⟩

/-- The monodromy action on the scalar Cauchy frame, together with its uniform
physical bound, follows for the same global canonical solution. -/
theorem fg9_positive_stability {C K lam : ℝ} (b : RadiationCycle C K lam) (E s : ℝ)
    (hE : 0<E) (hs : b.a s≠0) (q r : ℝ → ℝ) (h : CycleRegular b E q r) :
    let D := fun t => ampSq (b.a t) (b.v t) E
    let p := fun t => D t*r t+allEnergyL (b.a t) (b.v t) C K lam E*q t
    let nu := Real.sqrt (phaseSq C K lam E)
    let T := cycleAngle D b.a nu 0 b.L
    (q (s+b.L)/b.a (s+b.L)=(-q s*Real.cos T-p s/nu*Real.sin T)/b.a s) ∧
    (scalarW (b.a (s+b.L)) (b.v (s+b.L)) C lam (D (s+b.L)) (q (s+b.L)) (p (s+b.L)) =
      scalarW (b.a s) (b.v s) C lam (D s) (-q s*Real.cos T-p s/nu*Real.sin T) (-p s*Real.cos T+nu*q s*Real.sin T)) ∧
    (∃ B : ℝ, ∀ n : ℤ, (q (s+(n:ℝ)*b.L)/(b.a (s+(n:ℝ)*b.L))^3)^2≤B) := by
  dsimp only
  let D := fun t => ampSq (b.a t) (b.v t) E
  let p := fun t => D t*r t+allEnergyL (b.a t) (b.v t) C K lam E*q t
  have hj (t : ℝ) := allEnergy_to_amplitude_jet b.a b.v q r C K lam E t (ne_of_gt b.C_pos) (ne_of_gt (ampSq_pos (b.a t) (b.v t) C K lam E b.C_pos hE (b.friedmann t))) (b.friedmann t) (b.da t) (b.dv t) (h.1 t) (h.2 t)
  have hm := background_scalar_period b.a b.v q p C K lam E b.L s b.C_pos b.lam_pos hE b.friedmann b.da b.dv b.anti (fun t => (hj t).1) (fun t => (hj t).2)
  exact ⟨hm.1,hm.2,fg9_positive_physical_bound b E s hE hs q r h⟩

end LemScalar

#print axioms LemScalar.fg9_inverse_shear_algebra
#print axioms LemScalar.fg9_amplitude_to_allEnergy
#print axioms LemScalar.fg9_regular_exists
#print axioms LemScalar.fg9_regular_unique
#print axioms LemScalar.fg9_scalar_canonical_cauchy
#print axioms LemScalar.fg9_square_periodic
#print axioms LemScalar.fg9_square_integer_period
#print axioms LemScalar.fg9_zero_lattice
#print axioms LemScalar.fg9_crossing_simple
#print axioms LemScalar.fg9_positive_physical_bound
#print axioms LemScalar.fg9_physical_energies
#print axioms LemScalar.fg9_bardeen_reduction
#print axioms LemScalar.fg9_complex_residue
#print axioms LemScalar.fg9_all_crossings
#print axioms LemScalar.fg9_scalar_canonical_meromorphic
#print axioms LemScalar.fg9_positive_stability


/-! H1: local complex Frobenius closure and the elliptic spectral correspondence.
All declarations of the certified FG10 file are retained byte for byte. -/
namespace LemScalar
open Filter Topology

/-- Factor a holomorphic germ at a zero using the analytic divided difference. -/
theorem h1_analytic_factor (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0) :
    ∃ B : ℂ → ℂ, AnalyticAt ℂ B 0 ∧ B 0 = deriv f 0 ∧ ∀ z, f z = z*B z := by
  have he := (Complex.analyticAt_iff_eventually_differentiableAt).1 hf
  have hmem : {z : ℂ | DifferentiableAt ℂ f z} ∈ 𝓝 (0:ℂ) := he
  have hd : DifferentiableOn ℂ f {z : ℂ | DifferentiableAt ℂ f z} :=
    fun z hz => hz.differentiableWithinAt
  have hb := (Complex.differentiableOn_dslope hmem).2 hd
  have han : AnalyticAt ℂ (dslope f 0) 0 := by
    apply (Complex.analyticAt_iff_eventually_differentiableAt).2
    obtain ⟨U,hU,hUo,h0U⟩ := mem_nhds_iff.1 hmem
    filter_upwards [hUo.mem_nhds h0U] with z hz
    exact (hb z (hU hz)).differentiableAt (Filter.mem_of_superset (hUo.mem_nhds hz) hU)
  refine ⟨dslope f 0, han, dslope_same f 0, ?_⟩
  intro z
  have h := sub_smul_dslope f 0 z
  simpa only [sub_zero, h0, smul_eq_mul] using h.symm

/-- Cancel a power of the local coordinate in a punctured neighbourhood, then
pass to its centre by continuity. No nonvanishing hypothesis at the centre. -/
theorem h1_cancel_power_at_zero (f g : ℂ → ℂ) (n : ℕ)
    (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    (he : ∀ᶠ z in 𝓝 (0:ℂ), z^n*f z=z^n*g z) : f 0=g 0 := by
  have he' : ∀ᶠ z in 𝓝[≠] (0:ℂ), z^n*f z=z^n*g z :=
    he.filter_mono nhdsWithin_le_nhds
  have heq : f =ᶠ[𝓝[≠] (0:ℂ)] g := by
    filter_upwards [he', self_mem_nhdsWithin] with z hz hn
    have hn' : z ≠ 0 := by simpa using hn
    exact mul_left_cancel₀ (pow_ne_zero n hn') hz
  have ht : Tendsto f (𝓝[≠] (0:ℂ)) (𝓝 (f 0)) := hf.mono_left nhdsWithin_le_nhds
  have ht' : Tendsto g (𝓝[≠] (0:ℂ)) (𝓝 (g 0)) := hg.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique ht (ht'.congr' heq.symm)

/-- The exact cubic leading coefficient of a regular first-order germ.
This includes a nonconstant integrating factor, without assuming a Taylor jet. -/
theorem h1_regular_cubic (Q H g : ℂ → ℂ) (hQ : AnalyticAt ℂ Q 0)
    (hH : AnalyticAt ℂ H 0) (hg : AnalyticAt ℂ g 0) (hQ0 : Q 0=0)
    (hQ' : ∀ᶠ z in 𝓝 (0:ℂ), HasDerivAt Q (H z*Q z+z^2*g z) z) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ G 0=g 0/3 ∧ ∀ z, Q z=z^3*G z := by
  have hzero := Filter.Eventually.self_of_nhds hQ'
  have hd0 : deriv Q 0=0 := by
    rw [hzero.deriv,hQ0]
    ring
  obtain ⟨B,hB,hB0,hBQ⟩ := h1_analytic_factor Q hQ hQ0
  have hBz : B 0=0 := hB0.trans hd0
  obtain ⟨F,hF,_,hBF⟩ := h1_analytic_factor B hB hBz
  have hQF (z : ℂ) : Q z=z^2*F z := by rw [hBQ z,hBF z]; ring
  have hQFe : Q = (fun z => z^2*F z) := funext hQF
  let U := fun z : ℂ => 2*F z+z*deriv F z
  let W := fun z : ℂ => z*(H z*F z+g z)
  have hU : ContinuousAt U 0 := ((analyticAt_const.mul hF).add (analyticAt_id.mul hF.deriv)).continuousAt
  have hW : ContinuousAt W 0 := (analyticAt_id.mul ((hH.mul hF).add hg)).continuousAt
  have hFd := (Complex.analyticAt_iff_eventually_differentiableAt).1 hF
  have hF0 : F 0=0 := by
    have he : ∀ᶠ z in 𝓝 (0:ℂ), z^1*U z=z^1*W z := by
      filter_upwards [hQ',hFd] with z hz hf
      have hh : HasDerivAt Q (2*z*F z+z^2*deriv F z) z := by
        rw [hQFe]
        exact (((hasDerivAt_id z).pow 2).mul hf.hasDerivAt).congr_deriv (by norm_num)
      have hEq := hh.unique hz
      rw [hQF z] at hEq
      dsimp [U,W]
      linear_combination hEq
    have h := h1_cancel_power_at_zero U W 1 hU hW he
    dsimp [U,W] at h
    linear_combination h/2
  obtain ⟨G,hG,_,hFG⟩ := h1_analytic_factor F hF hF0
  have hQG (z : ℂ) : Q z=z^3*G z := by rw [hQF z,hFG z]; ring
  have hQGe : Q = (fun z => z^3*G z) := funext hQG
  let U3 := fun z : ℂ => 3*G z+z*deriv G z
  let W3 := fun z : ℂ => z*H z*G z+g z
  have hU3 : ContinuousAt U3 0 := ((analyticAt_const.mul hG).add (analyticAt_id.mul hG.deriv)).continuousAt
  have hW3 : ContinuousAt W3 0 := (((analyticAt_id.mul hH).mul hG).add hg).continuousAt
  have hGd := (Complex.analyticAt_iff_eventually_differentiableAt).1 hG
  have he3 : ∀ᶠ z in 𝓝 (0:ℂ), z^2*U3 z=z^2*W3 z := by
    filter_upwards [hQ',hGd] with z hz hf
    have hh : HasDerivAt Q (3*z^2*G z+z^3*deriv G z) z := by
      rw [hQGe]
      exact (((hasDerivAt_id z).pow 3).mul hf.hasDerivAt).congr_deriv (by norm_num)
    have hEq := hh.unique hz
    rw [hQG z] at hEq
    dsimp [U3,W3]
    linear_combination hEq
  have he0 := h1_cancel_power_at_zero U3 W3 2 hU3 hW3 he3
  refine ⟨G,hG,?_,hQG⟩
  dsimp [U3,W3] at he0
  linear_combination he0/3

/-- Holomorphic regular branch at a simple crossing: u=z² times an analytic
function with the exact coefficient p0/(3v0). The coefficient is complex,
not merely a real-axis limit. -/
theorem h1_complex_regular_branch (A V Q P : ℂ → ℂ) (E K lam v0 : ℂ)
    (hA : AnalyticAt ℂ A 0) (hV : AnalyticAt ℂ V 0) (hQ : AnalyticAt ℂ Q 0)
    (hP : AnalyticAt ℂ P 0) (hA0 : A 0=0) (hV0 : V 0=v0) (hv0 : v0≠0)
    (hAd : HasDerivAt A v0 0) (hQ0 : Q 0=0)
    (hQ' : ∀ᶠ z in 𝓝 (0:ℂ),
      HasDerivAt Q (complexAmpJet (A z) (V z) E K lam/(2*complexAmpSq (A z) (V z) E)*Q z+
        (A z)^2/complexAmpSq (A z) (V z) E*P z) z) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ G 0=P 0/(3*v0) ∧
      (∀ᶠ z in 𝓝 (0:ℂ), Q z/A z=z^2*G z) := by
  obtain ⟨B,hB,hB0,hAB⟩ := h1_analytic_factor A hA hA0
  have hBv : B 0=v0 := hB0.trans hAd.deriv
  let D := fun z => complexAmpSq (A z) (V z) E
  let d := fun z => complexAmpJet (A z) (V z) E K lam
  have hD : AnalyticAt ℂ D 0 := (hV.pow 2).add (analyticAt_const.mul (hA.pow 2))
  have hd : AnalyticAt ℂ d 0 := by
    unfold d complexAmpJet
    exact (((analyticAt_const.mul hA).mul hV).mul (analyticAt_const.sub (analyticAt_const.mul (hA.pow 2))))
  have hD0 : D 0=v0^2 := by simp [D,complexAmpSq,hA0,hV0]
  have hDn : D 0≠0 := by rw [hD0]; exact pow_ne_zero 2 hv0
  let H := fun z => d z/(2*D z)
  let g := fun z => (B z)^2/D z*P z
  have hH : AnalyticAt ℂ H 0 := hd.div (analyticAt_const.mul hD) (mul_ne_zero (by norm_num) hDn)
  have hg : AnalyticAt ℂ g 0 := ((hB.pow 2).div hD hDn).mul hP
  have hqj : ∀ᶠ z in 𝓝 (0:ℂ), HasDerivAt Q (H z*Q z+z^2*g z) z := by
    filter_upwards [hQ'] with z hz
    apply hz.congr_deriv
    change H z*Q z+(A z)^2/D z*P z=H z*Q z+z^2*g z
    rw [hAB z]
    dsimp only [g]
    ring
  obtain ⟨F,hF,hF0,hQF⟩ := h1_regular_cubic Q H g hQ hH hg hQ0 hqj
  have hb0 : B 0≠0 := by rw [hBv]; exact hv0
  refine ⟨fun z => F z/B z,hF.div hB hb0,?_,?_⟩
  · change F 0/B 0=P 0/(3*v0)
    rw [hF0,hBv]
    dsimp only [g]
    rw [hBv,hD0]
    field_simp [hv0]
  · filter_upwards [hB.continuousAt.eventually_ne hb0] with z hz
    rw [hQF z,hAB z]
    by_cases he : z=0
    · simp [he]
    · field_simp [he,hz]

/-- The complex regular branch exists for every spectral parameter and every
regular initial momentum at a simple Friedmann zero. -/
theorem h1_complex_regular_branch_exists (C K lam E v0 p0 : ℂ)
    (hv0 : v0≠0) (hC : v0^2=C) :
    ∃ A V Q P G : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ AnalyticAt ℂ V 0 ∧ AnalyticAt ℂ Q 0 ∧
      AnalyticAt ℂ P 0 ∧ AnalyticAt ℂ G 0 ∧ A 0=0 ∧ V 0=v0 ∧ Q 0=0 ∧ P 0=p0 ∧
      G 0=p0/(3*v0) ∧ (∀ᶠ z in 𝓝 (0:ℂ), Q z/A z=z^2*G z) ∧
      (∀ᶠ z in 𝓝 (0:ℂ), z≠0 → A z≠0 ∧
        HasDerivAt (fun w => Q w/A w) (complexScalarW (A z) (V z) C lam (complexAmpSq (A z) (V z) E) (Q z) (P z)) z ∧
        HasDerivAt (fun w => complexScalarW (A w) (V w) C lam (complexAmpSq (A w) (V w) E) (Q w) (P w))
          (complexScalarV C lam E (A z)*(Q z/A z)) z) := by
  obtain ⟨A,V,Q,P,hA,hV,hQ,hP,hA0,hV0,hQ0,hP0,_,hj⟩ := complex_regular_crossing_exists C K lam E v0 0 p0 hv0 hC
  have h0 := Filter.Eventually.self_of_nhds hj
  have ha0 : HasDerivAt A v0 0 := by simpa only [hV0] using h0.1
  have hqj : ∀ᶠ z in 𝓝 (0:ℂ), HasDerivAt Q (complexAmpJet (A z) (V z) E K lam/(2*complexAmpSq (A z) (V z) E)*Q z+
       (A z)^2/complexAmpSq (A z) (V z) E*P z) z := by
    filter_upwards [hj] with z hz
    dsimp only at hz
    exact hz.2.2.2.2.1
  obtain ⟨G,hG,hG0,hGQ⟩ := h1_complex_regular_branch A V Q P E K lam v0 hA hV hQ hP hA0 hV0 hv0 ha0 hQ0 hqj
  have hGv : G 0=p0/(3*v0) := by rw [hG0,hP0]
  obtain ⟨B,hB,hB0,hAB⟩ := h1_analytic_factor A hA hA0
  have hBv : B 0=v0 := hB0.trans ha0.deriv
  have hBn : B 0≠0 := by rw [hBv]; exact hv0
  refine ⟨A,V,Q,P,G,hA,hV,hQ,hP,hG,hA0,hV0,hQ0,hP0,hGv,hGQ,?_⟩
  filter_upwards [hj,hB.continuousAt.eventually_ne hBn] with z hz hb
  intro hn
  dsimp only at hz
  have ha : A z≠0 := by rw [hAB z]; exact mul_ne_zero hn hb
  refine ⟨ha,?_⟩
  exact complex_regular_to_scalar A V Q P C K lam E z ha hz.2.2.2.1 hz.2.2.1 hz.1 hz.2.1 hz.2.2.2.2.1 hz.2.2.2.2.2

/-- The moving tensor divisor is sent to the moving scalar divisor by the
same rational curve map, not only by an abstract polynomial identity. -/
theorem h1_isogeny_moving_divisor (a v C K lam : ℂ) (ha : a≠0) (hl : lam≠0)
    (hF : v^2=C-K*a^2-lam*a^4) :
    let x := lam*a^2
    let y := Complex.I*lam*a*v
    let X := x+K-C*lam/x
    let Y := y*(1+C*lam/x^2)
    y^2=x*(x^2+K*x-C*lam) ∧ X= -v^2/a^2 ∧
      Y=Complex.I*v*(lam*a+C/a^3) ∧
      Y^2=X*(X^2-2*K*X+K^2+4*C*lam) := by
  dsimp only
  have hx : lam*a^2≠0 := mul_ne_zero hl (pow_ne_zero 2 ha)
  have hy : (Complex.I*lam*a*v)^2=(lam*a^2)*((lam*a^2)^2+K*(lam*a^2)-C*lam) := by
    calc
      _ = Complex.I^2*lam^2*a^2*v^2 := by ring
      _ = _ := by rw [Complex.I_sq,hF]; ring
  refine ⟨hy,?_,?_,fg6_isogeny_affine (lam*a^2) (Complex.I*lam*a*v) C K lam hx hy⟩
  · rw [hF]
    field_simp [ha,hl]; ring
  · field_simp [ha,hl]

/-- Pullback of the differential along a genuinely differentiable curve map. -/
theorem h1_isogeny_derivative (x : ℂ → ℂ) (t dx K B : ℂ)
    (hx : x t≠0) (hd : HasDerivAt x dx t) :
    HasDerivAt (fun z => x z+K+B/x z) ((1-B/(x t)^2)*dx) t := by
  apply ((hd.add_const K).add ((hasDerivAt_const t B).div hd hx)).congr_deriv
  field_simp [hx]; ring

/-- Equality of invariant differentials wherever both affine y-coordinates
are nonzero. This is not an equality of quasi-momentum differentials. -/
theorem h1_isogeny_invariant_differential (x y dx B : ℂ) (hy : y≠0)
    (hY : y*(1-B/x^2)≠0) :
    ((1-B/x^2)*dx)/(y*(1-B/x^2))=dx/y := by
  apply (div_eq_div_iff hY hy).2
  ring

/-- Generic fibre equation: the two x-coordinates are related by x↦B/x. -/
theorem h1_isogeny_fibre_x (x z K B : ℂ) (hx : x≠0) (hz : z≠0) :
    x+K+B/x=z+K+B/z ↔ x=z ∨ x*z=B := by
  constructor
  · intro h
    have hh : (x-z)*(x*z-B)=0 := by
      field_simp [hx,hz] at h
      linear_combination h
    rcases mul_eq_zero.mp hh with hh | hh
    · exact Or.inl (sub_eq_zero.mp hh)
    · exact Or.inr (sub_eq_zero.mp hh)
  · rintro (rfl | h)
    · rfl
    · field_simp [hx,hz]
      linear_combination (x-z)*h

/-- The nontrivial deck transform preserves the cubic and both image
coordinates. In the elliptic group it is translation by (0,0). -/
theorem h1_isogeny_deck (x y K B : ℂ) (hx : x≠0) (hB : B≠0)
    (hy : y^2=x*(x^2+K*x+B)) :
    let z := B/x
    let w := -B*y/x^2
    w^2=z*(z^2+K*z+B) ∧ z+K+B/z=x+K+B/x ∧
      w*(1-B/z^2)=y*(1-B/x^2) ∧ B/z=x ∧ -B*w/z^2=y := by
  dsimp only
  have hz : B/x≠0 := div_ne_zero hB hx
  refine ⟨?_,?_,?_,?_,?_⟩
  · calc
      _ = B^2*y^2/x^4 := by ring
      _ = _ := by rw [hy]; field_simp [hx]; ring
  · field_simp [hx,hB,hz]; ring
  · field_simp [hx,hB,hz]; ring
  · field_simp [hx,hB,hz]
  · field_simp [hx,hB,hz]

/-- The dual quotient, followed by the standard scaling, has the x-coordinate
of the elliptic doubling law. This is an affine identity away from denominators. -/
theorem h1_isogeny_dual_x (x y K B : ℂ) (hx : x≠0) (hy0 : y≠0)
    (hy : y^2=x*(x^2+K*x+B)) :
    let X := x+K+B/x
    (X-2*K+(K^2-4*B)/X)/4=(x^2-B)^2/(4*y^2) := by
  dsimp only
  have hp : x^2+K*x+B≠0 := by
    intro h
    have he : y^2=0 := by rw [hy,h,mul_zero]
    exact (pow_ne_zero 2 hy0) he
  have he : x+K+B/x=y^2/x^2 := by rw [hy]; field_simp [hx]
  rw [he,hy]
  have hp' : x*K+x^2+B≠0 := by rwa [show x*K+x^2+B=x^2+K*x+B by ring]
  field_simp [hx,hp,hp']
  ring_nf
  linear_combination (-(x^2-x*K+B)) * (mul_inv_cancel₀ hp')

/-- Both cubic discriminants are nonzero for every admissible real background. -/
theorem h1_spectral_discriminants (K C lam : ℝ) (hC : 0<C) (hl : 0<lam) :
    16*(C*lam)^2*(K^2+4*C*lam)>0 ∧
      16*(K^2+4*C*lam)^2*(-16*C*lam)<0 := by
  have hp : 0<C*lam := mul_pos hC hl
  have hq : 0<K^2+4*C*lam := by nlinarith [sq_nonneg K]
  constructor
  · positivity
  · exact mul_neg_of_pos_of_neg (by positivity) (by nlinarith [hp])

end LemScalar

namespace LemScalar

/-- Differential Schrödinger expression on an open regular set. -/
noncomputable def h1Schrodinger (V f : ℝ → ℝ) : ℝ → ℝ :=
  fun t => -deriv (deriv f) t+V t*f t

/-- Stationary KdV third-order differential expression. -/
noncomputable def h1Lax (K : ℝ) (V f : ℝ → ℝ) : ℝ → ℝ :=
  fun t => deriv (deriv (deriv f)) t-(3*V t/2-K)*deriv f t-3*deriv V t/4*f t

/-- Actual operator commutator on an open set. All derivatives are derivatives
of functions; the hypotheses are local differentiability chains, not free jets.
No claim about closed unbounded operator domains is involved. -/
theorem h1_lax_commutator (V V1 V2 V3 f f1 f2 f3 f4 f5 : ℝ → ℝ)
    (K : ℝ) (U : Set ℝ) (hU : IsOpen U)
    (hV : ∀ t ∈ U, HasDerivAt V (V1 t) t)
    (hV1 : ∀ t ∈ U, HasDerivAt V1 (V2 t) t)
    (hV2 : ∀ t ∈ U, HasDerivAt V2 (V3 t) t)
    (hf : ∀ t ∈ U, HasDerivAt f (f1 t) t)
    (hf1 : ∀ t ∈ U, HasDerivAt f1 (f2 t) t)
    (hf2 : ∀ t ∈ U, HasDerivAt f2 (f3 t) t)
    (hf3 : ∀ t ∈ U, HasDerivAt f3 (f4 t) t)
    (hf4 : ∀ t ∈ U, HasDerivAt f4 (f5 t) t) :
    Set.EqOn (fun t => h1Lax K V (h1Schrodinger V f) t-h1Schrodinger V (h1Lax K V f) t)
      (fun t => (V3 t/4-(3*V t/2-K)*V1 t)*f t) U := by
  have eV : Set.EqOn (deriv V) V1 U := fun t ht => (hV t ht).deriv
  have ef : Set.EqOn (deriv f) f1 U := fun t ht => (hf t ht).deriv
  have ef2 : Set.EqOn (deriv (deriv f)) f2 U := fun t ht => ((ef.deriv hU) ht).trans (hf1 t ht).deriv
  have ef3 : Set.EqOn (deriv (deriv (deriv f))) f3 U := fun t ht => ((ef2.deriv hU) ht).trans (hf2 t ht).deriv
  let l := fun t => -f2 t+V t*f t
  let l1 := fun t => -f3 t+V1 t*f t+V t*f1 t
  let l2 := fun t => -f4 t+V2 t*f t+2*V1 t*f1 t+V t*f2 t
  let l3 := fun t => -f5 t+V3 t*f t+3*V2 t*f1 t+3*V1 t*f2 t+V t*f3 t
  let c := fun t => 3*V t/2-K
  let p := fun t => f3 t-c t*f1 t-3*V1 t/4*f t
  let p1 := fun t => f4 t-c t*f2 t-9*V1 t/4*f1 t-3*V2 t/4*f t
  let p2 := fun t => f5 t-c t*f3 t-15*V1 t/4*f2 t-3*V2 t*f1 t-3*V3 t/4*f t
  have hc (t : ℝ) (ht : t∈U) : HasDerivAt c (3*V1 t/2) t := by
    exact (((hV t ht).const_mul 3).div_const 2).sub_const K
  have hl : Set.EqOn (h1Schrodinger V f) l U := by
    intro t ht
    simp only [h1Schrodinger,l,ef2 ht]
  have hp : Set.EqOn (h1Lax K V f) p U := by
    intro t ht
    simp only [h1Lax,p,c,ef3 ht,ef ht,eV ht]
  have hl1 : Set.EqOn (deriv (h1Schrodinger V f)) l1 U := by
    intro t ht
    rw [hl.deriv hU ht]
    have hd := (hf2 t ht).neg.add ((hV t ht).mul (hf t ht))
    change HasDerivAt l _ t at hd
    exact (hd.congr_deriv (by dsimp [l1]; ring)).deriv
  have hl2 : Set.EqOn (deriv (deriv (h1Schrodinger V f))) l2 U := by
    intro t ht
    rw [hl1.deriv hU ht]
    have hd := (((hf3 t ht).neg.add ((hV1 t ht).mul (hf t ht))).add ((hV t ht).mul (hf1 t ht)))
    change HasDerivAt l1 _ t at hd
    exact (hd.congr_deriv (by dsimp [l2]; ring)).deriv
  have hl3 : Set.EqOn (deriv (deriv (deriv (h1Schrodinger V f)))) l3 U := by
    intro t ht
    rw [hl2.deriv hU ht]
    have hd := ((((hf4 t ht).neg.add ((hV2 t ht).mul (hf t ht))).add (((hV1 t ht).mul (hf1 t ht)).const_mul 2)).add ((hV t ht).mul (hf2 t ht)))
    have hfun : (fun x => -f4 x+V2 x*f x+2*(V1 x*f1 x)+V x*f2 x)=l2 := by
      funext x
      dsimp [l2]
      ring
    change HasDerivAt (fun x => -f4 x+V2 x*f x+2*(V1 x*f1 x)+V x*f2 x) _ t at hd
    rw [hfun] at hd
    exact (hd.congr_deriv (by dsimp [l3]; ring)).deriv
  have hp1 : Set.EqOn (deriv (h1Lax K V f)) p1 U := by
    intro t ht
    rw [hp.deriv hU ht]
    have hd := ((hf3 t ht).sub ((hc t ht).mul (hf1 t ht))).sub ((((hV1 t ht).const_mul 3).div_const 4).mul (hf t ht))
    change HasDerivAt p _ t at hd
    exact (hd.congr_deriv (by dsimp [p1]; ring)).deriv
  have hp2 : Set.EqOn (deriv (deriv (h1Lax K V f))) p2 U := by
    intro t ht
    rw [hp1.deriv hU ht]
    have hd := (((hf4 t ht).sub ((hc t ht).mul (hf2 t ht))).sub ((((hV1 t ht).const_mul 9).div_const 4).mul (hf1 t ht))).sub ((((hV2 t ht).const_mul 3).div_const 4).mul (hf t ht))
    change HasDerivAt p1 _ t at hd
    exact (hd.congr_deriv (by dsimp [p2]; ring)).deriv
  intro t ht
  -- use the proven identities before expanding the operators further
  change deriv (deriv (deriv (h1Schrodinger V f))) t-(3*V t/2-K)*deriv (h1Schrodinger V f) t-3*deriv V t/4*h1Schrodinger V f t -
    (-deriv (deriv (h1Lax K V f)) t+V t*h1Lax K V f t)=_
  rw [hl3 ht,hl1 ht,eV ht,hl ht,hp2 ht,hp ht]
  dsimp [l,l1,l3,p,p2,c]
  ring

end LemScalar

namespace LemScalar

/-- Commutation as differential expressions under the stationary KdV equation. -/
theorem h1_stationary_commutation (V V1 V2 V3 f f1 f2 f3 f4 f5 : ℝ → ℝ)
    (K : ℝ) (U : Set ℝ) (hU : IsOpen U)
    (hV : ∀ t ∈ U, HasDerivAt V (V1 t) t)
    (hV1 : ∀ t ∈ U, HasDerivAt V1 (V2 t) t)
    (hV2 : ∀ t ∈ U, HasDerivAt V2 (V3 t) t)
    (hf : ∀ t ∈ U, HasDerivAt f (f1 t) t)
    (hf1 : ∀ t ∈ U, HasDerivAt f1 (f2 t) t)
    (hf2 : ∀ t ∈ U, HasDerivAt f2 (f3 t) t)
    (hf3 : ∀ t ∈ U, HasDerivAt f3 (f4 t) t)
    (hf4 : ∀ t ∈ U, HasDerivAt f4 (f5 t) t)
    (hKdV : ∀ t ∈ U, V3 t-6*V t*V1 t+4*K*V1 t=0) :
    Set.EqOn (h1Lax K V (h1Schrodinger V f)) (h1Schrodinger V (h1Lax K V f)) U := by
  intro t ht
  have h := h1_lax_commutator V V1 V2 V3 f f1 f2 f3 f4 f5 K U hU hV hV1 hV2 hf hf1 hf2 hf3 hf4 ht
  change h1Lax K V (h1Schrodinger V f) t-h1Schrodinger V (h1Lax K V f) t=(V3 t/4-(3*V t/2-K)*V1 t)*f t at h
  have hz : V3 t/4-(3*V t/2-K)*V1 t=0 := by linear_combination (hKdV t ht)/4
  rw [hz,zero_mul] at h
  exact sub_eq_zero.mp h

/-- Differentiated tensor potential jets, tied to actual functions. -/
theorem h1_tensor_potential_jets (a v : ℝ → ℝ) (K lam t : ℝ)
    (ha : HasDerivAt a (v t) t) (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t) :
    let V := fun x => -2*lam*(a x)^2
    let V1 := fun x => -4*lam*a x*v x
    let V2 := fun x => 4*K*(a x)^2*lam+8*(a x)^4*lam^2-4*lam*(v x)^2
    let V3 := fun x => 16*K*a x*lam*v x+48*(a x)^3*lam^2*v x
    HasDerivAt V (V1 t) t ∧ HasDerivAt V1 (V2 t) t ∧ HasDerivAt V2 (V3 t) t := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · exact ((ha.pow 2).const_mul (-2*lam)).congr_deriv (by ring)
  · have h := (ha.mul hv).const_mul (-4*lam)
    have hf : (fun x => -4*lam*(a x*v x))=(fun x => -4*lam*a x*v x) := by funext x; ring
    change HasDerivAt (fun x => -4*lam*(a x*v x)) _ t at h
    rw [hf] at h
    exact h.congr_deriv (by ring)
  · have h := (((ha.pow 2).const_mul (4*K*lam)).add ((ha.pow 4).const_mul (8*lam^2))).sub ((hv.pow 2).const_mul (4*lam))
    have hf : (fun x => (4*K*lam)*(a x)^2+(8*lam^2)*(a x)^4-4*lam*(v x)^2) =
      (fun x => 4*K*(a x)^2*lam+8*(a x)^4*lam^2-4*lam*(v x)^2) := by funext x; ring
    change HasDerivAt (fun x => (4*K*lam)*(a x)^2+(8*lam^2)*(a x)^4-4*lam*(v x)^2) _ t at h
    rw [hf] at h
    exact h.congr_deriv (by norm_num; ring)

/-- Differentiated scalar potential jets on the regular open set. -/
theorem h1_scalar_potential_jets (a v : ℝ → ℝ) (C K lam t : ℝ) (ha0 : a t≠0)
    (ha : HasDerivAt a (v t) t) (hv : HasDerivAt v (-K*a t-2*lam*(a t)^3) t) :
    let V := fun x => 2*C/(a x)^2-2*lam*(a x)^2
    let V1 := fun x => -4*C*v x/(a x)^3-4*lam*a x*v x
    let V2 := fun x => 4*C*K/(a x)^2+8*C*lam+12*C*(v x)^2/(a x)^4+4*K*(a x)^2*lam+8*(a x)^4*lam^2-4*lam*(v x)^2
    let V3 := fun x => -32*C*K*v x/(a x)^3-48*C*lam*v x/a x-48*C*(v x)^3/(a x)^5+16*K*a x*lam*v x+48*(a x)^3*lam^2*v x
    HasDerivAt V (V1 t) t ∧ HasDerivAt V1 (V2 t) t ∧ HasDerivAt V2 (V3 t) t := by
  dsimp only
  have hT := h1_tensor_potential_jets a v K lam t ha hv
  have h2 := (hasDerivAt_const t (2*C)).div (ha.pow 2) (pow_ne_zero 2 ha0)
  have h3 := (hv.const_mul (-4*C)).div (ha.pow 3) (pow_ne_zero 3 ha0)
  have h4 := (((hasDerivAt_const t (4*C*K)).div (ha.pow 2) (pow_ne_zero 2 ha0)).add_const (8*C*lam)).add
    (((hv.pow 2).const_mul (12*C)).div (ha.pow 4) (pow_ne_zero 4 ha0))
  refine ⟨?_,?_,?_⟩
  · have h := h2.add hT.1
    have hf : (fun x => 2*C/(a x)^2+(-2*lam*(a x)^2))=(fun x => 2*C/(a x)^2-2*lam*(a x)^2) := by funext x; ring
    change HasDerivAt (fun x => 2*C/(a x)^2+(-2*lam*(a x)^2)) _ t at h
    rw [hf] at h
    exact h.congr_deriv (by simp only [Pi.pow_apply]; field_simp [ha0]; ring)
  · have h := h3.add hT.2.1
    have hf : (fun x => -4*C*v x/(a x)^3+(-4*lam*a x*v x))=(fun x => -4*C*v x/(a x)^3-4*lam*a x*v x) := by funext x; ring
    change HasDerivAt (fun x => -4*C*v x/(a x)^3+(-4*lam*a x*v x)) _ t at h
    rw [hf] at h
    exact h.congr_deriv (by simp only [Pi.pow_apply]; field_simp [ha0]; ring)
  · have h := h4.add hT.2.2
    have hf : (fun x => (4*C*K/(a x)^2+8*C*lam+12*C*(v x)^2/(a x)^4)+
       (4*K*(a x)^2*lam+8*(a x)^4*lam^2-4*lam*(v x)^2))=
      (fun x => 4*C*K/(a x)^2+8*C*lam+12*C*(v x)^2/(a x)^4+4*K*(a x)^2*lam+8*(a x)^4*lam^2-4*lam*(v x)^2) := by funext x; ring
    change HasDerivAt (fun x => (4*C*K/(a x)^2+8*C*lam+12*C*(v x)^2/(a x)^4)+
       (4*K*(a x)^2*lam+8*(a x)^4*lam^2-4*lam*(v x)^2)) _ t at h
    rw [hf] at h
    exact h.congr_deriv (by simp only [Pi.pow_apply]; field_simp [ha0]; ring)

/-- Actual commutation on the full real line for the tensor potential. -/
theorem h1_tensor_lax_commutation {C K lam : ℝ} (b : RadiationCycle C K lam)
    (f f1 f2 f3 f4 f5 : ℝ → ℝ)
    (hf : ∀ t, HasDerivAt f (f1 t) t) (hf1 : ∀ t, HasDerivAt f1 (f2 t) t)
    (hf2 : ∀ t, HasDerivAt f2 (f3 t) t) (hf3 : ∀ t, HasDerivAt f3 (f4 t) t)
    (hf4 : ∀ t, HasDerivAt f4 (f5 t) t) :
    let V := fun t => -2*lam*(b.a t)^2
    h1Lax K V (h1Schrodinger V f)=h1Schrodinger V (h1Lax K V f) := by
  dsimp only
  let V := fun t => -2*lam*(b.a t)^2
  let V1 := fun t => -4*lam*b.a t*b.v t
  let V2 := fun t => 4*K*(b.a t)^2*lam+8*(b.a t)^4*lam^2-4*lam*(b.v t)^2
  let V3 := fun t => 16*K*b.a t*lam*b.v t+48*(b.a t)^3*lam^2*b.v t
  have hj (t : ℝ) := h1_tensor_potential_jets b.a b.v K lam t (b.da t) (b.dv t)
  have hkdv (t : ℝ) : V3 t-6*V t*V1 t+4*K*V1 t=0 := (fg6_tensor_kdv (b.a t) (b.v t) C K lam (b.friedmann t)).2
  have h := h1_stationary_commutation V V1 V2 V3 f f1 f2 f3 f4 f5 K Set.univ isOpen_univ
    (fun t _ => (hj t).1) (fun t _ => (hj t).2.1) (fun t _ => (hj t).2.2)
    (fun t _ => hf t) (fun t _ => hf1 t) (fun t _ => hf2 t) (fun t _ => hf3 t) (fun t _ => hf4 t)
    (fun t _ => hkdv t)
  funext t
  exact h (Set.mem_univ t)

/-- Actual commutation on the complement of the scalar potential poles. -/
theorem h1_scalar_lax_commutation {C K lam : ℝ} (b : RadiationCycle C K lam)
    (f f1 f2 f3 f4 f5 : ℝ → ℝ)
    (hf : ∀ t, b.a t≠0 → HasDerivAt f (f1 t) t) (hf1 : ∀ t, b.a t≠0 → HasDerivAt f1 (f2 t) t)
    (hf2 : ∀ t, b.a t≠0 → HasDerivAt f2 (f3 t) t) (hf3 : ∀ t, b.a t≠0 → HasDerivAt f3 (f4 t) t)
    (hf4 : ∀ t, b.a t≠0 → HasDerivAt f4 (f5 t) t) :
    let V := fun t => 2*C/(b.a t)^2-2*lam*(b.a t)^2
    ∀ t, b.a t≠0 → h1Lax K V (h1Schrodinger V f) t=h1Schrodinger V (h1Lax K V f) t := by
  dsimp only
  let U := {t : ℝ | b.a t≠0}
  have hU : IsOpen U := isOpen_ne_fun (cycle_continuous b) continuous_const
  let V := fun t => 2*C/(b.a t)^2-2*lam*(b.a t)^2
  let V1 := fun t => -4*C*b.v t/(b.a t)^3-4*lam*b.a t*b.v t
  let V2 := fun t => 4*C*K/(b.a t)^2+8*C*lam+12*C*(b.v t)^2/(b.a t)^4+4*K*(b.a t)^2*lam+8*(b.a t)^4*lam^2-4*lam*(b.v t)^2
  let V3 := fun t => -32*C*K*b.v t/(b.a t)^3-48*C*lam*b.v t/b.a t-48*C*(b.v t)^3/(b.a t)^5+16*K*b.a t*lam*b.v t+48*(b.a t)^3*lam^2*b.v t
  have hj (t : ℝ) (ht : t∈U) := h1_scalar_potential_jets b.a b.v C K lam t ht (b.da t) (b.dv t)
  have hkdv (t : ℝ) (ht : t∈U) : V3 t-6*V t*V1 t+4*K*V1 t=0 := by
    have h := (fg6_scalar_kdv (b.a t) (b.v t) C K lam ht (b.friedmann t)).2
    dsimp [V,V1,V3]
    convert h using 1; ring
  have h := h1_stationary_commutation V V1 V2 V3 f f1 f2 f3 f4 f5 K U hU
    (fun t ht => (hj t ht).1) (fun t ht => (hj t ht).2.1) (fun t ht => (hj t ht).2.2)
    hf hf1 hf2 hf3 hf4 hkdv
  intro t ht
  exact h ht

end LemScalar

namespace LemScalar
open Filter Topology

/-- The certified real/complex matching construction retains the entire complex differential jet. -/
theorem h1_complex_crossing_matches_real_jet (a v q p : ℝ → ℝ) (C K lam E : ℝ)
    (ha0 : a 0=0) (hv0 : v 0≠0) (hC : (v 0)^2=C)
    (hreal : ∀ᶠ t in 𝓝 (0:ℝ),
      let D := ampSq (a t) (v t) E
      let d := ampJet (a t) (v t) E K lam
      HasDerivAt a (v t) t ∧ HasDerivAt v (-K*a t-2*lam*(a t)^3) t ∧
      HasDerivAt q (d/(2*D)*q t+(a t)^2/D*p t) t ∧
      HasDerivAt p (d/(2*D)*p t-phaseSq C K lam E*(a t)^2/D*q t) t) :
    ∃ A V Q P : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ AnalyticAt ℂ V 0 ∧ AnalyticAt ℂ Q 0 ∧ AnalyticAt ℂ P 0 ∧
      A 0=0 ∧ V 0=(v 0:ℂ) ∧ Q 0=(q 0:ℂ) ∧ P 0=(p 0:ℂ) ∧
      MeromorphicAt (fun z => Q z/A z) 0 ∧
      (∀ᶠ (t : ℝ) in 𝓝 (0:ℝ), A (t:ℂ)=(a t:ℂ) ∧ V (t:ℂ)=(v t:ℂ) ∧ Q (t:ℂ)=(q t:ℂ) ∧ P (t:ℂ)=(p t:ℂ)) ∧
      (∀ᶠ z in 𝓝 (0:ℂ),
        let D := (V z)^2+(E:ℂ)*(A z)^2
        let d := 2*A z*V z*((E:ℂ)-(K:ℂ)-2*(lam:ℂ)*(A z)^2)
        HasDerivAt A (V z) z ∧ HasDerivAt V (-(K:ℂ)*A z-2*(lam:ℂ)*(A z)^3) z ∧
        (V z)^2=(C:ℂ)-(K:ℂ)*(A z)^2-(lam:ℂ)*(A z)^4 ∧ D≠0 ∧
        HasDerivAt Q (d/(2*D)*Q z+(A z)^2/D*P z) z ∧
        HasDerivAt P (d/(2*D)*P z-(E:ℂ)*(((E:ℂ)-(K:ℂ))^2+4*(C:ℂ)*(lam:ℂ))*(A z)^2/D*Q z) z) := by
  have hv0' : (v 0:ℂ)≠0 := by exact_mod_cast hv0
  have hC' : (v 0:ℂ)^2=(C:ℂ) := by exact_mod_cast hC
  obtain ⟨A,V,Q,P,hA,hV,hQ,hP,hA0,hV0,hQ0,hP0,hm,hcomplex⟩ :=
    complex_regular_crossing_exists (C:ℂ) (K:ℂ) (lam:ℂ) (E:ℂ) (v 0:ℂ) (q 0:ℂ) (p 0:ℂ) hv0' hC'
  let f := fun t : ℝ => (A (t:ℂ),V (t:ℂ),Q (t:ℂ),P (t:ℂ))
  let g := fun t : ℝ => ((a t:ℂ),(v t:ℂ),(q t:ℂ),(p t:ℂ))
  have hf : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt f (crossingVectorField (C:ℂ) (K:ℂ) (lam:ℂ) (E:ℂ) (f t)) t := by
    have hco : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝 0) (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.continuousAt (x := (0:ℝ))).tendsto
    filter_upwards [hco.eventually hcomplex] with t ht
    dsimp only at ht
    exact (ht.1.comp_ofReal).prodMk ((ht.2.1.comp_ofReal).prodMk ((ht.2.2.2.2.1.comp_ofReal).prodMk (ht.2.2.2.2.2.comp_ofReal)))
  have hg : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt g (crossingVectorField (C:ℂ) (K:ℂ) (lam:ℂ) (E:ℂ) (g t)) t := by
    filter_upwards [hreal] with t ht
    dsimp only at ht
    have hj := (ht.1.ofReal_comp).prodMk ((ht.2.1.ofReal_comp).prodMk ((ht.2.2.1.ofReal_comp).prodMk (ht.2.2.2.ofReal_comp)))
    simpa [g,crossingVectorField,ampSq,ampJet,phaseSq,complexAmpSq,complexAmpJet,complexPhaseSq] using hj
  have he : f 0=g 0 := by simp [f,g,hA0,hV0,hQ0,hP0,ha0]
  have hn : complexAmpSq (f 0).1 (f 0).2.1 (E:ℂ)≠0 := by
    simpa [f,complexAmpSq,hA0,hV0] using pow_ne_zero 2 hv0'
  have hh := crossingVectorField_real_unique (C:ℂ) (K:ℂ) (lam:ℂ) (E:ℂ) f g he hn hf hg
  refine ⟨A,V,Q,P,hA,hV,hQ,hP,hA0,hV0,hQ0,hP0,hm,?_,hcomplex⟩
  filter_upwards [hh] with t ht
  exact ⟨congrArg Prod.fst ht,congrArg (fun x => x.2.1) ht,congrArg (fun x => x.2.2.1) ht,congrArg (fun x => x.2.2.2) ht⟩


/-! Exact regular Laurent coefficient of the actual canonical solution at every crossing. -/
theorem h1_cycle_regular_laurent {C K lam : ℝ} (b : RadiationCycle C K lam) (E s : ℝ) (hs : b.a s=0)
    (q r : ℝ → ℝ) (h : CycleRegular b E q r) (hq0 : q s=0) :
    ∃ A Q G : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ AnalyticAt ℂ Q 0 ∧ AnalyticAt ℂ G 0 ∧
      G 0=(b.v s:ℂ)*(r s:ℂ)/3 ∧ (∀ᶠ z in 𝓝 (0:ℂ), Q z/A z=z^2*G z) ∧
      (∀ᶠ (t : ℝ) in 𝓝 (0:ℝ), A (t:ℂ)=(b.a (t+s):ℂ) ∧ Q (t:ℂ)=(q (t+s):ℂ) ∧ Q (t:ℂ)/A (t:ℂ)=((q (t+s)/b.a (t+s):ℝ):ℂ)) := by
  let a := fun t : ℝ => b.a (t+s)
  let v := fun t : ℝ => b.v (t+s)
  let q' := fun t : ℝ => q (t+s)
  let r' := fun t : ℝ => r (t+s)
  have ha (t : ℝ) : HasDerivAt a (v t) t := by
    simpa [Function.comp_def,a,v] using (b.da (t+s)).comp t ((hasDerivAt_id t).add_const s)
  have hv (t : ℝ) : HasDerivAt v (-K*a t-2*lam*(a t)^3) t := by
    simpa [Function.comp_def,a,v] using (b.dv (t+s)).comp t ((hasDerivAt_id t).add_const s)
  have hq (t : ℝ) : HasDerivAt q' (allEnergyF (a t) (v t) C K E*q' t+(a t)^2*r' t) t := by
    simpa [Function.comp_def,a,v,q',r'] using (h.1 (t+s)).comp t ((hasDerivAt_id t).add_const s)
  have hr (t : ℝ) : HasDerivAt r' (-allEnergyB (a t) (v t) C K lam E*q' t-allEnergyF (a t) (v t) C K E*r' t) t := by
    simpa [Function.comp_def,a,v,q',r'] using (h.2 (t+s)).comp t ((hasDerivAt_id t).add_const s)
  have hF (t : ℝ) : (v t)^2=C-K*(a t)^2-lam*(a t)^4 := b.friedmann (t+s)
  have ha0 : a 0=0 := by simpa [a] using hs
  have hv2 : (v 0)^2=C := by simpa [v] using (fg9_crossing_simple b s hs).1
  have hv0 : v 0≠0 := by simpa [v] using (fg9_crossing_simple b s hs).2
  let D := fun t => ampSq (a t) (v t) E
  let p := fun t => D t*r' t+allEnergyL (a t) (v t) C K lam E*q' t
  have hD0 : D 0=C := by simp [D,ampSq,ha0,hv2]
  have hD : D 0≠0 := by rw [hD0]; exact ne_of_gt b.C_pos
  have hDc : ContinuousAt D 0 := (ampSq_deriv a v E K lam 0 (ha 0) (hv 0)).continuousAt
  have hDn : ∀ᶠ t in 𝓝 (0:ℝ), D t≠0 := hDc.eventually_ne hD
  have hj : ∀ᶠ t in 𝓝 (0:ℝ),
    let D := ampSq (a t) (v t) E
    let d := ampJet (a t) (v t) E K lam
    HasDerivAt a (v t) t ∧ HasDerivAt v (-K*a t-2*lam*(a t)^3) t ∧
    HasDerivAt q' (d/(2*D)*q' t+(a t)^2/D*p t) t ∧ HasDerivAt p (d/(2*D)*p t-phaseSq C K lam E*(a t)^2/D*q' t) t := by
    filter_upwards [hDn] with t ht
    have hh := allEnergy_to_amplitude_jet a v q' r' C K lam E t (ne_of_gt b.C_pos) ht (hF t) (ha t) (hv t) (hq t) (hr t)
    exact ⟨ha t,hv t,hh.1,hh.2⟩
  obtain ⟨A,V,Q,P,hA,hV,hQ,hP,hA0,hV0,hQ0,hP0,_,he,hjc⟩ := h1_complex_crossing_matches_real_jet a v q' p C K lam E ha0 hv0 hv2 hj
  have hvc : (v 0:ℂ)≠0 := by exact_mod_cast hv0
  have hqz : Q 0=0 := by rw [hQ0]; simp [q',hq0]
  have h0 := Filter.Eventually.self_of_nhds hjc
  have hAd : HasDerivAt A (v 0:ℂ) 0 := by simpa only [hV0] using h0.1
  have hQd : ∀ᶠ z in 𝓝 (0:ℂ), HasDerivAt Q (complexAmpJet (A z) (V z) (E:ℂ) (K:ℂ) (lam:ℂ)/(2*complexAmpSq (A z) (V z) (E:ℂ))*Q z+
      (A z)^2/complexAmpSq (A z) (V z) (E:ℂ)*P z) z := by
    filter_upwards [hjc] with z hz
    dsimp only at hz
    exact hz.2.2.2.2.1
  obtain ⟨G,hG,hG0,hGQ⟩ := h1_complex_regular_branch A V Q P (E:ℂ) (K:ℂ) (lam:ℂ) (v 0:ℂ) hA hV hQ hP hA0 hV0 hvc hAd hqz hQd
  have hpz : p 0=C*r s := by simp [p,hD0,r',q',hq0]
  have hvC : (b.v s:ℂ)^2=(C:ℂ) := by
    exact_mod_cast (fg9_crossing_simple b s hs).1
  have hvn : (b.v s:ℂ)≠0 := by exact_mod_cast (fg9_crossing_simple b s hs).2
  have hGval : G 0=(b.v s:ℂ)*(r s:ℂ)/3 := by
    rw [hG0,hP0,hpz]
    push_cast
    have hv_eq : v 0=b.v s := by simp [v]
    rw [hv_eq,← hvC]
    field_simp [hvn]
  refine ⟨A,Q,G,hA,hQ,hG,hGval,hGQ,?_⟩
  filter_upwards [he] with t ht
  exact ⟨ht.1,ht.2.2.1,by rw [ht.1,ht.2.2.1]; norm_cast⟩

end LemScalar

namespace LemScalar
open MeasureTheory Filter Topology

/-- Numerator identities for the argument of v+i*omega*a. -/
theorem h1_background_rotation_algebra (a v C K lam omega : ℝ)
    (hF : v^2=C-K*a^2-lam*a^4) :
    let D := ampSq a v (omega^2)
    let d := ampJet a v (omega^2) K lam
    (-K*a-2*lam*a^3)*D-v*d/2= -omega^2*a*(C+lam*a^4) ∧
      omega*(v*D-a*d/2)=omega*v*(C+lam*a^4) := by
  dsimp only
  unfold ampSq ampJet
  constructor
  · linear_combination (-omega^2*a)*hF
  · linear_combination (omega*v)*hF

noncomputable def h1BackgroundRate {C K lam : ℝ} (b : RadiationCycle C K lam) (omega t : ℝ) : ℝ :=
  omega*(C+lam*(b.a t)^4)/ampSq (b.a t) (b.v t) (omega^2)

noncomputable def h1BackgroundAngle {C K lam : ℝ} (b : RadiationCycle C K lam) (omega t : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..t, h1BackgroundRate b omega x

/-- This angle is the genuine argument of the normalized background state. -/
theorem h1_background_angle_rotation {C K lam : ℝ} (b : RadiationCycle C K lam) (omega : ℝ)
    (ho : 0<omega) :
    let D := fun t => ampSq (b.a t) (b.v t) (omega^2)
    let theta := h1BackgroundAngle b omega
    (∀ t, HasDerivAt theta (h1BackgroundRate b omega t) t) ∧ StrictMono theta ∧ theta 0=0 ∧
    (∀ t, Real.cos (theta t)=b.v t/Real.sqrt (D t) ∧ Real.sin (theta t)=omega*b.a t/Real.sqrt (D t)) := by
  dsimp only
  let D := fun t => ampSq (b.a t) (b.v t) (omega^2)
  let d := fun t => ampJet (b.a t) (b.v t) (omega^2) K lam
  let R := fun t => Real.sqrt (D t)
  let g := h1BackgroundRate b omega
  let theta := h1BackgroundAngle b omega
  let c := fun t => b.v t/R t
  let s := fun t => omega*b.a t/R t
  have hD (t : ℝ) : 0<D t := ampSq_pos (b.a t) (b.v t) C K lam (omega^2) b.C_pos (sq_pos_of_ne_zero (ne_of_gt ho)) (b.friedmann t)
  have hd (t : ℝ) : HasDerivAt D (d t) t := ampSq_deriv b.a b.v (omega^2) K lam t (b.da t) (b.dv t)
  have hDc : Continuous D := continuous_iff_continuousAt.2 (fun t => (hd t).continuousAt)
  have hg : Continuous g := (continuous_const.mul (continuous_const.add (continuous_const.mul ((cycle_continuous b).pow 4)))).div hDc (fun t => ne_of_gt (hD t))
  have hgpos (t : ℝ) : 0<g t := by
    change 0<omega*(C+lam*(b.a t)^4)/D t
    exact div_pos (mul_pos ho (add_pos_of_pos_of_nonneg b.C_pos (mul_nonneg b.lam_pos.le (by positivity)))) (hD t)
  have ht (t : ℝ) : HasDerivAt theta (g t) t :=
    (intervalIntegral.integral_hasStrictDerivAt_right (hg.intervalIntegrable (μ := volume) 0 t) (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).hasDerivAt
  have hmono : StrictMono theta := strictMono_of_deriv_pos (fun t => by rw [(ht t).deriv]; exact hgpos t)
  have ht0 : theta 0=0 := by simp [theta,h1BackgroundAngle]
  have hR2 (t : ℝ) : (R t)^2=D t := Real.sq_sqrt (hD t).le
  have hRn (t : ℝ) : R t≠0 := ne_of_gt (Real.sqrt_pos.2 (hD t))
  have hRd (t : ℝ) : HasDerivAt R (d t/(2*R t)) t := (hd t).sqrt (ne_of_gt (hD t))
  have hc (t : ℝ) : HasDerivAt c (-g t*s t) t := by
    apply ((b.dv t).div (hRd t) (hRn t)).congr_deriv
    change ((-K*b.a t-2*lam*(b.a t)^3)*R t-b.v t*(d t/(2*R t)))/(R t)^2 =
      -(omega*(C+lam*(b.a t)^4)/D t)*(omega*b.a t/R t)
    have hj : (-K*b.a t-2*lam*(b.a t)^3)*D t-b.v t*d t/2= -omega^2*b.a t*(C+lam*(b.a t)^4) :=
      (h1_background_rotation_algebra (b.a t) (b.v t) C K lam omega (b.friedmann t)).1
    calc
      _ = ((-K*b.a t-2*lam*(b.a t)^3)*D t-b.v t*d t/2)/(R t*D t) := by rw [← hR2 t]; field_simp [hRn t]
      _ = _ := by rw [hj]; field_simp [hRn t,ne_of_gt (hD t)]
  have hs (t : ℝ) : HasDerivAt s (g t*c t) t := by
    apply (((b.da t).const_mul omega).div (hRd t) (hRn t)).congr_deriv
    change (omega*b.v t*R t-omega*b.a t*(d t/(2*R t)))/(R t)^2 =
      omega*(C+lam*(b.a t)^4)/D t*(b.v t/R t)
    have hj : omega*(b.v t*D t-b.a t*d t/2)=omega*b.v t*(C+lam*(b.a t)^4) :=
      (h1_background_rotation_algebra (b.a t) (b.v t) C K lam omega (b.friedmann t)).2
    calc
      _ = omega*(b.v t*D t-b.a t*d t/2)/(R t*D t) := by rw [← hR2 t]; field_simp [hRn t]
      _ = _ := by rw [hj]; field_simp [hRn t,ne_of_gt (hD t)]
  have hcos (t : ℝ) : HasDerivAt (fun x => Real.cos (theta x)) (-g t*Real.sin (theta t)) t :=
    ((ht t).cos).congr_deriv (by ring)
  have hsin (t : ℝ) : HasDerivAt (fun x => Real.sin (theta x)) (g t*Real.cos (theta t)) t :=
    ((ht t).sin).congr_deriv (by ring)
  let J := fun t => (c t-Real.cos (theta t))^2+(s t-Real.sin (theta t))^2
  have hJ (t : ℝ) : HasDerivAt J 0 t := by
    apply ((((hc t).sub (hcos t)).pow 2).add (((hs t).sub (hsin t)).pow 2)).congr_deriv
    norm_num; ring
  have hD0 : D 0=C := by simp [D,ampSq,b.a_zero,cycle_velocity_sq_zero b]
  have hc0 : c 0=1 := by dsimp [c,R]; rw [hD0,b.v_zero]; exact div_self (ne_of_gt (Real.sqrt_pos.2 b.C_pos))
  have hs0 : s 0=0 := by simp [s,b.a_zero]
  have hJ0 : J 0=0 := by simp [J,hc0,hs0,ht0]
  refine ⟨ht,hmono,ht0,?_⟩
  intro t
  have h := is_const_of_deriv_eq_zero (fun x => (hJ x).differentiableAt) (fun x => (hJ x).deriv) t 0
  change J t=J 0 at h
  rw [hJ0] at h
  change (c t-Real.cos (theta t))^2+(s t-Real.sin (theta t))^2=0 at h
  have hc' : (c t-Real.cos (theta t))^2=0 := by nlinarith [sq_nonneg (s t-Real.sin (theta t))]
  have hs' : (s t-Real.sin (theta t))^2=0 := by nlinarith [sq_nonneg (c t-Real.cos (theta t))]
  exact ⟨(sub_eq_zero.mp (sq_eq_zero_iff.mp hc')).symm,(sub_eq_zero.mp (sq_eq_zero_iff.mp hs')).symm⟩

/-- The normalized background rotates by exactly pi over the positive half-cycle,
with no winding-number assumption and for every positive frequency. -/
theorem h1_background_half_turn {C K lam : ℝ} (b : RadiationCycle C K lam) (omega : ℝ) (ho : 0<omega) :
    h1BackgroundAngle b omega b.L=Real.pi := by
  obtain ⟨hd,hm,h0,hrot⟩ := h1_background_angle_rotation b omega ho
  let theta := h1BackgroundAngle b omega
  have hztheta : theta 0=0 := h0
  have hcont : Continuous theta := continuous_iff_continuousAt.2 (fun t => (hd t).continuousAt)
  have hpos : 0<theta b.L := by have hh := hm b.L_pos; rw [h0] at hh; exact hh
  have haL : b.a b.L=0 := by simpa only [zero_add,b.a_zero,neg_zero] using b.anti 0
  have hsinL : Real.sin (theta b.L)=0 := by rw [(hrot b.L).2,haL,mul_zero,zero_div]
  have hlo : Real.pi≤theta b.L := by
    by_contra! hh
    exact (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos hh)) hsinL
  have hhi : theta b.L≤Real.pi := by
    by_contra! hh
    have hp : Real.pi∈Set.Icc (theta 0) (theta b.L) := by rw [hztheta]; exact ⟨Real.pi_pos.le,hh.le⟩
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc b.L_pos.le hcont.continuousOn hp
    have ht0 : 0<t := by
      by_contra! hn
      have hz : t=0 := le_antisymm hn ht.1
      rw [hz,hztheta] at he
      exact (ne_of_gt Real.pi_pos) he.symm
    have htL : t<b.L := by
      by_contra! hn
      have hz : t=b.L := le_antisymm ht.2 hn
      rw [hz] at he
      exact (ne_of_gt hh) he
    have hsin : 0<Real.sin (theta t) := by
      rw [(hrot t).2]
      exact div_pos (mul_pos ho (b.positive t ⟨ht0,htL⟩))
        (Real.sqrt_pos.2 (ampSq_pos (b.a t) (b.v t) C K lam (omega^2) b.C_pos (sq_pos_of_ne_zero (ne_of_gt ho)) (b.friedmann t)))
    rw [he,Real.sin_pi] at hsin
    exact (lt_irrefl 0) hsin
  exact le_antisymm hhi hlo

/-- Algebraic phase correspondence with no singularity even at a=0. -/
theorem h1_phase_kernel_identity (a v C K lam x E omega : ℝ)
    (hx : x≠0) (hE : E=x+K-C*lam/x)
    (hF : v^2=C-K*a^2-lam*a^4) (hDT : x-lam*a^2≠0)
    (hDS : ampSq a v E≠0) :
    (x+C*lam/x)*omega*a^2/ampSq a v E =
      2*(x*omega)/(x-lam*a^2)-omega-omega*(C+lam*a^4)/ampSq a v E := by
  have hf : ampSq a v E=(x-lam*a^2)*(C/x+a^2) := by
    unfold ampSq
    rw [hF,hE]
    field_simp [hx]; ring
  have hB : C/x+a^2≠0 := by
    intro h
    exact hDS (by rw [hf,h,mul_zero])
  rw [hf]
  have hB' : x*a^2+C≠0 := by
    intro hz
    apply hB
    calc
      C/x+a^2 = (x*a^2+C)/x := by field_simp [hx]; ring
      _ = 0 := by rw [hz,zero_div]
  field_simp [hx,hDT,hB,hB']
  ring_nf
  linear_combination (x*omega+lam*omega*a^2) * (mul_inv_cancel₀ hB')

/-- The positive tensor band is mapped onto the positive scalar band by the
same isogeny coordinate, with the corresponding positive square roots. -/
theorem h1_positive_isogeny_parameters {C K lam : ℝ} (b : RadiationCycle C K lam) (x : ℝ)
    (hx : lam*b.M<x) :
    let E := x+K-C*lam/x
    let omega := Real.sqrt E
    0<x ∧ 0<E ∧ 0<omega ∧ Real.sqrt (tensorN C K lam (x+K))=x*omega ∧
      Real.sqrt (phaseSq C K lam E)=(x+C*lam/x)*omega := by
  dsimp only
  let E := x+K-C*lam/x
  let omega := Real.sqrt E
  have hx0 : 0<x := lt_trans (mul_pos b.lam_pos b.M_pos) hx
  have hb : 0<K+lam*b.M := by
    by_contra! h
    have hh := mul_nonpos_of_nonneg_of_nonpos b.M_pos.le h
    linarith [b.turning,b.C_pos]
  have hf : E=(x-lam*b.M)*(x+K+lam*b.M)/x := by
    dsimp [E]
    have hCterm : C*lam/x=b.M*(K+lam*b.M)*lam/x := congrArg (fun c : ℝ => c*lam/x) b.turning
    rw [hCterm]
    field_simp [ne_of_gt hx0]; ring
  have hE : 0<E := by rw [hf]; exact div_pos (mul_pos (sub_pos.mpr hx) (by linarith)) hx0
  have ho : 0<omega := Real.sqrt_pos.2 hE
  have ht : tensorN C K lam (x+K)=x^2*E := by unfold tensorN; dsimp [E]; field_simp [ne_of_gt hx0]; ring
  have hs : phaseSq C K lam E=E*(x+C*lam/x)^2 := by unfold phaseSq; dsimp [E]; field_simp [ne_of_gt hx0]; ring
  have hxp : 0<x+C*lam/x := add_pos hx0 (div_pos (mul_pos b.C_pos b.lam_pos) hx0)
  refine ⟨hx0,hE,ho,?_,?_⟩
  · rw [ht,Real.sqrt_mul (sq_nonneg x) E,Real.sqrt_sq hx0.le]
  · rw [hs,Real.sqrt_mul hE.le ((x+C*lam/x)^2),Real.sqrt_sq hxp.le]
    ring

noncomputable def h1TensorAngle {C K lam : ℝ} (b : RadiationCycle C K lam) (T t : ℝ) : ℝ :=
  cycleAngle (fun s => tensorD (b.a s) K lam T) (fun _ => 1) (Real.sqrt (tensorN C K lam T)) 0 t

noncomputable def h1ScalarAngle {C K lam : ℝ} (b : RadiationCycle C K lam) (E t : ℝ) : ℝ :=
  cycleAngle (fun s => ampSq (b.a s) (b.v s) E) b.a (Real.sqrt (phaseSq C K lam E)) 0 t

/-- Exact phase correspondence along the entire real trajectory, derived from
continuous nonsingular kernels. It is not inferred merely from curve isogeny. -/
theorem h1_isogeny_phase_trajectory {C K lam : ℝ} (b : RadiationCycle C K lam) (x t : ℝ)
    (hx : lam*b.M<x) :
    let E := x+K-C*lam/x
    h1ScalarAngle b E t=2*h1TensorAngle b (x+K) t-Real.sqrt E*t-h1BackgroundAngle b (Real.sqrt E) t := by
  dsimp only
  let E := x+K-C*lam/x
  let omega := Real.sqrt E
  obtain ⟨hx0,hE,ho,htN,hsN⟩ := h1_positive_isogeny_parameters b x hx
  have ho2 : omega^2=E := Real.sq_sqrt hE.le
  let DT := fun s => tensorD (b.a s) K lam (x+K)
  let DS := fun s => ampSq (b.a s) (b.v s) E
  have hDT (s : ℝ) : 0<DT s := by
    unfold DT tensorD
    linarith [mul_le_mul_of_nonneg_left (b.bound s) b.lam_pos.le]
  have hDS (s : ℝ) : 0<DS s := ampSq_pos (b.a s) (b.v s) C K lam E b.C_pos hE (b.friedmann s)
  have hcT : Continuous DT := continuous_iff_continuousAt.2 (fun s => (tensorD_deriv b.a b.v K lam (x+K) s (b.da s)).continuousAt)
  have hcS : Continuous DS := continuous_iff_continuousAt.2 (fun s => (ampSq_deriv b.a b.v E K lam s (b.da s) (b.dv s)).continuousAt)
  have hdT (s : ℝ) := cycleAngle_deriv DT (fun _ => (1:ℝ)) (Real.sqrt (tensorN C K lam (x+K))) 0 s hDT hcT continuous_const
  have hdS (s : ℝ) := cycleAngle_deriv DS b.a (Real.sqrt (phaseSq C K lam E)) 0 s hDS hcS (cycle_continuous b)
  have hdb := (h1_background_angle_rotation b omega ho).1
  have hd (s : ℝ) : HasDerivAt (fun z => h1ScalarAngle b E z-2*h1TensorAngle b (x+K) z+omega*z+h1BackgroundAngle b omega z) 0 s := by
    have hh := (((hdS s).sub ((hdT s).const_mul 2)).add ((hasDerivAt_id s).const_mul omega)).add (hdb s)
    change HasDerivAt (fun z => h1ScalarAngle b E z-2*h1TensorAngle b (x+K) z+omega*z+h1BackgroundAngle b omega z) _ s at hh
    apply hh.congr_deriv
    change Real.sqrt (phaseSq C K lam E)*(b.a s)^2/DS s-2*(Real.sqrt (tensorN C K lam (x+K))*(1:ℝ)^2/DT s)+omega*1+h1BackgroundRate b omega s=0
    rw [hsN,htN]
    simp only [one_pow,mul_one]
    have hdt : DT s=x-lam*(b.a s)^2 := by dsimp [DT,tensorD]; ring
    have hds : ampSq (b.a s) (b.v s) (omega^2)=DS s := by rw [ho2]
    have hkernel := h1_phase_kernel_identity (b.a s) (b.v s) C K lam x E omega (ne_of_gt hx0) rfl (b.friedmann s) (by rw [← hdt]; exact ne_of_gt (hDT s)) (ne_of_gt (hDS s))
    change (x+C*lam/x)*omega*(b.a s)^2/DS s-2*(x*omega/DT s)+omega+omega*(C+lam*(b.a s)^4)/ampSq (b.a s) (b.v s) (omega^2)=0
    rw [hds,hdt]
    change (x+C*lam/x)*omega*(b.a s)^2/ampSq (b.a s) (b.v s) E-2*(x*omega/(x-lam*(b.a s)^2))+omega+omega*(C+lam*(b.a s)^4)/ampSq (b.a s) (b.v s) E=0
    linear_combination hkernel
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  change h1ScalarAngle b E t-2*h1TensorAngle b (x+K) t+omega*t+h1BackgroundAngle b omega t=
    h1ScalarAngle b E 0-2*h1TensorAngle b (x+K) 0+omega*0+h1BackgroundAngle b omega 0 at h
  have hzero : h1ScalarAngle b E 0-2*h1TensorAngle b (x+K) 0+omega*0+h1BackgroundAngle b omega 0=0 := by
    simp [h1ScalarAngle,h1TensorAngle,cycleAngle,h1BackgroundAngle]
  rw [hzero] at h
  linarith

/-- Exact real Gauss–Lamé phase correspondence for every admissible curvature.
The scalar phase is the doubled tensor phase minus the background free phase
and the geometrically determined half-turn pi. -/
theorem h1_isogeny_floquet_phase {C K lam : ℝ} (b : RadiationCycle C K lam) (x : ℝ)
    (hx : lam*b.M<x) :
    let E := x+K-C*lam/x
    h1ScalarAngle b E b.L=2*h1TensorAngle b (x+K) b.L-Real.sqrt E*b.L-Real.pi := by
  dsimp only
  have h := h1_isogeny_phase_trajectory b x b.L hx
  have he := (h1_positive_isogeny_parameters b x hx).2.1
  dsimp only at h he
  rw [h1_background_half_turn b (Real.sqrt (x+K-C*lam/x)) (Real.sqrt_pos.2 he)] at h
  exact h

/-- Scalar trace in terms of the positive tensor-band phase. The scalar
antiperiodic-frame sign is exactly cancelled by the half-turn. -/
theorem h1_isogeny_floquet_trace {C K lam : ℝ} (b : RadiationCycle C K lam) (x : ℝ)
    (hx : lam*b.M<x) :
    let E := x+K-C*lam/x
    (-2 * Real.cos (h1ScalarAngle b E b.L) = 2 * Real.cos (2*h1TensorAngle b (x+K) b.L-Real.sqrt E*b.L)) := by
  dsimp only
  rw [h1_isogeny_floquet_phase b x hx,Real.cos_sub_pi]
  ring

end LemScalar

namespace LemScalar

/-- The positive scalar energies correspond bijectively to the upper tensor
branch. This gives a usable inverse spectral coordinate, not only a map. -/
theorem h1_positive_isogeny_inverse {C K lam : ℝ} (b : RadiationCycle C K lam) (E : ℝ) (hE : 0<E) :
    ∃! x : ℝ, lam*b.M<x ∧ E=x+K-C*lam/x := by
  let d := Real.sqrt ((E-K)^2+4*C*lam)
  let x := (E-K+d)/2
  have hrad : 0<(E-K)^2+4*C*lam := by nlinarith [sq_nonneg (E-K),mul_pos b.C_pos b.lam_pos]
  have hd2 : d^2=(E-K)^2+4*C*lam := Real.sq_sqrt hrad.le
  have hd : 0<d := Real.sqrt_pos.2 hrad
  have hdx : |E-K|<d := by
    by_contra! h
    have hh := mul_nonneg (sub_nonneg.mpr h) (show 0≤|E-K|+d by positivity)
    nlinarith [sq_abs (E-K),mul_pos b.C_pos b.lam_pos]
  have hx : 0<x := by dsimp [x]; linarith [neg_abs_le (E-K)]
  have hxpoly : x^2+(K-E)*x-C*lam=0 := by dsimp [x]; linear_combination hd2/4
  have hEx : E=x+K-C*lam/x := by field_simp [ne_of_gt hx]; linear_combination -hxpoly
  have hB : 0<K+lam*b.M := by
    by_contra! h
    have hh := mul_nonpos_of_nonneg_of_nonpos b.M_pos.le h
    linarith [b.turning,b.C_pos]
  have hf : (x-lam*b.M)*(x+K+lam*b.M)=E*x := by
    have hC := b.turning
    linear_combination hxpoly+lam*hC
  have hxM : lam*b.M<x := by
    by_contra! h
    have hh := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (show 0≤x+K+lam*b.M by linarith)
    linarith [mul_pos hE hx,hf]
  refine ⟨x,⟨hxM,hEx⟩,?_⟩
  intro z hz
  have hz0 : 0<z := lt_trans (mul_pos b.lam_pos b.M_pos) hz.1
  have h := hz.2.symm.trans hEx
  have hprod : (z-x)*(z*x+C*lam)=0 := by
    field_simp [ne_of_gt hx,ne_of_gt hz0] at h
    linear_combination h
  rcases mul_eq_zero.mp hprod with h | h
  · exact sub_eq_zero.mp h
  · have hh : 0<z*x+C*lam := add_pos (mul_pos hz0 hx) (mul_pos b.C_pos b.lam_pos)
    exact False.elim ((ne_of_gt hh) h)

/-- Positive tensor phase is the actual normalized Cauchy rotation, including
all curvatures, with the initial phase chosen at the nonsingular tensor crossing. -/
theorem h1_tensor_period_rotation {C K lam : ℝ} (b : RadiationCycle C K lam) (x : ℝ)
    (hx : lam*b.M<x) (y w : ℝ → ℝ) (hy : IsTensorSolution b.a lam (x+K) y w) :
    let D := fun t => tensorD (b.a t) K lam (x+K)
    let d := fun t => tensorD1 (b.a t) (b.v t) lam
    let p := fun t => D t*w t-d t*y t/2
    let nu := Real.sqrt (tensorN C K lam (x+K))
    let T := h1TensorAngle b (x+K) b.L
    y b.L=y 0*Real.cos T+p 0/nu*Real.sin T ∧
      p b.L=p 0*Real.cos T-nu*y 0*Real.sin T := by
  dsimp only
  let D := fun t => tensorD (b.a t) K lam (x+K)
  let d := fun t => tensorD1 (b.a t) (b.v t) lam
  let p := fun t => D t*w t-d t*y t/2
  let nu := Real.sqrt (tensorN C K lam (x+K))
  obtain ⟨hx0,_,ho,hnu0,_⟩ := h1_positive_isogeny_parameters b x hx
  have hnu : 0<nu := by change 0<Real.sqrt (tensorN C K lam (x+K)); rw [hnu0]; exact mul_pos hx0 ho
  have hN : 0<tensorN C K lam (x+K) := Real.sqrt_pos.mp hnu
  have hnu2 : nu^2=tensorN C K lam (x+K) := Real.sq_sqrt hN.le
  have hD (t : ℝ) : 0<D t := by unfold D tensorD; linarith [mul_le_mul_of_nonneg_left (b.bound t) b.lam_pos.le]
  have hd (t : ℝ) : HasDerivAt D (d t) t := tensorD_deriv b.a b.v K lam (x+K) t (b.da t)
  have hj (t : ℝ) := tensor_to_regular b.a b.v y w C K lam (x+K) t (ne_of_gt (hD t)) (b.friedmann t) (b.da t) (b.dv t) (hy.1 t) (hy.2 t)
  have hq (t : ℝ) : HasDerivAt y (d t/(2*D t)*y t+(fun _ : ℝ => (1:ℝ)) t^2/D t*p t) t := by simpa [D,d,p,div_eq_mul_inv,mul_comm] using (hj t).1
  have hp (t : ℝ) : HasDerivAt p (d t/(2*D t)*p t-nu^2*(fun _ : ℝ => (1:ℝ)) t^2/D t*y t) t := by
    rw [hnu2]
    simpa [D,d,p,div_eq_mul_inv,mul_comm] using (hj t).2
  have h := regularFlow_formula D (fun _ => (1:ℝ)) d y p nu 0 b.L hnu hD hd continuous_const hq hp
  have hDp : D b.L=D 0 := by
    have h := b.anti 0
    rw [zero_add] at h
    simp [D,tensorD,h]
  rw [hDp] at h
  have hr : Real.sqrt (D 0)≠0 := ne_of_gt (Real.sqrt_pos.2 (hD 0))
  constructor
  · change y b.L=y 0*Real.cos (h1TensorAngle b (x+K) b.L)+p 0/nu*Real.sin (h1TensorAngle b (x+K) b.L)
    rw [h.1]
    change Real.sqrt (D 0)*(y 0/Real.sqrt (D 0)*Real.cos (h1TensorAngle b (x+K) b.L)+p 0/(nu*Real.sqrt (D 0))*Real.sin (h1TensorAngle b (x+K) b.L))=_
    field_simp [hr,ne_of_gt hnu]
  · change p b.L=p 0*Real.cos (h1TensorAngle b (x+K) b.L)-nu*y 0*Real.sin (h1TensorAngle b (x+K) b.L)
    rw [h.2]
    change nu*Real.sqrt (D 0)*(p 0/(nu*Real.sqrt (D 0))*Real.cos (h1TensorAngle b (x+K) b.L)-y 0/Real.sqrt (D 0)*Real.sin (h1TensorAngle b (x+K) b.L))=_
    field_simp [hr,ne_of_gt hnu]

end LemScalar

namespace LemScalar

/-- Construct the real zeta primitive directly from the background. Its
identification with a chosen lattice zeta is a separate global assertion. -/
noncomputable def h1RealZeta {C K lam : ℝ} (b : RadiationCycle C K lam) (t : ℝ) : ℝ :=
  b.v t/b.a t+K*t/3+2*lam*squaredPrimitive b.a t

/-- The reconstructed primitive has derivative minus the scalar Weierstrass
potential coordinate on each regular interval. -/
theorem h1_zeta_derivative {C K lam : ℝ} (b : RadiationCycle C K lam) (t : ℝ) (ht : b.a t≠0) :
    HasDerivAt (h1RealZeta b) (-(C/(b.a t)^2-lam*(b.a t)^2-K/3)) t := by
  have hH := (b.dv t).div (b.da t) ht
  have hP := squaredPrimitive_deriv b.a t (cycle_continuous b)
  have hh := (hH.add (((hasDerivAt_id t).const_mul K).div_const 3)).add (hP.const_mul (2*lam))
  change HasDerivAt (h1RealZeta b) _ t at hh
  apply hh.congr_deriv
  rw [show b.v t*b.v t=(b.v t)^2 by ring,b.friedmann t]
  field_simp [ht]; ring

/-- Exact real quasi-period increment, without a contour assumption. -/
theorem h1_zeta_period_increment {C K lam : ℝ} (b : RadiationCycle C K lam) (t : ℝ) :
    h1RealZeta b (t+b.L)-h1RealZeta b t=K*b.L/3+2*lam*squaredPrimitive b.a b.L := by
  unfold h1RealZeta
  rw [b.anti t,background_velocity_flip b.a b.v b.L t b.da b.anti,squaredPrimitive_period b.a b.L t (cycle_continuous b) b.anti]
  rw [neg_div_neg_eq]
  ring

/-- The reconstructed zeta increment plus the real branch value gives exactly
the already certified negative-energy exception criterion. -/
theorem h1_zeta_exception_bridge {C K lam : ℝ} (b : RadiationCycle C K lam) (t : ℝ) :
    (∃ h S : ℝ, 0<h ∧ 0<S ∧ C=S*(lam*S-K-h^2) ∧ scalarPhasePrimitive b.a S b.L=0) ↔
      h1RealZeta b (t+b.L)-h1RealZeta b t+b.L*(2*K/3)<0 := by
  rw [negative_exception_real_criterion b,h1_zeta_period_increment b t]
  constructor <;> intro h <;> linarith

end LemScalar

#print axioms LemScalar.h1_analytic_factor
#print axioms LemScalar.h1_cancel_power_at_zero
#print axioms LemScalar.h1_regular_cubic
#print axioms LemScalar.h1_complex_regular_branch
#print axioms LemScalar.h1_complex_regular_branch_exists
#print axioms LemScalar.h1_isogeny_moving_divisor
#print axioms LemScalar.h1_isogeny_derivative
#print axioms LemScalar.h1_isogeny_invariant_differential
#print axioms LemScalar.h1_isogeny_fibre_x
#print axioms LemScalar.h1_isogeny_deck
#print axioms LemScalar.h1_isogeny_dual_x
#print axioms LemScalar.h1_spectral_discriminants
#print axioms LemScalar.h1_lax_commutator
#print axioms LemScalar.h1_stationary_commutation
#print axioms LemScalar.h1_tensor_potential_jets
#print axioms LemScalar.h1_scalar_potential_jets
#print axioms LemScalar.h1_tensor_lax_commutation
#print axioms LemScalar.h1_scalar_lax_commutation
#print axioms LemScalar.h1_complex_crossing_matches_real_jet
#print axioms LemScalar.h1_cycle_regular_laurent
#print axioms LemScalar.h1_background_rotation_algebra
#print axioms LemScalar.h1_background_angle_rotation
#print axioms LemScalar.h1_background_half_turn
#print axioms LemScalar.h1_phase_kernel_identity
#print axioms LemScalar.h1_positive_isogeny_parameters
#print axioms LemScalar.h1_isogeny_phase_trajectory
#print axioms LemScalar.h1_isogeny_floquet_phase
#print axioms LemScalar.h1_isogeny_floquet_trace
#print axioms LemScalar.h1_positive_isogeny_inverse
#print axioms LemScalar.h1_tensor_period_rotation
#print axioms LemScalar.h1_zeta_derivative
#print axioms LemScalar.h1_zeta_period_increment
#print axioms LemScalar.h1_zeta_exception_bridge


namespace LemScalar
open Complex Filter Topology

/-! H4: constructive complex uniformization by the two real cycles K and -K.
All quotients below are totalized in Lean; analytic charts, not the assigned
values at poles, determine the corresponding meromorphic function. -/

/-- Global uniqueness of the polynomial background flow, obtained from local
ODE uniqueness and connectedness, not from a global Lipschitz assumption. -/
theorem h4_background_unique (K lam : ℝ) (a v b w : ℝ → ℝ) (s : ℝ)
    (ha : ∀ t, HasDerivAt a (v t) t)
    (hv : ∀ t, HasDerivAt v (-K*a t-2*lam*(a t)^3) t)
    (hb : ∀ t, HasDerivAt b (w t) t)
    (hw : ∀ t, HasDerivAt w (-K*b t-2*lam*(b t)^3) t)
    (has : a s=b s) (hvs : v s=w s) : ∀ t, a t=b t ∧ v t=w t := by
  let F : ℝ × ℝ → ℝ × ℝ := fun p => (p.2,-K*p.1-2*lam*p.1^3)
  let f := fun t => (a t,v t)
  let g := fun t => (b t,w t)
  have hf (t : ℝ) : HasDerivAt f (F (f t)) t := (ha t).prodMk (hv t)
  have hg (t : ℝ) : HasDerivAt g (F (g t)) t := (hb t).prodMk (hw t)
  have hcF (x : ℝ × ℝ) : ContDiffAt ℝ 1 F x := by unfold F; fun_prop
  let S : Set ℝ := {t | f t=g t}
  have hclosed : IsClosed S := isClosed_eq
    (continuous_iff_continuousAt.2 (fun t => (hf t).continuousAt))
    (continuous_iff_continuousAt.2 (fun t => (hg t).continuousAt))
  have hopen : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    change f t=g t at ht
    obtain ⟨B,U,hU,hLip⟩ := (hcF (f t)).exists_lipschitzOnWith
    have hfm : ∀ᶠ x in 𝓝 t, f x∈U := (hf t).continuousAt.preimage_mem_nhds hU
    have hUg : U∈𝓝 (g t) := by rwa [← ht]
    have hgm : ∀ᶠ x in 𝓝 t, g x∈U := (hg t).continuousAt.preimage_mem_nhds hUg
    exact ODE_solution_unique_of_eventually (v := fun _ => F) (s := fun _ => U)
      (Filter.Eventually.of_forall (fun _ => hLip))
      ((Filter.Eventually.of_forall hf).and hfm)
      ((Filter.Eventually.of_forall hg).and hgm) ht
  have hs : s∈S := Prod.ext has hvs
  have hcl : IsClopen S := by constructor; all_goals assumption
  have hall : S=Set.univ := hcl.eq_univ ⟨s,hs⟩
  intro t
  have ht : t∈S := by rw [hall]; exact Set.mem_univ t
  change f t=g t at ht
  exact ⟨congrArg Prod.fst ht,congrArg Prod.snd ht⟩

/-- Odd scale factor and even velocity follow from the initial data. -/
theorem h4_background_parity {C K lam : ℝ} (b : RadiationCycle C K lam) (t : ℝ) :
    b.a (-t)= -b.a t ∧ b.v (-t)=b.v t := by
  let a := fun x => -b.a (-x)
  let v := fun x => b.v (-x)
  have ha (x : ℝ) : HasDerivAt a (v x) x := by
    have h := ((b.da (-x)).comp x ((hasDerivAt_id x).neg)).neg
    exact h.congr_deriv (by dsimp [v]; ring)
  have hv (x : ℝ) : HasDerivAt v (-K*a x-2*lam*(a x)^3) x := by
    have h := (b.dv (-x)).comp x ((hasDerivAt_id x).neg)
    exact h.congr_deriv (by dsimp [a]; ring)
  have he := h4_background_unique K lam a v b.a b.v 0 ha hv b.da b.dv
    (by simp [a,b.a_zero]) (by simp [v]) t
  dsimp [a,v] at he
  exact ⟨by linarith [he.1],he.2⟩

/-- The two complementary real cycles have exactly reciprocal amplitudes. -/
theorem h4_complementary_amplitudes {C K lam : ℝ}
    (b : RadiationCycle C K lam) (d : RadiationCycle C (-K) lam) :
    K=lam*(d.M-b.M) ∧ C=lam*b.M*d.M := by
  have h : (b.M+d.M)*(K+lam*(b.M-d.M))=0 := by
    linear_combination d.turning-b.turning
  have hsum : b.M+d.M≠0 := ne_of_gt (add_pos b.M_pos d.M_pos)
  have hK : K=lam*(d.M-b.M) := by
    have hz := (mul_eq_zero.mp h).resolve_left hsum
    linarith
  refine ⟨hK,?_⟩
  calc C=b.M*(K+lam*b.M) := b.turning
       _=lam*b.M*d.M := by linear_combination b.M*hK

/-- Factorisation of the first integral and exact turning condition. -/
theorem h4_turning_condition {C K lam : ℝ} (b : RadiationCycle C K lam) (t : ℝ) :
    (b.v t)^2=(b.M-(b.a t)^2)*(K+lam*(b.M+(b.a t)^2)) ∧
      (b.v t=0 ↔ (b.a t)^2=b.M) := by
  have hb : 0<K+lam*b.M := by
    by_contra! h
    have hn := mul_nonpos_of_nonneg_of_nonpos b.M_pos.le h
    linarith [b.turning,b.C_pos]
  have hd : 0<K+lam*(b.M+(b.a t)^2) := by
    nlinarith [mul_nonneg b.lam_pos.le (sq_nonneg (b.a t))]
  have h : (b.v t)^2=(b.M-(b.a t)^2)*(K+lam*(b.M+(b.a t)^2)) := by
    rw [b.friedmann]
    linear_combination b.turning
  refine ⟨h,?_⟩
  constructor
  · intro hz
    rw [hz,zero_pow (by norm_num : (2:ℕ)≠0)] at h
    have hh := (mul_eq_zero.mp h.symm).resolve_right (ne_of_gt hd)
    linarith
  · intro hz
    rw [hz,sub_self,zero_mul] at h
    exact sq_eq_zero_iff.mp h

/-- There is a turning point in the positive open half-cycle. -/
theorem h4_turning_exists {C K lam : ℝ} (b : RadiationCycle C K lam) :
    ∃ s∈Set.Ioo 0 b.L, b.v s=0 ∧ b.a s=Real.sqrt b.M := by
  have h0 : 0<b.v 0 := by rw [b.v_zero]; exact Real.sqrt_pos.2 b.C_pos
  have hL : b.v b.L= -b.v 0 := by simpa only [zero_add] using background_velocity_flip b.a b.v b.L 0 b.da b.anti
  have hc : Continuous (fun t => -b.v t) := continuous_iff_continuousAt.2 (fun t => (b.dv t).continuousAt.neg)
  have hm : (0:ℝ)∈Set.Icc (-b.v 0) (-b.v b.L) := by rw [hL]; constructor <;> linarith
  obtain ⟨s,hs,hv⟩ := intermediate_value_Icc b.L_pos.le hc.continuousOn hm
  have hv' : b.v s=0 := by linarith
  have hs0 : 0<s := by
    by_contra! h
    have he : s=0 := le_antisymm h hs.1
    rw [he] at hv'; linarith
  have hsL : s<b.L := by
    by_contra! h
    have he : s=b.L := le_antisymm hs.2 h
    rw [he,hL] at hv'; linarith
  have ha := b.positive s ⟨hs0,hsL⟩
  have hsq := (h4_turning_condition b s).2.mp hv'
  have hA : b.a s=Real.sqrt b.M := by
    have hh : (b.a s-Real.sqrt b.M)*(b.a s+Real.sqrt b.M)=0 := by
      nlinarith [Real.sq_sqrt b.M_pos.le,hsq]
    rcases mul_eq_zero.mp hh with hh | hh
    · linarith
    · linarith [Real.sqrt_pos.2 b.M_pos]
  exact ⟨s,⟨hs0,hsL⟩,hv',hA⟩

noncomputable def h4QuarterA {C K lam : ℝ} (b : RadiationCycle C K lam) (t : ℝ) : ℝ :=
  Real.sqrt (K+lam*b.M)*b.v t/(K+lam*(b.M+(b.a t)^2))
noncomputable def h4QuarterV {C K lam : ℝ} (b : RadiationCycle C K lam) (t : ℝ) : ℝ :=
  -Real.sqrt (K+lam*b.M)*(K+2*lam*b.M)*b.a t/(K+lam*(b.M+(b.a t)^2))

/-- The quarter-period transformation is a genuine solution of the same ODE. -/
theorem h4_quarter_jet {C K lam : ℝ} (b : RadiationCycle C K lam) (t : ℝ) :
    HasDerivAt (h4QuarterA b) (h4QuarterV b t) t ∧
      HasDerivAt (h4QuarterV b) (-K*h4QuarterA b t-2*lam*(h4QuarterA b t)^3) t := by
  let B := Real.sqrt (K+lam*b.M)
  let D := fun t => K+lam*(b.M+(b.a t)^2)
  have hb : 0<K+lam*b.M := by
    by_contra! h
    have hn := mul_nonpos_of_nonneg_of_nonpos b.M_pos.le h
    linarith [b.turning,b.C_pos]
  have hB : B^2=K+lam*b.M := Real.sq_sqrt hb.le
  have hD : 0<D t := by dsimp [D]; nlinarith [mul_nonneg b.lam_pos.le (sq_nonneg (b.a t))]
  have hd : HasDerivAt D (2*lam*b.a t*b.v t) t := by
    have h := ((((b.da t).pow 2).const_add b.M).const_mul lam).const_add K
    exact h.congr_deriv (by ring)
  have hF := (h4_turning_condition b t).1
  have hF' : (b.v t)^2=(b.M-(b.a t)^2)*D t := hF
  constructor
  · change HasDerivAt (fun x => B*b.v x/D x) (-B*(K+2*lam*b.M)*b.a t/D t) t
    apply (((b.dv t).const_mul B).div hd (ne_of_gt hD)).congr_deriv
    change (B*(-K*b.a t-2*lam*(b.a t)^3)*D t-B*b.v t*(2*lam*b.a t*b.v t))/(D t)^2 = _
    field_simp [ne_of_gt hD]
    dsimp [D] at hF' ⊢
    linear_combination (-2*B*lam*b.a t)*hF'
  · change HasDerivAt (fun x => -B*(K+2*lam*b.M)*b.a x/D x)
      (-K*(B*b.v t/D t)-2*lam*(B*b.v t/D t)^3) t
    apply (((b.da t).const_mul (-B*(K+2*lam*b.M))).div hd (ne_of_gt hD)).congr_deriv
    change ((-B*(K+2*lam*b.M)*b.v t)*D t-(-B*(K+2*lam*b.M)*b.a t)*(2*lam*b.a t*b.v t))/(D t)^2 = _
    field_simp [ne_of_gt hD]
    dsimp [D] at hF' ⊢
    linear_combination (2*lam*B*(b.v t)^3)*hB + (2*lam*B*b.v t*(K+lam*b.M))*hF'

/-- The quarter shift is exact, and the first turning point is at L/2. -/
theorem h4_cycle_quarter_shift {C K lam : ℝ} (b : RadiationCycle C K lam) :
    (∀ t, b.a (t+b.L/2)=h4QuarterA b t ∧ b.v (t+b.L/2)=h4QuarterV b t) ∧
      b.v (b.L/2)=0 ∧ b.a (b.L/2)=Real.sqrt b.M := by
  obtain ⟨s,hs,hvs,has⟩ := h4_turning_exists b
  have hb : 0<K+lam*b.M := by
    by_contra! h
    have hn := mul_nonpos_of_nonneg_of_nonpos b.M_pos.le h
    linarith [b.turning,b.C_pos]
  let B := Real.sqrt (K+lam*b.M)
  have hB : B^2=K+lam*b.M := Real.sq_sqrt hb.le
  have hBp : 0<B := Real.sqrt_pos.2 hb
  have hc : Real.sqrt C=Real.sqrt b.M*B := by
    calc Real.sqrt C = Real.sqrt (b.M*(K+lam*b.M)) := congrArg Real.sqrt b.turning
         _ = Real.sqrt b.M*B := Real.sqrt_mul b.M_pos.le _
  have hA0 : h4QuarterA b 0=Real.sqrt b.M := by
    unfold h4QuarterA
    rw [b.v_zero,b.a_zero,hc]
    change B*(Real.sqrt b.M*B)/(K+lam*(b.M+0^2)) = _
    rw [zero_pow (by norm_num : (2:ℕ)≠0),add_zero,← hB]
    field_simp [ne_of_gt hBp]
  have hV0 : h4QuarterV b 0=0 := by simp [h4QuarterV,b.a_zero]
  have ha (t : ℝ) : HasDerivAt (fun x => b.a (x+s)) (b.v (t+s)) t := by
    simpa [Function.comp_def] using (b.da (t+s)).comp t ((hasDerivAt_id t).add_const s)
  have hv (t : ℝ) : HasDerivAt (fun x => b.v (x+s)) (-K*b.a (t+s)-2*lam*(b.a (t+s))^3) t := by
    simpa [Function.comp_def] using (b.dv (t+s)).comp t ((hasDerivAt_id t).add_const s)
  have he := h4_background_unique K lam (fun x => b.a (x+s)) (fun x => b.v (x+s))
    (h4QuarterA b) (h4QuarterV b) 0 ha hv (fun t => (h4_quarter_jet b t).1) (fun t => (h4_quarter_jet b t).2)
    (by simpa [hA0] using has) (by simpa [hV0] using hvs)
  have h2s : b.a (s+s)=0 := by
    calc b.a (s+s) = h4QuarterA b s := (he s).1
         _ = 0 := by simp [h4QuarterA,hvs]
  obtain ⟨n,hn⟩ := (fg9_zero_lattice b (s+s)).mp h2s
  have hn0 : (0:ℝ)<(n:ℝ) := by
    by_contra! h
    have hh := mul_nonpos_of_nonpos_of_nonneg h b.L_pos.le
    linarith [hs.1]
  have hn2 : (n:ℝ)<2 := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_right h b.L_pos.le
    linarith [hs.2]
  have hn1 : n=1 := by
    have hn0' : (0:ℤ)<n := by exact_mod_cast hn0
    have hn2' : n<2 := by exact_mod_cast hn2
    omega
  rw [hn1,Int.cast_one,one_mul] at hn
  have hs' : s=b.L/2 := by linarith
  rw [hs'] at he hvs has
  exact ⟨he,hvs,has⟩

/-- Exact turning lattice, derived from the already proved zero lattice. -/
theorem h4_turning_lattice {C K lam : ℝ} (b : RadiationCycle C K lam) (t : ℝ) :
    b.v t=0 ↔ ∃ n : ℤ, t=(n:ℝ)*b.L+b.L/2 := by
  have hq := (h4_cycle_quarter_shift b).1
  have hd : 0<K+lam*(b.M+(b.a t)^2) := by
    have hb : 0<K+lam*b.M := by
      by_contra! h
      have hn := mul_nonpos_of_nonneg_of_nonpos b.M_pos.le h
      linarith [b.turning,b.C_pos]
    nlinarith [mul_nonneg b.lam_pos.le (sq_nonneg (b.a t))]
  have hB : Real.sqrt (K+lam*b.M)≠0 := by
    apply ne_of_gt; apply Real.sqrt_pos.2
    by_contra! h
    have hn := mul_nonpos_of_nonneg_of_nonpos b.M_pos.le h
    linarith [b.turning,b.C_pos]
  have he : b.v t=0 ↔ b.a (t+b.L/2)=0 := by
    rw [(hq t).1]
    unfold h4QuarterA
    constructor
    · intro h; rw [h,mul_zero,zero_div]
    · intro h
      exact (mul_eq_zero.mp ((div_eq_zero_iff).mp h |>.resolve_right (ne_of_gt hd))).resolve_left hB
  rw [he,fg9_zero_lattice]
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨n-1,?_⟩
    push_cast; linarith
  · rintro ⟨n,hn⟩
    refine ⟨n+1,?_⟩
    push_cast; linarith

end LemScalar

namespace LemScalar
open Complex Filter Topology

/-- Real Frechet derivative recorded in the two coordinate directions. -/
def H4Jet (f : ℂ → ℝ) (z : ℂ) (dx dy : ℝ) : Prop :=
  ∃ L : ℂ →L[ℝ] ℝ, HasFDerivAt f L z ∧ L 1=dx ∧ L I=dy

theorem h4_jet_re (f : ℝ → ℝ) (z : ℂ) (d : ℝ) (h : HasDerivAt f d z.re) :
    H4Jet (fun w => f w.re) z d 0 := by
  refine ⟨_,h.hasFDerivAt.comp z Complex.reCLM.hasFDerivAt,?_,?_⟩
  · simp [ContinuousLinearMap.comp_apply]
  · simp [ContinuousLinearMap.comp_apply]

theorem h4_jet_im (f : ℝ → ℝ) (z : ℂ) (d : ℝ) (h : HasDerivAt f d z.im) :
    H4Jet (fun w => f w.im) z 0 d := by
  refine ⟨_,h.hasFDerivAt.comp z Complex.imCLM.hasFDerivAt,?_,?_⟩
  · simp [ContinuousLinearMap.comp_apply]
  · simp [ContinuousLinearMap.comp_apply]

theorem h4_jet_const (c : ℝ) (z : ℂ) : H4Jet (fun _ => c) z 0 0 :=
  ⟨0,hasFDerivAt_const c z,by simp,by simp⟩

theorem h4_jet_add {f g : ℂ → ℝ} {z : ℂ} {fx fy gx gy : ℝ}
    (hf : H4Jet f z fx fy) (hg : H4Jet g z gx gy) :
    H4Jet (fun w => f w+g w) z (fx+gx) (fy+gy) := by
  obtain ⟨F,hF,hFx,hFy⟩ := hf
  obtain ⟨G,hG,hGx,hGy⟩ := hg
  exact ⟨_,hF.add hG,by simp [hFx,hGx],by simp [hFy,hGy]⟩

theorem h4_jet_sub {f g : ℂ → ℝ} {z : ℂ} {fx fy gx gy : ℝ}
    (hf : H4Jet f z fx fy) (hg : H4Jet g z gx gy) :
    H4Jet (fun w => f w-g w) z (fx-gx) (fy-gy) := by
  obtain ⟨F,hF,hFx,hFy⟩ := hf
  obtain ⟨G,hG,hGx,hGy⟩ := hg
  exact ⟨_,hF.sub hG,by simp [hFx,hGx],by simp [hFy,hGy]⟩

theorem h4_jet_mul {f g : ℂ → ℝ} {z : ℂ} {fx fy gx gy : ℝ}
    (hf : H4Jet f z fx fy) (hg : H4Jet g z gx gy) :
    H4Jet (fun w => f w*g w) z (fx*g z+f z*gx) (fy*g z+f z*gy) := by
  obtain ⟨F,hF,hFx,hFy⟩ := hf
  obtain ⟨G,hG,hGx,hGy⟩ := hg
  refine ⟨_,hF.mul hG,?_,?_⟩
  · simp [hFx,hGx,smul_eq_mul,mul_comm,add_comm]
  · simp [hFy,hGy,smul_eq_mul,mul_comm,add_comm]

theorem h4_jet_scale {f : ℂ → ℝ} {z : ℂ} {fx fy : ℝ}
    (hf : H4Jet f z fx fy) (c : ℝ) : H4Jet (fun w => c*f w) z (c*fx) (c*fy) := by
  simpa using h4_jet_mul (h4_jet_const c z) hf

theorem h4_jet_sq {f : ℂ → ℝ} {z : ℂ} {fx fy : ℝ} (hf : H4Jet f z fx fy) :
    H4Jet (fun w => (f w)^2) z (2*f z*fx) (2*f z*fy) := by
  have he (r : ℝ) : r*f z+f z*r=2*f z*r := by ring
  simpa [pow_two,he] using h4_jet_mul hf hf

theorem h4_jet_div {f g : ℂ → ℝ} {z : ℂ} {fx fy gx gy : ℝ}
    (hf : H4Jet f z fx fy) (hg : H4Jet g z gx gy) (hn : g z≠0) :
    H4Jet (fun w => f w/g w) z ((fx*g z-f z*gx)/(g z)^2) ((fy*g z-f z*gy)/(g z)^2) := by
  obtain ⟨G,hG,hGx,hGy⟩ := hg
  have hi : H4Jet (fun w => (g w)⁻¹) z (-gx/(g z)^2) (-gy/(g z)^2) := by
    have h := ((hasDerivAt_inv hn).hasFDerivAt).comp z hG
    refine ⟨_,h,?_,?_⟩
    · simp [ContinuousLinearMap.comp_apply,hGx,div_eq_mul_inv,smul_eq_mul]
    · simp [ContinuousLinearMap.comp_apply,hGy,div_eq_mul_inv,smul_eq_mul]
  have h := h4_jet_mul hf hi
  change H4Jet (fun w => f w * (g w)⁻¹) z _ _ at h
  have ex : fx * (g z)⁻¹ + f z * (-gx/(g z)^2) = (fx*g z-f z*gx)/(g z)^2 := by
    field_simp [hn]
    ring
  have ey : fy * (g z)⁻¹ + f z * (-gy/(g z)^2) = (fy*g z-f z*gy)/(g z)^2 := by
    field_simp [hn]
    ring
  rw [ex,ey] at h
  simpa only [div_eq_mul_inv] using h

/-- Cauchy-Riemann equations give the actual complex derivative, not just
formal equality of partial derivatives. -/
theorem h4_jet_holomorphic {f g : ℂ → ℝ} {z : ℂ} {fx fy gx gy : ℝ}
    (hf : H4Jet f z fx fy) (hg : H4Jet g z gx gy)
    (h1 : fx=gy) (h2 : fy= -gx) :
    HasDerivAt (fun w => (f w:ℂ)+I*(g w:ℂ)) ((fx:ℂ)+I*(gx:ℂ)) z := by
  obtain ⟨F,hF,hFx,hFy⟩ := hf
  obtain ⟨G,hG,hGx,hGy⟩ := hg
  have hf' := Complex.ofRealCLM.hasFDerivAt.comp z hF
  have hg' := Complex.ofRealCLM.hasFDerivAt.comp z hG
  have h := hf'.add (hg'.const_mul I)
  change HasFDerivAt (fun w => (f w:ℂ)+I*(g w:ℂ)) _ z at h
  have hx : (fderiv ℝ (fun w => (f w:ℂ)+I*(g w:ℂ)) z) 1=(fx:ℂ)+I*(gx:ℂ) := by
    rw [h.fderiv]
    simp [ContinuousLinearMap.comp_apply,hFx,hGx]
  have hy : (fderiv ℝ (fun w => (f w:ℂ)+I*(g w:ℂ)) z) I=(fy:ℂ)+I*(gy:ℂ) := by
    rw [h.fderiv]
    simp [ContinuousLinearMap.comp_apply,hFy,hGy]
  have hc : (fderiv ℝ (fun w => (f w:ℂ)+I*(g w:ℂ)) z) I=
      I • (fderiv ℝ (fun w => (f w:ℂ)+I*(g w:ℂ)) z) 1 := by
    rw [hy,hx,h1,h2]
    push_cast
    rw [smul_eq_mul,mul_add,← mul_assoc,I_mul_I]
    ring
  have hder := complexOfReal_hasDerivAt h.differentiableAt hc
  apply hder.congr_deriv
  exact hx

/-- The two charts are assembled from genuinely global real cycles. -/
noncomputable def h4D {C K lam : ℝ} (b : RadiationCycle C K lam) (d : RadiationCycle C (-K) lam) (z : ℂ) : ℝ :=
  C-lam*(b.a z.re)^2*(d.a z.im)^2
noncomputable def h4S {C K lam : ℝ} (b : RadiationCycle C K lam) (d : RadiationCycle C (-K) lam) (z : ℂ) : ℝ :=
  (b.a z.re)^2+(d.a z.im)^2
noncomputable def h4ARe {C K lam : ℝ} (b : RadiationCycle C K lam) (d : RadiationCycle C (-K) lam) (z : ℂ) : ℝ :=
  Real.sqrt C*(b.a z.re*d.v z.im)/h4D b d z
noncomputable def h4AIm {C K lam : ℝ} (b : RadiationCycle C K lam) (d : RadiationCycle C (-K) lam) (z : ℂ) : ℝ :=
  Real.sqrt C*(d.a z.im*b.v z.re)/h4D b d z
noncomputable def h4RRe {C K lam : ℝ} (b : RadiationCycle C K lam) (d : RadiationCycle C (-K) lam) (z : ℂ) : ℝ :=
  b.a z.re*d.v z.im/(Real.sqrt C*h4S b d z)
noncomputable def h4RIm {C K lam : ℝ} (b : RadiationCycle C K lam) (d : RadiationCycle C (-K) lam) (z : ℂ) : ℝ :=
  -(d.a z.im*b.v z.re)/(Real.sqrt C*h4S b d z)
noncomputable def h4A {C K lam : ℝ} (b : RadiationCycle C K lam) (d : RadiationCycle C (-K) lam) (z : ℂ) : ℂ :=
  (h4ARe b d z:ℂ)+I*(h4AIm b d z:ℂ)
noncomputable def h4R {C K lam : ℝ} (b : RadiationCycle C K lam) (d : RadiationCycle C (-K) lam) (z : ℂ) : ℂ :=
  (h4RRe b d z:ℂ)+I*(h4RIm b d z:ℂ)

/-- Norm identity simultaneously gives the overlap and the zero classification. -/
theorem h4_rectangle_norm (p q v w C K lam : ℝ)
    (hv : v^2=C-K*p^2-lam*p^4) (hw : w^2=C+K*q^2-lam*q^4) :
    p^2*w^2+q^2*v^2=(p^2+q^2)*(C-lam*p^2*q^2) := by
  linear_combination q^2*hv+p^2*hw

/-- The rectangle denominator is nonnegative and vanishes exactly at the
simultaneous turning points. -/
theorem h4_rectangle_denominator {C K lam : ℝ} (b : RadiationCycle C K lam) (d : RadiationCycle C (-K) lam) (z : ℂ) :
    0≤h4D b d z ∧ (h4D b d z=0 ↔ b.v z.re=0 ∧ d.v z.im=0) := by
  have hC := (h4_complementary_amplitudes b d).2
  have he : h4D b d z=lam*((b.M-(b.a z.re)^2)*d.M+(b.a z.re)^2*(d.M-(d.a z.im)^2)) := by
    unfold h4D
    linear_combination hC
  have h1 := mul_nonneg (sub_nonneg.mpr (b.bound z.re)) d.M_pos.le
  have h2 := mul_nonneg (sq_nonneg (b.a z.re)) (sub_nonneg.mpr (d.bound z.im))
  refine ⟨by rw [he]; exact mul_nonneg b.lam_pos.le (add_nonneg h1 h2),?_⟩
  constructor
  · intro hz
    have hz' : (b.M-(b.a z.re)^2)*d.M+(b.a z.re)^2*(d.M-(d.a z.im)^2)=0 := by
      rw [he] at hz; exact (mul_eq_zero.mp hz).resolve_left (ne_of_gt b.lam_pos)
    have h1' : (b.M-(b.a z.re)^2)*d.M=0 := by linarith
    have h2' : (b.a z.re)^2*(d.M-(d.a z.im)^2)=0 := by linarith
    have hp : (b.a z.re)^2=b.M := by
      have h := (mul_eq_zero.mp h1').resolve_right (ne_of_gt d.M_pos)
      linarith
    have hq : (d.a z.im)^2=d.M := by
      rw [hp] at h2'
      have h := (mul_eq_zero.mp h2').resolve_left (ne_of_gt b.M_pos)
      linarith
    exact ⟨(h4_turning_condition b z.re).2.mpr hp,(h4_turning_condition d z.im).2.mpr hq⟩
  · rintro ⟨hp,hq⟩
    unfold h4D
    rw [(h4_turning_condition b z.re).2.mp hp,(h4_turning_condition d z.im).2.mp hq]
    exact sub_eq_zero.mpr hC

theorem h4_rectangle_cover {C K lam : ℝ} (b : RadiationCycle C K lam) (d : RadiationCycle C (-K) lam) (z : ℂ) :
    h4D b d z≠0 ∨ h4S b d z≠0 := by
  by_cases h : h4S b d z=0
  · left
    have hp : b.a z.re=0 := by unfold h4S at h; nlinarith [sq_nonneg (d.a z.im)]
    unfold h4D; rw [hp]; simpa using ne_of_gt b.C_pos
  · exact Or.inr h

/-- Continuous denominators, so both holomorphic chart domains are open. -/
theorem h4_rectangle_continuous {C K lam : ℝ} (b : RadiationCycle C K lam) (d : RadiationCycle C (-K) lam) :
    Continuous (h4D b d) ∧ Continuous (h4S b d) := by
  have hp := (cycle_continuous b).comp Complex.continuous_re
  have hq := (cycle_continuous d).comp Complex.continuous_im
  constructor
  · unfold h4D; exact continuous_const.sub ((continuous_const.mul (hp.pow 2)).mul (hq.pow 2))
  · unfold h4S; exact (hp.pow 2).add (hq.pow 2)

/-- The polynomial Cauchy-Riemann identities of the first chart. -/
theorem h4_A_CR (p q v w C K lam : ℝ)
    (hv : v^2=C-K*p^2-lam*p^4) (hw : w^2=C+K*q^2-lam*q^4) :
    let D := C-lam*p^2*q^2
    v*w*D-p*w*(-2*lam*p*v*q^2)=w*v*D-q*v*(-2*lam*p^2*q*w) ∧
      p*(K*q-2*lam*q^3)*D-p*w*(-2*lam*p^2*q*w)=
        -(q*(-K*p-2*lam*p^3)*D-q*v*(-2*lam*p*v*q^2)) := by
  dsimp only
  constructor
  · ring
  · linear_combination (2*lam*p*q^3)*hv+(2*lam*p^3*q)*hw

/-- The reciprocal chart has no hidden singularity at the turning grid. -/
theorem h4_R_CR (p q v w C K lam : ℝ)
    (hv : v^2=C-K*p^2-lam*p^4) (hw : w^2=C+K*q^2-lam*q^4) :
    let S := p^2+q^2
    v*w*S-p*w*(2*p*v)= -w*v*S+q*v*(2*q*w) ∧
      p*(K*q-2*lam*q^3)*S-p*w*(2*q*w)=
        -(-q*(-K*p-2*lam*p^3)*S+q*v*(2*p*v)) := by
  dsimp only
  constructor
  · ring
  · linear_combination (2*p*q)*hv-(2*p*q)*hw

/-- Exact complex derivative in the finite chart. -/
theorem h4_A_deriv {C K lam : ℝ} (b : RadiationCycle C K lam) (d : RadiationCycle C (-K) lam) (z : ℂ)
    (hn : h4D b d z≠0) :
    let p := b.a z.re; let v := b.v z.re; let q := d.a z.im; let w := d.v z.im
    let D := h4D b d z; let c := Real.sqrt C
    HasDerivAt (h4A b d)
      (((c*(v*w*D-p*w*(-2*lam*p*v*q^2))/D^2:ℝ):ℂ)+I*((c*(q*(-K*p-2*lam*p^3)*D-q*v*(-2*lam*p*v*q^2))/D^2:ℝ):ℂ)) z := by
  dsimp only
  let p := b.a z.re; let v := b.v z.re; let q := d.a z.im; let w := d.v z.im
  let D := h4D b d z; let c := Real.sqrt C
  have hp := h4_jet_re b.a z v (b.da z.re)
  have hv := h4_jet_re b.v z (-K*p-2*lam*p^3) (b.dv z.re)
  have hq := h4_jet_im d.a z w (d.da z.im)
  have hw := h4_jet_im d.v z (K*q-2*lam*q^3) (by simpa only [neg_neg] using d.dv z.im)
  have hD : H4Jet (h4D b d) z (-2*lam*p*v*q^2) (-2*lam*p^2*q*w) := by
    have h := h4_jet_sub (h4_jet_const C z) (h4_jet_mul (h4_jet_scale (h4_jet_sq hp) lam) (h4_jet_sq hq))
    change H4Jet (h4D b d) z _ _ at h
    convert h using 1 <;> dsimp [p,v,q,w] <;> ring
  have hU : H4Jet (fun x => c*(b.a x.re*d.v x.im)) z (c*(v*w)) (c*(p*(K*q-2*lam*q^3))) := by
    simpa [p,v,q,w] using h4_jet_scale (h4_jet_mul hp hw) c
  have hJ : H4Jet (fun x => c*(d.a x.im*b.v x.re)) z (c*(q*(-K*p-2*lam*p^3))) (c*(w*v)) := by
    simpa [p,v,q,w] using h4_jet_scale (h4_jet_mul hq hv) c
  have hx := h4_jet_div hU hD hn
  have hy := h4_jet_div hJ hD hn
  change H4Jet (h4ARe b d) z _ _ at hx
  change H4Jet (h4AIm b d) z _ _ at hy
  have hc := h4_A_CR p q v w C K lam (b.friedmann z.re) (by simpa only [neg_mul,sub_neg_eq_add] using d.friedmann z.im)
  -- Explicitly apply the numerator identities before dividing.
  have hcr1 : (c*(v*w)*D-c*(p*w)*(-2*lam*p*v*q^2))/D^2=
      (c*(w*v)*D-c*(q*v)*(-2*lam*p^2*q*w))/D^2 := by ring
  have hcr2 : (c*(p*(K*q-2*lam*q^3))*D-c*(p*w)*(-2*lam*p^2*q*w))/D^2=
      -((c*(q*(-K*p-2*lam*p^3))*D-c*(q*v)*(-2*lam*p*v*q^2))/D^2) := by
    have h := hc.2
    change p*(K*q-2*lam*q^3)*D-p*w*(-2*lam*p^2*q*w)=
      -(q*(-K*p-2*lam*p^3)*D-q*v*(-2*lam*p*v*q^2)) at h
    calc
      _ = c*(p*(K*q-2*lam*q^3)*D-p*w*(-2*lam*p^2*q*w))/D^2 := by ring
      _ = c*(-(q*(-K*p-2*lam*p^3)*D-q*v*(-2*lam*p*v*q^2)))/D^2 := by rw [h]
      _ = _ := by ring
  have hh := h4_jet_holomorphic hx hy hcr1 hcr2
  apply hh.congr_deriv
  push_cast
  ring

end LemScalar

namespace LemScalar
open Complex Filter Topology

theorem h4_R_deriv {C K lam : ℝ} (b : RadiationCycle C K lam) (d : RadiationCycle C (-K) lam) (z : ℂ)
    (hn : h4S b d z≠0) :
    DifferentiableAt ℂ (h4R b d) z := by
  let p := b.a z.re
  let v := b.v z.re
  let q := d.a z.im
  let w := d.v z.im
  let S := h4S b d z
  let c := Real.sqrt C
  have hp := h4_jet_re b.a z v (b.da z.re)
  have hv := h4_jet_re b.v z (-K*p-2*lam*p^3) (b.dv z.re)
  have hq := h4_jet_im d.a z w (d.da z.im)
  have hw := h4_jet_im d.v z (K*q-2*lam*q^3) (by simpa only [neg_neg] using d.dv z.im)
  have hS : H4Jet (h4S b d) z (2*p*v) (2*q*w) := by
    change H4Jet (fun x => (b.a x.re)^2+(d.a x.im)^2) z (2*p*v) (2*q*w)
    simpa [p,q,v,w] using h4_jet_add (h4_jet_sq hp) (h4_jet_sq hq)
  have hDen := h4_jet_scale hS c
  have hU : H4Jet (fun x => b.a x.re*d.v x.im) z (v*w) (p*(K*q-2*lam*q^3)) := by
    simpa [p,v,q,w] using h4_jet_mul hp hw
  have hJ : H4Jet (fun x => -(d.a x.im*b.v x.re)) z (-(q*(-K*p-2*lam*p^3))) (-(w*v)) := by
    simpa [p,v,q,w] using h4_jet_scale (h4_jet_mul hq hv) (-1)
  have hc0 : c≠0 := ne_of_gt (Real.sqrt_pos.2 b.C_pos)
  have hdn : c*h4S b d z≠0 := mul_ne_zero hc0 hn
  have hx := h4_jet_div hU hDen hdn
  have hy := h4_jet_div hJ hDen hdn
  change H4Jet (h4RRe b d) z _ _ at hx
  change H4Jet (h4RIm b d) z _ _ at hy
  have hc := h4_R_CR p q v w C K lam (b.friedmann z.re) (by simpa only [neg_mul,sub_neg_eq_add] using d.friedmann z.im)
  have hcr1 : (v*w*(c*S)-p*w*(c*(2*p*v)))/(c*S)^2=
      (-(w*v)*(c*S)-(-(q*v))*(c*(2*q*w)))/(c*S)^2 := by
    dsimp [S,h4S,p,q]
    ring
  have hcr2 : (p*(K*q-2*lam*q^3)*(c*S)-p*w*(c*(2*q*w)))/(c*S)^2=
      -((-(q*(-K*p-2*lam*p^3))*(c*S)-(-(q*v))*(c*(2*p*v)))/(c*S)^2) := by
    have h := hc.2
    change p*(K*q-2*lam*q^3)*S-p*w*(2*q*w)=
      -(-q*(-K*p-2*lam*p^3)*S+q*v*(2*p*v)) at h
    calc
      _ = c*(p*(K*q-2*lam*q^3)*S-p*w*(2*q*w))/(c*S)^2 := by ring
      _ = c*(-(-q*(-K*p-2*lam*p^3)*S+q*v*(2*p*v)))/(c*S)^2 := by rw [h]
      _ = _ := by ring
  exact (h4_jet_holomorphic hx hy hcr1 hcr2).differentiableAt

theorem h4_charts_inverse {C K lam : ℝ} (b : RadiationCycle C K lam) (d : RadiationCycle C (-K) lam) (z : ℂ)
    (hd : h4D b d z≠0) (hs : h4S b d z≠0) : h4A b d z*h4R b d z=1 := by
  have hc : Real.sqrt C≠0 := ne_of_gt (Real.sqrt_pos.2 b.C_pos)
  have hn := h4_rectangle_norm (b.a z.re) (d.a z.im) (b.v z.re) (d.v z.im) C K lam
    (b.friedmann z.re) (by simpa only [neg_mul,sub_neg_eq_add] using d.friedmann z.im)
  change (b.a z.re)^2*(d.v z.im)^2+(d.a z.im)^2*(b.v z.re)^2=h4S b d z*h4D b d z at hn
  have ar : (h4A b d z).re = h4ARe b d z := by simp only [h4A,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]; ring
  have ai : (h4A b d z).im = h4AIm b d z := by simp only [h4A,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]; ring
  have rr : (h4R b d z).re = h4RRe b d z := by simp only [h4R,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]; ring
  have ri : (h4R b d z).im = h4RIm b d z := by simp only [h4R,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]; ring
  apply Complex.ext
  · rw [Complex.mul_re,ar,ai,rr,ri,Complex.one_re]
    unfold h4ARe h4AIm h4RRe h4RIm
    field_simp [hd,hs,hc]
    nlinarith only [hn]
  · rw [Complex.mul_im,ar,ai,rr,ri,Complex.one_im]
    unfold h4ARe h4AIm h4RRe h4RIm
    ring

theorem h4_A_analytic {C K lam : ℝ} (b : RadiationCycle C K lam) (d : RadiationCycle C (-K) lam) (z : ℂ)
    (hd : h4D b d z≠0) : AnalyticAt ℂ (h4A b d) z := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [(h4_rectangle_continuous b d).1.continuousAt.eventually_ne hd] with w hw
  exact (h4_A_deriv b d w hw).differentiableAt

theorem h4_R_analytic {C K lam : ℝ} (b : RadiationCycle C K lam) (d : RadiationCycle C (-K) lam) (z : ℂ)
    (hs : h4S b d z≠0) : AnalyticAt ℂ (h4R b d) z := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [(h4_rectangle_continuous b d).2.continuousAt.eventually_ne hs] with w hw
  exact h4_R_deriv b d w hw

theorem h4_chart_reciprocal {C K lam : ℝ} (b : RadiationCycle C K lam) (d : RadiationCycle C (-K) lam) (z : ℂ) :
    h4A b d z=(h4R b d z)⁻¹ := by
  by_cases hd : h4D b d z=0
  · have hv := (h4_rectangle_denominator b d z).2.mp hd
    simp [h4A,h4R,h4ARe,h4AIm,h4RRe,h4RIm,hd,hv.1,hv.2]
  · by_cases hs : h4S b d z=0
    · have hp : b.a z.re=0 := by unfold h4S at hs; nlinarith [sq_nonneg (d.a z.im)]
      have hq : d.a z.im=0 := by unfold h4S at hs; nlinarith [sq_nonneg (b.a z.re)]
      simp [h4A,h4R,h4ARe,h4AIm,h4RRe,h4RIm,hp,hq]
    · have h := h4_charts_inverse b d z hd hs
      have hr : h4R b d z≠0 := by intro hz; rw [hz,mul_zero] at h; norm_num at h
      rw [← one_div]
      exact (eq_div_iff hr).2 h

theorem h4_global_meromorphic {C K lam : ℝ} (b : RadiationCycle C K lam) (d : RadiationCycle C (-K) lam) :
    ∀ z, MeromorphicAt (h4A b d) z := by
  intro z
  rcases h4_rectangle_cover b d z with hd | hs
  · exact (h4_A_analytic b d z hd).meromorphicAt
  · have he : h4A b d = fun w => (h4R b d w)⁻¹ := funext (h4_chart_reciprocal b d)
    rw [he]
    exact (h4_R_analytic b d z hs).meromorphicAt.inv

theorem h4_zero_grid {C K lam : ℝ} (b : RadiationCycle C K lam) (d : RadiationCycle C (-K) lam) (z : ℂ)
    (hd : h4D b d z≠0) :
    h4A b d z=0 ↔ ∃ m n : ℤ, z.re=(m:ℝ)*b.L ∧ z.im=(n:ℝ)*d.L := by
  constructor
  · intro hz
    have hs : h4S b d z=0 := by
      by_contra h
      have hh := h4_charts_inverse b d z hd h
      rw [hz,zero_mul] at hh; norm_num at hh
    have hp : b.a z.re=0 := by unfold h4S at hs; nlinarith [sq_nonneg (d.a z.im)]
    have hq : d.a z.im=0 := by unfold h4S at hs; nlinarith [sq_nonneg (b.a z.re)]
    obtain ⟨m,hm⟩ := (fg9_zero_lattice b z.re).mp hp
    obtain ⟨n,hn⟩ := (fg9_zero_lattice d z.im).mp hq
    exact ⟨m,n,hm,hn⟩
  · rintro ⟨m,n,hm,hn⟩
    have hp := (fg9_zero_lattice b z.re).mpr ⟨m,hm⟩
    have hq := (fg9_zero_lattice d z.im).mpr ⟨n,hn⟩
    simp [h4A,h4ARe,h4AIm,hp,hq]

theorem h4_pole_grid {C K lam : ℝ} (b : RadiationCycle C K lam) (d : RadiationCycle C (-K) lam) (z : ℂ) :
    h4D b d z=0 ↔ ∃ m n : ℤ, z.re=(m:ℝ)*b.L+b.L/2 ∧ z.im=(n:ℝ)*d.L+d.L/2 := by
  rw [(h4_rectangle_denominator b d z).2,h4_turning_lattice,h4_turning_lattice]
  constructor
  · rintro ⟨⟨m,hm⟩,⟨n,hn⟩⟩; exact ⟨m,n,hm,hn⟩
  · rintro ⟨m,n,hm,hn⟩; exact ⟨⟨m,hm⟩,⟨n,hn⟩⟩

theorem h4_real_restriction {C K lam : ℝ} (b : RadiationCycle C K lam) (d : RadiationCycle C (-K) lam) (t : ℝ) :
    h4A b d (t:ℂ)=(b.a t:ℂ) := by
  have hc := Real.sq_sqrt b.C_pos.le
  apply Complex.ext
  · simp [h4A,h4ARe,h4D,d.a_zero,d.v_zero]
    apply (div_eq_iff (ne_of_gt b.C_pos)).2
    linear_combination b.a t*hc
  · simp [h4A,h4AIm,h4D,d.a_zero]

end LemScalar

namespace LemScalar
open Complex

theorem h4_real_antiperiod {C K lam : ℝ} (b : RadiationCycle C K lam) (d : RadiationCycle C (-K) lam) (z : ℂ) :
    h4A b d (z+(b.L:ℂ)) = -h4A b d z := by
  have hv := background_velocity_flip b.a b.v b.L z.re b.da b.anti
  apply Complex.ext <;> simp [h4A,h4ARe,h4AIm,h4D,Complex.add_re,Complex.add_im,b.anti,hv,neg_mul,mul_neg,neg_div] <;> ring

theorem h4_imag_antiperiod {C K lam : ℝ} (b : RadiationCycle C K lam) (d : RadiationCycle C (-K) lam) (z : ℂ) :
    h4A b d (z+I*(d.L:ℂ)) = -h4A b d z := by
  have hv := background_velocity_flip d.a d.v d.L z.im d.da d.anti
  apply Complex.ext <;> simp [h4A,h4ARe,h4AIm,h4D,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,d.anti,hv,neg_mul,mul_neg,neg_div] <;> ring

theorem h4_square_real_period {C K lam : ℝ} (b : RadiationCycle C K lam) (d : RadiationCycle C (-K) lam) :
    Function.Periodic (fun z => (h4A b d z)^2) (b.L:ℂ) := by
  intro z
  change (h4A b d (z+(b.L:ℂ)))^2 = (h4A b d z)^2
  rw [h4_real_antiperiod]
  ring

theorem h4_square_imag_period {C K lam : ℝ} (b : RadiationCycle C K lam) (d : RadiationCycle C (-K) lam) :
    Function.Periodic (fun z => (h4A b d z)^2) (I*(d.L:ℂ)) := by
  intro z
  change (h4A b d (z+I*(d.L:ℂ)))^2 = (h4A b d z)^2
  rw [h4_imag_antiperiod]
  ring

end LemScalar

#print axioms LemScalar.h4_background_unique
#print axioms LemScalar.h4_background_parity
#print axioms LemScalar.h4_complementary_amplitudes
#print axioms LemScalar.h4_turning_condition
#print axioms LemScalar.h4_turning_exists
#print axioms LemScalar.h4_quarter_jet
#print axioms LemScalar.h4_cycle_quarter_shift
#print axioms LemScalar.h4_turning_lattice
#print axioms LemScalar.h4_jet_re
#print axioms LemScalar.h4_jet_im
#print axioms LemScalar.h4_jet_const
#print axioms LemScalar.h4_jet_add
#print axioms LemScalar.h4_jet_sub
#print axioms LemScalar.h4_jet_mul
#print axioms LemScalar.h4_jet_scale
#print axioms LemScalar.h4_jet_sq
#print axioms LemScalar.h4_jet_div
#print axioms LemScalar.h4_jet_holomorphic
#print axioms LemScalar.h4_rectangle_norm
#print axioms LemScalar.h4_rectangle_denominator
#print axioms LemScalar.h4_rectangle_cover
#print axioms LemScalar.h4_rectangle_continuous
#print axioms LemScalar.h4_A_CR
#print axioms LemScalar.h4_R_CR
#print axioms LemScalar.h4_A_deriv
#print axioms LemScalar.h4_R_deriv
#print axioms LemScalar.h4_charts_inverse
#print axioms LemScalar.h4_A_analytic
#print axioms LemScalar.h4_R_analytic
#print axioms LemScalar.h4_chart_reciprocal
#print axioms LemScalar.h4_global_meromorphic
#print axioms LemScalar.h4_zero_grid
#print axioms LemScalar.h4_pole_grid
#print axioms LemScalar.h4_real_restriction
#print axioms LemScalar.h4_real_antiperiod
#print axioms LemScalar.h4_imag_antiperiod
#print axioms LemScalar.h4_square_real_period
#print axioms LemScalar.h4_square_imag_period

namespace LemScalar
open Complex Filter Topology

theorem h7_R_derivative {C K lam : ℝ} (b : RadiationCycle C K lam) (d : RadiationCycle C (-K) lam) (z : ℂ)
    (hn : h4S b d z≠0) :
    let p := b.a z.re; let v := b.v z.re; let q := d.a z.im; let w := d.v z.im
    let S := h4S b d z; let c := Real.sqrt C
    HasDerivAt (h4R b d)
      (((((v*w*(c*S)-p*w*(c*(2*p*v)))/(c*S)^2 : ℝ) : ℂ)) +
        I * (((-(q*(-K*p-2*lam*p^3))*(c*S)-(-(q*v))*(c*(2*p*v)))/(c*S)^2 : ℝ) : ℂ)) z := by
  dsimp only
  let p := b.a z.re
  let v := b.v z.re
  let q := d.a z.im
  let w := d.v z.im
  let S := h4S b d z
  let c := Real.sqrt C
  have hp := h4_jet_re b.a z v (b.da z.re)
  have hv := h4_jet_re b.v z (-K*p-2*lam*p^3) (b.dv z.re)
  have hq := h4_jet_im d.a z w (d.da z.im)
  have hw := h4_jet_im d.v z (K*q-2*lam*q^3) (by simpa only [neg_neg] using d.dv z.im)
  have hS : H4Jet (h4S b d) z (2*p*v) (2*q*w) := by
    change H4Jet (fun x => (b.a x.re)^2+(d.a x.im)^2) z (2*p*v) (2*q*w)
    simpa [p,q,v,w] using h4_jet_add (h4_jet_sq hp) (h4_jet_sq hq)
  have hDen := h4_jet_scale hS c
  have hU : H4Jet (fun x => b.a x.re*d.v x.im) z (v*w) (p*(K*q-2*lam*q^3)) := by
    simpa [p,v,q,w] using h4_jet_mul hp hw
  have hJ : H4Jet (fun x => -(d.a x.im*b.v x.re)) z (-(q*(-K*p-2*lam*p^3))) (-(w*v)) := by
    simpa [p,v,q,w] using h4_jet_scale (h4_jet_mul hq hv) (-1)
  have hc0 : c≠0 := ne_of_gt (Real.sqrt_pos.2 b.C_pos)
  have hdn : c*h4S b d z≠0 := mul_ne_zero hc0 hn
  have hx := h4_jet_div hU hDen hdn
  have hy := h4_jet_div hJ hDen hdn
  change H4Jet (h4RRe b d) z _ _ at hx
  change H4Jet (h4RIm b d) z _ _ at hy
  have hc := h4_R_CR p q v w C K lam (b.friedmann z.re) (by simpa only [neg_mul,sub_neg_eq_add] using d.friedmann z.im)
  have hcr1 : (v*w*(c*S)-p*w*(c*(2*p*v)))/(c*S)^2=
      (-(w*v)*(c*S)-(-(q*v))*(c*(2*q*w)))/(c*S)^2 := by
    dsimp [S,h4S,p,q]
    ring
  have hcr2 : (p*(K*q-2*lam*q^3)*(c*S)-p*w*(c*(2*q*w)))/(c*S)^2=
      -((-(q*(-K*p-2*lam*p^3))*(c*S)-(-(q*v))*(c*(2*p*v)))/(c*S)^2) := by
    have h := hc.2
    change p*(K*q-2*lam*q^3)*S-p*w*(2*q*w)=
      -(-q*(-K*p-2*lam*p^3)*S+q*v*(2*p*v)) at h
    calc
      _ = c*(p*(K*q-2*lam*q^3)*S-p*w*(2*q*w))/(c*S)^2 := by ring
      _ = c*(-(-q*(-K*p-2*lam*p^3)*S+q*v*(2*p*v)))/(c*S)^2 := by rw [h]
      _ = _ := by ring
  exact h4_jet_holomorphic hx hy hcr1 hcr2


/-- At a simultaneous turning point the reciprocal chart has a simple zero. -/
theorem h7_pole_simple {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) (z : ℂ) (hd : h4D b d z = 0) :
    h4R b d z = 0 ∧ AnalyticAt ℂ (h4R b d) z ∧ deriv (h4R b d) z ≠ 0 := by
  have hs := (h4_rectangle_cover b d z).resolve_left (fun h => h hd)
  have hv := (h4_rectangle_denominator b d z).2.mp hd
  have hp := (h4_turning_condition b z.re).2.mp hv.1
  have hq := (h4_turning_condition d z.im).2.mp hv.2
  have hp0 : b.a z.re ≠ 0 := by intro h; rw [h] at hp; nlinarith [b.M_pos]
  have hq0 : d.a z.im ≠ 0 := by intro h; rw [h] at hq; nlinarith [d.M_pos]
  have hh : 0 < K+2*lam*b.M := by
    have hK := (h4_complementary_amplitudes b d).1
    nlinarith [mul_pos b.lam_pos b.M_pos,mul_pos b.lam_pos d.M_pos]
  have ha : -K*b.a z.re-2*lam*(b.a z.re)^3 ≠ 0 := by
    have he : -K*b.a z.re-2*lam*(b.a z.re)^3 = -(b.a z.re)*(K+2*lam*b.M) := by
      linear_combination (-2*lam*b.a z.re)*hp
    rw [he]
    exact mul_ne_zero (neg_ne_zero.mpr hp0) (ne_of_gt hh)
  refine ⟨by simp [h4R,h4RRe,h4RIm,hv.1,hv.2],h4_R_analytic b d z hs,?_⟩
  have h := (h7_R_derivative b d z hs).deriv
  rw [h]
  simp only [hv.1,hv.2,zero_mul,mul_zero,sub_zero,neg_zero,zero_div,Complex.ofReal_zero,zero_add]
  have hc : Real.sqrt C ≠ 0 := ne_of_gt (Real.sqrt_pos.2 b.C_pos)
  have hn : -(d.a z.im * (-K*b.a z.re-2*lam*(b.a z.re)^3)) * (Real.sqrt C*h4S b d z) / (Real.sqrt C*h4S b d z)^2 ≠ 0 :=
    div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hq0 ha)) (mul_ne_zero hc hs)) (pow_ne_zero _ (mul_ne_zero hc hs))
  exact mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hn)

/-- An actual local pole factor, rather than just the zero of a denominator. -/
theorem h7_pole_factor {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) (z : ℂ) (hd : h4D b d z = 0) :
    ∃ B : ℂ → ℂ, AnalyticAt ℂ B 0 ∧ B 0 ≠ 0 ∧
      ∀ w : ℂ, h4A b d (w+z) = (w*B w)⁻¹ := by
  obtain ⟨hz,han,hne⟩ := h7_pole_simple b d z hd
  let g : ℂ → ℂ := fun w => w+z
  let f : ℂ → ℂ := (h4R b d) ∘ g
  have ht : AnalyticAt ℂ g 0 := by unfold g; fun_prop
  have ha : AnalyticAt ℂ (h4R b d) (g 0) := by simpa [g] using han
  have hf : AnalyticAt ℂ f 0 := ha.comp ht
  have h0 : f 0 = 0 := by simpa [f,g] using hz
  obtain ⟨B,hB,hB0,hfac⟩ := h1_analytic_factor f hf h0
  have hder : deriv f 0 = deriv (h4R b d) z := by
    have hg : HasDerivAt g 1 0 := by
      simpa [g] using (hasDerivAt_id (0:ℂ)).add_const z
    have hR : HasDerivAt (h4R b d) (deriv (h4R b d) z) (g 0) := by
      simpa [g] using han.differentiableAt.hasDerivAt
    have hh : HasDerivAt f (deriv (h4R b d) z * 1) 0 := hR.comp 0 hg
    simpa only [mul_one] using hh.deriv
  refine ⟨B,hB,by rw [hB0,hder]; exact hne,?_⟩
  intro w
  rw [h4_chart_reciprocal]
  exact congrArg Inv.inv (hfac w)

/-- Both primitive lattice generators and all integer combinations are periods. -/
theorem h7_square_lattice_period {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) (m n : ℤ) :
    Function.Periodic (fun z => (h4A b d z)^2) ((m:ℂ)*(b.L:ℂ)+(n:ℂ)*(I*(d.L:ℂ))) := by
  have hm := (h4_square_real_period b d).int_mul m
  have hn := (h4_square_imag_period b d).int_mul n
  intro z
  have hm' := hm z
  have hn' := hn (z+(m:ℂ)*(b.L:ℂ))
  change h4A b d (z+((m:ℂ)*(b.L:ℂ)+(n:ℂ)*(I*(d.L:ℂ)))) ^ 2 = h4A b d z ^ 2
  rw [← add_assoc]
  exact hn'.trans hm'

/-- Every translation preserving the actual pole set belongs to the rectangle lattice. -/
theorem h7_pole_preserving_period {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) (t : ℂ)
    (h : ∀ z, h4D b d z = 0 → h4D b d (z+t) = 0) :
    ∃ m n : ℤ, t.re=(m:ℝ)*b.L ∧ t.im=(n:ℝ)*d.L := by
  let z : ℂ := (b.L/2:ℝ)+I*(d.L/2:ℝ)
  have hr : z.re = b.L/2 := by simp [z,Complex.add_re,Complex.mul_re]
  have hi : z.im = d.L/2 := by simp [z,Complex.add_im,Complex.mul_im]
  have hz : h4D b d z = 0 := (h4_pole_grid b d z).2 ⟨0,0,by simpa using hr,by simpa using hi⟩
  obtain ⟨m,n,hm,hn⟩ := (h4_pole_grid b d (z+t)).1 (h z hz)
  rw [Complex.add_re,hr] at hm
  rw [Complex.add_im,hi] at hn
  exact ⟨m,n,by linarith,by linarith⟩


/-- The diagonal shift denominator factors into the reciprocal chart denominator. -/
theorem h7_diagonal_denominator (C lam M N p q : ℝ) :
    C*(lam*(N+p^2))*(lam*(M+q^2))-C*lam^2*(M-p^2)*(N-q^2) =
      C*lam^2*(M+N)*(p^2+q^2) := by ring

/-- Gaussian scaling takes the square-lattice cubic to the rotated cubic. -/
theorem h7_gaussian_cubic (g x y : ℂ) (h : y^2=4*x^3-g*x) :
    ((1-Complex.I)^3*y)^2 = 4*((1-Complex.I)^2*x)^3-(-4*g)*((1-Complex.I)^2*x) := by
  have hI : (Complex.I:ℂ)^2 = -1 := Complex.I_sq
  calc
    _ = (1-Complex.I)^6*y^2 := by ring
    _ = (1-Complex.I)^6*(4*x^3-g*x) := by rw [h]
    _ = _ := by
      have h4 : (1-Complex.I:ℂ)^4 = -4 := by
        calc (1-Complex.I:ℂ)^4 = ((1-Complex.I)^2)^2 := by ring
             _ = (-2*Complex.I)^2 := by rw [show (1-Complex.I:ℂ)^2 = -2*Complex.I by linear_combination hI]
             _ = -4 := by linear_combination 4*hI
      calc
        _ = 4*((1-Complex.I)^2*x)^3 - (1-Complex.I)^2*((1-Complex.I)^4)*g*x := by ring
        _ = _ := by rw [h4]; ring

end LemScalar

#print axioms LemScalar.h7_R_derivative
#print axioms LemScalar.h7_pole_simple
#print axioms LemScalar.h7_pole_factor
#print axioms LemScalar.h7_square_lattice_period
#print axioms LemScalar.h7_pole_preserving_period
#print axioms LemScalar.h7_diagonal_denominator
#print axioms LemScalar.h7_gaussian_cubic

namespace LemScalar
open Complex Filter Topology

/-- A pole is not a point of continuity of the totalized squared function. -/
theorem h10_square_discontinuous_at_pole {C K lam : ℝ}
    (b : RadiationCycle C K lam) (d : RadiationCycle C (-K) lam) (z : ℂ)
    (hd : h4D b d z = 0) : ¬ ContinuousAt (fun w => (h4A b d w)^2) z := by
  intro hc
  obtain ⟨B,hB,hB0,hfac⟩ := h7_pole_factor b d z hd
  have htrans : ContinuousAt (fun w : ℂ => w+z) 0 := by fun_prop
  have hA : ContinuousAt (fun w => (h4A b d (w+z))^2) 0 := by
    have hc' : ContinuousAt (fun w => (h4A b d w)^2) ((fun w : ℂ => w+z) 0) := by simpa using hc
    exact hc'.tendsto.comp htrans.tendsto
  let f : ℂ → ℂ := fun w => (w*B w)^2*(h4A b d (w+z))^2
  have hf : ContinuousAt f 0 := ((continuousAt_id.mul hB.continuousAt).pow 2).mul hA
  have hf0 : f 0=0 := by simp [f]
  have he : f =ᶠ[𝓝[≠] (0:ℂ)] (fun _ => (1:ℂ)) := by
    filter_upwards [(hB.continuousAt.eventually_ne hB0).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with w hw hn
    have hw0 : w ≠ 0 := by simpa using hn
    have hh : w*B w ≠ 0 := mul_ne_zero hw0 hw
    dsimp [f]
    rw [hfac w, ← mul_pow, mul_inv_cancel₀ hh, one_pow]
  have ht : Tendsto f (𝓝[≠] (0:ℂ)) (𝓝 (f 0)) := hf.mono_left nhdsWithin_le_nhds
  have ht1 : Tendsto (fun _ : ℂ => (1:ℂ)) (𝓝[≠] (0:ℂ)) (𝓝 1) := tendsto_const_nhds
  have h := tendsto_nhds_unique ht (ht1.congr' he.symm)
  rw [hf0] at h
  exact zero_ne_one h

/-- Characterization of poles by continuity, including totalized values. -/
theorem h10_square_continuous_iff {C K lam : ℝ}
    (b : RadiationCycle C K lam) (d : RadiationCycle C (-K) lam) (z : ℂ) :
    ContinuousAt (fun w => (h4A b d w)^2) z ↔ h4D b d z ≠ 0 := by
  constructor
  · intro hc hd
    exact h10_square_discontinuous_at_pole b d z hd hc
  · intro hd
    exact (h4_A_analytic b d z hd).continuousAt.pow 2

/-- All periods of the squared background, not merely sufficient periods. -/
theorem h10_fundamental_period_lattice {C K lam : ℝ}
    (b : RadiationCycle C K lam) (d : RadiationCycle C (-K) lam) (t : ℂ) :
    Function.Periodic (fun z => (h4A b d z)^2) t ↔
      ∃ m n : ℤ, t.re=(m:ℝ)*b.L ∧ t.im=(n:ℝ)*d.L := by
  constructor
  · intro hp
    apply h7_pole_preserving_period b d t
    intro z hz
    by_contra hne
    have hc := (h10_square_continuous_iff b d (z+t)).2 hne
    have hg : ContinuousAt (fun w : ℂ => w+t) z := by fun_prop
    have hh : ContinuousAt (fun w => (h4A b d (w+t))^2) z := hc.tendsto.comp hg.tendsto
    have he : (fun w => (h4A b d (w+t))^2) = (fun w => (h4A b d w)^2) := funext hp
    rw [he] at hh
    exact h10_square_discontinuous_at_pole b d z hz hh
  · rintro ⟨m,n,hm,hn⟩
    have he : t=(m:ℂ)*(b.L:ℂ)+(n:ℂ)*(I*(d.L:ℂ)) := by
      apply Complex.ext
      · simpa [Complex.add_re,Complex.mul_re,Complex.mul_im] using hm
      · simpa [Complex.add_im,Complex.mul_re,Complex.mul_im] using hn
    rw [he]
    exact h7_square_lattice_period b d m n

/-- For zero curvature the two complementary real trajectories coincide. -/
theorem h10_flat_cycles {C lam : ℝ} (b d : RadiationCycle C 0 lam) :
    (∀ t, b.a t=d.a t ∧ b.v t=d.v t) ∧ b.L=d.L := by
  have he := h4_background_unique 0 lam b.a b.v d.a d.v 0 b.da b.dv d.da d.dv
    (b.a_zero.trans d.a_zero.symm) (b.v_zero.trans d.v_zero.symm)
  have hb : b.a b.L=0 := by simpa [b.a_zero] using b.anti 0
  have hd : d.a d.L=0 := by simpa [d.a_zero] using d.anti 0
  refine ⟨he,?_⟩
  apply le_antisymm
  · by_contra! h
    have hp := b.positive d.L ⟨d.L_pos,h⟩
    rw [(he d.L).1,hd] at hp
    exact (lt_irrefl 0) hp
  · by_contra! h
    have hp := d.positive b.L ⟨b.L_pos,h⟩
    rw [← (he b.L).1,hb] at hp
    exact (lt_irrefl 0) hp

/-- The normalized candidate has the required leading Laurent coefficient. -/
theorem h10_origin_derivative {C K lam : ℝ}
    (b : RadiationCycle C K lam) (d : RadiationCycle C (-K) lam) :
    HasDerivAt (h4A b d) (Real.sqrt C : ℂ) 0 := by
  have hd : h4D b d 0 ≠ 0 := by simpa [h4D,b.a_zero,d.a_zero] using ne_of_gt b.C_pos
  have h := h4_A_deriv b d 0 hd
  dsimp only at h
  simp [b.a_zero,d.a_zero,b.v_zero,d.v_zero] at h
  have hc := Real.sq_sqrt b.C_pos.le
  apply h.congr_deriv
  simp [h4D,b.a_zero,d.a_zero]
  norm_cast
  field_simp [ne_of_gt b.C_pos]
  nlinarith only [congrArg (fun x : ℝ => Real.sqrt C * x) hc]

end LemScalar

#print axioms LemScalar.h10_square_discontinuous_at_pole
#print axioms LemScalar.h10_square_continuous_iff
#print axioms LemScalar.h10_fundamental_period_lattice
#print axioms LemScalar.h10_flat_cycles
#print axioms LemScalar.h10_origin_derivative

namespace LemScalar
open Complex Filter Topology

noncomputable def h10W {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) (z : ℂ) : ℂ :=
  (C:ℂ)/(h4A b d z)^2-(K:ℂ)/3

/-- Leading Laurent coefficient of the normalized candidate at the origin. -/
theorem h10_normalized_principal_part {C K lam : ℝ}
    (b : RadiationCycle C K lam) (d : RadiationCycle C (-K) lam) :
    Tendsto (fun z => z^2*h10W b d z) (𝓝[≠] (0:ℂ)) (𝓝 1) := by
  have h0 : h4A b d 0=0 := by simp [h4A,h4ARe,h4AIm,b.a_zero,d.a_zero]
  have hs : Tendsto (fun z => h4A b d z/z) (𝓝[≠] (0:ℂ)) (𝓝 (Real.sqrt C:ℂ)) := by
    simpa only [slope_fun_def_field,h0,sub_zero] using (h10_origin_derivative b d).tendsto_slope
  have hc : (Real.sqrt C:ℂ)^2=(C:ℂ) := by exact_mod_cast Real.sq_sqrt b.C_pos.le
  have hCn : (C:ℂ)≠0 := by exact_mod_cast ne_of_gt b.C_pos
  have hn : (Real.sqrt C:ℂ)^2≠0 := by rwa [hc]
  have hmain : Tendsto (fun z => (C:ℂ)/(h4A b d z/z)^2) (𝓝[≠] (0:ℂ)) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (C:ℂ))).div (hs.pow 2) hn
    have he : ((fun _ : ℂ => (C:ℂ)) / (fun z : ℂ => (h4A b d z/z)^2)) = (fun z : ℂ => (C:ℂ)/(h4A b d z/z)^2) := by rfl
    rw [he] at h
    simpa [hc,hCn] using h
  have hz : Tendsto (fun z : ℂ => z^2*((K:ℂ)/3)) (𝓝[≠] (0:ℂ)) (𝓝 0) := by
    have ht : Tendsto (fun z : ℂ => z) (𝓝[≠] (0:ℂ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (ht.pow 2).mul (tendsto_const_nhds (x := (K:ℂ)/3))
  have ht := hmain.sub hz
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards with z
  unfold h10W
  rw [div_pow, div_div_eq_mul_div, mul_sub]
  ring

/-- Gaussian rotation on the real axis, using the actual complex chart. -/
theorem h10_gaussian_real_axis {C lam : ℝ} (b : RadiationCycle C 0 lam)
    (d : RadiationCycle C (- (0:ℝ)) lam) (t : ℝ) (ha : b.a t≠0) (hv : b.v t≠0) :
    (-2*I)*h10W b d ((1-I)*(t:ℂ)) = (C:ℂ)/(b.a t:ℂ)^2-(lam:ℂ)*(b.a t:ℂ)^2 := by
  have he := h4_background_unique 0 lam b.a b.v d.a d.v 0 b.da b.dv d.da
    (by simpa using d.dv) (b.a_zero.trans d.a_zero.symm) (b.v_zero.trans d.v_zero.symm)
  have hp := h4_background_parity d t
  let z : ℂ := (1-I)*(t:ℂ)
  have hr : z.re=t := by simp [z,Complex.mul_re,Complex.sub_re,Complex.sub_im]
  have hi : z.im= -t := by simp [z,Complex.mul_im,Complex.sub_re,Complex.sub_im]
  have hq : d.a z.im= -b.a t := by rw [hi,hp.1,← (he t).1]
  have hw : d.v z.im=b.v t := by rw [hi,hp.2,← (he t).2]
  have hF : (b.v t)^2=C-lam*(b.a t)^4 := by simpa using b.friedmann t
  have hD : h4D b d z=(b.v t)^2 := by
    unfold h4D
    rw [hr,hq,hF]
    ring
  have hA : h4A b d z=(1-I)*(Real.sqrt C:ℂ)*(b.a t:ℂ)/(b.v t:ℂ) := by
    unfold h4A h4ARe h4AIm
    rw [hr,hq,hw,hD]
    push_cast
    have hv' : (b.v t:ℂ)≠0 := by exact_mod_cast hv
    field_simp [hv']
    ring
  change (-2*I)*h10W b d z = _
  unfold h10W
  rw [hA]
  have hc : (Real.sqrt C:ℂ)^2=(C:ℂ) := by exact_mod_cast Real.sq_sqrt b.C_pos.le
  have ha' : (b.a t:ℂ)≠0 := by exact_mod_cast ha
  have hv' : (b.v t:ℂ)≠0 := by exact_mod_cast hv
  have hI : (1-I:ℂ)^2= -2*I := by linear_combination Complex.I_sq
  have hF' : (b.v t:ℂ)^2=(C:ℂ)-(lam:ℂ)*(b.a t:ℂ)^4 := by exact_mod_cast hF
  have hC' : (C:ℂ)≠0 := by exact_mod_cast ne_of_gt b.C_pos
  simp only [Complex.ofReal_zero,zero_div,sub_zero]
  rw [div_pow,mul_pow,mul_pow,hI,hc]
  calc
    _ = (b.v t:ℂ)^2/(b.a t:ℂ)^2 := by
      field_simp [ha',hv',hC',Complex.I_ne_zero]
    _ = _ := by
      rw [hF']
      field_simp [ha']

end LemScalar

#print axioms LemScalar.h10_normalized_principal_part
#print axioms LemScalar.h10_gaussian_real_axis

namespace LemScalar
open Complex Filter Topology

/-- The normalized candidate is globally meromorphic. -/
theorem h13_W_meromorphic {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) (z : ℂ) : MeromorphicAt (h10W b d) z := by
  have hA := h4_global_meromorphic b d z
  have hc : AnalyticAt ℂ (fun _ : ℂ => (C:ℂ)) z := analyticAt_const
  have hk : AnalyticAt ℂ (fun _ : ℂ => (K:ℂ)/3) z := analyticAt_const
  have he : h10W b d = ((fun _ : ℂ => (C:ℂ)) / (h4A b d * h4A b d) - fun _ : ℂ => (K:ℂ)/3) := by
    funext w
    change (C:ℂ)/(h4A b d w)^2-(K:ℂ)/3 = (C:ℂ)/(h4A b d w*h4A b d w)-(K:ℂ)/3
    rw [pow_two]
  rw [he]
  exact (hc.meromorphicAt.div (hA.mul hA)).sub hk.meromorphicAt

/-- The actual normalized candidate has every lattice period. -/
theorem h13_W_lattice_period {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) (m n : ℤ) :
    Function.Periodic (h10W b d) ((m:ℂ)*(b.L:ℂ)+(n:ℂ)*(I*(d.L:ℂ))) := by
  intro z
  unfold h10W
  have h := h7_square_lattice_period b d m n z
  change h4A b d (z+((m:ℂ)*(b.L:ℂ)+(n:ℂ)*(I*(d.L:ℂ))))^2 = h4A b d z^2 at h
  rw [h]

/-- All periods of W are precisely the periods of A squared, including
    the totalized representatives used by Lean. -/
theorem h13_W_exact_periods {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) (t : ℂ) :
    Function.Periodic (h10W b d) t ↔
      ∃ m n : ℤ, t.re=(m:ℝ)*b.L ∧ t.im=(n:ℝ)*d.L := by
  rw [← h10_fundamental_period_lattice b d t]
  constructor
  · intro h z
    have hz := h z
    change (C:ℂ)/h4A b d (z+t)^2-(K:ℂ)/3 = (C:ℂ)/h4A b d z^2-(K:ℂ)/3 at hz
    have hc : (C:ℂ) ≠ 0 := by exact_mod_cast ne_of_gt b.C_pos
    have he : (C:ℂ)*(h4A b d (z+t)^2)⁻¹ = (C:ℂ)*(h4A b d z^2)⁻¹ := by
      have hdiv : (C:ℂ)/h4A b d (z+t)^2 = (C:ℂ)/h4A b d z^2 := by
        linear_combination hz
      simpa only [div_eq_mul_inv] using hdiv
    exact inv_injective (mul_left_cancel₀ hc he)
  · intro h z
    unfold h10W
    rw [show h4A b d (z+t)^2 = h4A b d z^2 from h z]

/-- The candidate extends holomorphically across the poles of the background,
    by the reciprocal chart, rather than by assigning arbitrary limits. -/
theorem h13_W_analytic_at_background_pole {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) (z : ℂ) (hd : h4D b d z=0) :
    AnalyticAt ℂ (h10W b d) z := by
  have hs : h4S b d z ≠ 0 := by
    rcases h4_rectangle_cover b d z with h | h
    · exact (h hd).elim
    · exact h
  have he : h10W b d = fun w => (C:ℂ)*(h4R b d w)^2-(K:ℂ)/3 := by
    funext w
    unfold h10W
    rw [h4_chart_reciprocal b d w, inv_pow, div_inv_eq_mul]
  rw [he]
  exact (analyticAt_const.mul ((h4_R_analytic b d z hs).pow 2)).sub analyticAt_const

end LemScalar

#print axioms LemScalar.h13_W_meromorphic
#print axioms LemScalar.h13_W_lattice_period
#print axioms LemScalar.h13_W_exact_periods
#print axioms LemScalar.h13_W_analytic_at_background_pole

namespace LemScalar
open Complex Filter Topology

/-- Global meromorphy survives analytic changes of coordinate.  This proof
uses the two actual charts, not an assumed continuation of the candidate. -/
theorem h14_A_comp_meromorphic {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) (g : ℂ → ℂ) (z : ℂ)
    (hg : AnalyticAt ℂ g z) : MeromorphicAt (fun w => h4A b d (g w)) z := by
  rcases h4_rectangle_cover b d (g z) with hd | hs
  · exact ((h4_A_analytic b d (g z) hd).comp hg).meromorphicAt
  · have he : (fun w => h4A b d (g w)) = fun w => (h4R b d (g w))⁻¹ :=
      funext (fun w => h4_chart_reciprocal b d (g w))
    rw [he]
    exact ((h4_R_analytic b d (g z) hs).comp hg).meromorphicAt.inv

/-- The same result for the normalized elliptic candidate. -/
theorem h14_W_comp_meromorphic {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) (g : ℂ → ℂ) (z : ℂ)
    (hg : AnalyticAt ℂ g z) : MeromorphicAt (fun w => h10W b d (g w)) z := by
  have hA := h14_A_comp_meromorphic b d g z hg
  have hc : AnalyticAt ℂ (fun _ : ℂ => (C:ℂ)) z := analyticAt_const
  have hk : AnalyticAt ℂ (fun _ : ℂ => (K:ℂ)/3) z := analyticAt_const
  have he : (fun w => h10W b d (g w)) = ((fun _ : ℂ => (C:ℂ)) / ((fun w => h4A b d (g w)) * (fun w => h4A b d (g w))) - fun _ : ℂ => (K:ℂ)/3) := by
    funext w
    change (C:ℂ)/(h4A b d (g w))^2-(K:ℂ)/3 = (C:ℂ)/(h4A b d (g w)*h4A b d (g w))-(K:ℂ)/3
    rw [pow_two]
  rw [he]
  exact (hc.meromorphicAt.div (hA.mul hA)).sub hk.meromorphicAt

/-- Identity theorem in the appropriate sense for meromorphic functions:
all punctured germs agree. No values at poles are inferred. -/
theorem h14_meromorphic_identity (f g : ℂ → ℂ)
    (hf : ∀ z, MeromorphicAt f z) (hg : ∀ z, MeromorphicAt g z)
    (e : ℝ) (he : 0 < e) (hr : ∀ t ∈ Set.Ioo 0 e, f (t:ℂ)=g (t:ℂ)) :
    ∀ z : ℂ, f =ᶠ[𝓝[≠] z] g := by
  let F : ℂ → ℂ := fun w => f w-g w
  have hF : MeromorphicOn F Set.univ := fun z _ => (hf z).sub (hg z)
  have hzero : meromorphicOrderAt F 0 = ⊤ := by
    by_contra hn
    have hm : MeromorphicAt F 0 := (hf 0).sub (hg 0)
    have hne : ∀ᶠ w in 𝓝[≠] (0:ℂ), F w ≠ 0 := by
      exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hm).1 hn
    have hmem : ∀ᶠ z : ℂ in 𝓝 0, z ∈ ({0}:Set ℂ)ᶜ → F z ≠ 0 :=
      eventually_nhdsWithin_iff.1 hne
    obtain ⟨r,hrp,hball⟩ := Metric.mem_nhds_iff.1 hmem
    let t := min (r/2) (e/2)
    have ht0 : 0<t := lt_min (by linarith) (by linarith)
    have htr : t<r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hte : t<e := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have htball : (t:ℂ) ∈ Metric.ball (0:ℂ) r := by
      simpa [Metric.mem_ball,dist_eq_norm,abs_of_pos ht0] using htr
    have htn : (t:ℂ) ∈ ({0}:Set ℂ)ᶜ := by
      have htn' : (t:ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ht0
      simpa using htn'
    have hh := hball htball htn
    exact hh (sub_eq_zero.mpr (hr t ⟨ht0,hte⟩))
  intro z
  have hz : meromorphicOrderAt F z = ⊤ := by
    by_contra hn
    exact (MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected hF
      isPreconnected_univ (Set.mem_univ z) (Set.mem_univ (0:ℂ)) hn) hzero
  filter_upwards [meromorphicOrderAt_eq_top_iff.1 hz] with w hw
  exact sub_eq_zero.mp hw

/-- Global rotation for the actual complex scalar potential, in meromorphic
 germs.  The real-axis identity is continued, rather than postulated. -/
theorem h14_gaussian_global {C lam : ℝ} (b : RadiationCycle C 0 lam)
    (d : RadiationCycle C (-(0:ℝ)) lam) :
    ∀ z : ℂ,
      (fun w => (-2*I)*h10W b d ((1-I)*w)) =ᶠ[𝓝[≠] z]
      (fun w => (C:ℂ)/(h4A b d w)^2-(lam:ℂ)*(h4A b d w)^2) := by
  have hv0 : b.v 0 ≠ 0 := by rw [b.v_zero]; exact ne_of_gt (Real.sqrt_pos.2 b.C_pos)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.1 ((b.dv 0).continuousAt.eventually_ne hv0)
  refine h14_meromorphic_identity _ _ ?_ ?_ (min r b.L) (lt_min hr b.L_pos) ?_
  · intro z
    have hg : AnalyticAt ℂ (fun w : ℂ => (1-I)*w) z := by fun_prop
    have hc : AnalyticAt ℂ (fun _ : ℂ => (-2*I:ℂ)) z := analyticAt_const
    exact hc.meromorphicAt.mul (h14_W_comp_meromorphic b d _ z hg)
  · intro z
    have ha := h4_global_meromorphic b d z
    have hc : AnalyticAt ℂ (fun _ : ℂ => (C:ℂ)) z := analyticAt_const
    have hl : AnalyticAt ℂ (fun _ : ℂ => (lam:ℂ)) z := analyticAt_const
    have he : (fun w => (C:ℂ)/(h4A b d w)^2-(lam:ℂ)*(h4A b d w)^2) = ((fun _ : ℂ => (C:ℂ)) / (h4A b d * h4A b d) - (fun _ : ℂ => (lam:ℂ)) * (h4A b d * h4A b d)) := by
      funext w
      change (C:ℂ)/(h4A b d w)^2-(lam:ℂ)*(h4A b d w)^2 = (C:ℂ)/(h4A b d w*h4A b d w)-(lam:ℂ)*(h4A b d w*h4A b d w)
      rw [pow_two]
    rw [he]
    exact (hc.meromorphicAt.div (ha.mul ha)).sub (hl.meromorphicAt.mul (ha.mul ha))
  · intro t ht
    have htr := lt_of_lt_of_le ht.2 (min_le_left r b.L)
    have htL := lt_of_lt_of_le ht.2 (min_le_right r b.L)
    have hv : b.v t ≠ 0 := hball (by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos ht.1] using htr)
    have ha : b.a t ≠ 0 := ne_of_gt (b.positive t ⟨ht.1,htL⟩)
    simpa only [h4_real_restriction b d t] using h10_gaussian_real_axis b d t ha hv

end LemScalar

#print axioms LemScalar.h14_A_comp_meromorphic
#print axioms LemScalar.h14_W_comp_meromorphic
#print axioms LemScalar.h14_meromorphic_identity
#print axioms LemScalar.h14_gaussian_global

namespace LemScalar
open Complex Filter Topology

/-- Half-period shift joining the two complementary turning points. -/
noncomputable def h14Delta {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) : ℂ := (b.L:ℂ)/2+I*(d.L:ℂ)/2

/-- The actual reciprocal chart on the translated real axis.  This gives
 the elliptic trace identity without relying on a named special function. -/
theorem h14_half_shift_real {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) (t : ℝ) :
    h10W b d ((t:ℂ)+h14Delta b d) = -(lam:ℂ)*(b.a t:ℂ)^2-(K:ℂ)/3 := by
  let z : ℂ := (t:ℂ)+h14Delta b d
  let B := Real.sqrt (K+lam*b.M)
  let D := K+lam*(b.M+(b.a t)^2)
  have hKN := (h4_complementary_amplitudes b d).1
  have hKN' : K+lam*b.M=lam*d.M := by linarith
  have hBp : 0<K+lam*b.M := by rw [hKN']; exact mul_pos b.lam_pos d.M_pos
  have hB : B^2=lam*d.M := (Real.sq_sqrt hBp.le).trans hKN'
  have hDp : 0<D := by dsimp [D]; nlinarith [mul_nonneg b.lam_pos.le (sq_nonneg (b.a t))]
  have hDn : D≠0 := ne_of_gt hDp
  have hJp : 0<K+2*lam*b.M := by nlinarith [mul_pos b.lam_pos b.M_pos]
  have hJ : K+2*lam*b.M≠0 := ne_of_gt hJp
  have hr : z.re=t+b.L/2 := by simp [z,h14Delta,Complex.add_re,Complex.mul_re]
  have hi : z.im=d.L/2 := by simp [z,h14Delta,Complex.add_im,Complex.mul_im]
  have hp : b.a z.re=B*b.v t/D := by rw [hr,((h4_cycle_quarter_shift b).1 t).1]; rfl
  have hv : b.v z.re= -B*(K+2*lam*b.M)*b.a t/D := by rw [hr,((h4_cycle_quarter_shift b).1 t).2]; rfl
  have hq : d.a z.im=Real.sqrt d.M := by rw [hi]; exact (h4_cycle_quarter_shift d).2.2
  have hw : d.v z.im=0 := by rw [hi]; exact (h4_cycle_quarter_shift d).2.1
  have hF : (b.v t)^2=(b.M-(b.a t)^2)*D := (h4_turning_condition b t).1
  have hq2 : (Real.sqrt d.M)^2=d.M := Real.sq_sqrt d.M_pos.le
  have hp2 : (b.a z.re)^2*D=B^2*(b.M-(b.a t)^2) := by
    rw [hp]
    field_simp [hDn]
    linear_combination B^2*hF
  have hS : h4S b d z*D=d.M*(K+2*lam*b.M) := by
    unfold h4S
    rw [hq,hq2,add_mul,hp2,hB]
    dsimp [D]
    ring
  have hSp : 0<h4S b d z := by unfold h4S; rw [hq,hq2]; nlinarith [sq_nonneg (b.a z.re),d.M_pos]
  have hc : (Real.sqrt C)^2=C := Real.sq_sqrt b.C_pos.le
  have hcp : 0<Real.sqrt C := Real.sqrt_pos.2 b.C_pos
  have hcn : Real.sqrt C≠0 := ne_of_gt hcp
  have hNn : d.M≠0 := ne_of_gt d.M_pos
  have hSn : h4S b d z≠0 := ne_of_gt hSp
  have him : h4RIm b d z=Real.sqrt d.M*B*b.a t/(Real.sqrt C*d.M) := by
    unfold h4RIm
    rw [hq,hv]
    calc
      _ = (Real.sqrt d.M*B*b.a t*(K+2*lam*b.M))/(Real.sqrt C*(h4S b d z*D)) := by
        field_simp [hDn,hcn,hSn]
      _ = _ := by
        rw [hS]
        field_simp [hcn,hNn,hJ]
  have hreal : C*(h4RIm b d z)^2=lam*(b.a t)^2 := by
    rw [him,div_pow,mul_pow,mul_pow,mul_pow,hq2,hB,hc]
    field_simp [ne_of_gt b.C_pos,hNn]
  have hR : h4R b d z=I*(h4RIm b d z:ℂ) := by simp [h4R,h4RRe,hw]
  have hreal' : (C:ℂ)*(h4RIm b d z:ℂ)^2=(lam:ℂ)*(b.a t:ℂ)^2 := by exact_mod_cast hreal
  change h10W b d z = _
  unfold h10W
  rw [h4_chart_reciprocal b d z,inv_pow,div_inv_eq_mul,hR,mul_pow,Complex.I_sq]
  linear_combination -hreal'

/-- General-curvature analytic two-isogeny trace, globally as an identity
 of meromorphic germs. -/
theorem h14_half_shift_global {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) : ∀ z : ℂ,
    (fun w => h10W b d (w+h14Delta b d)) =ᶠ[𝓝[≠] z]
    (fun w => -(lam:ℂ)*(h4A b d w)^2-(K:ℂ)/3) := by
  refine h14_meromorphic_identity _ _ ?_ ?_ 1 (by norm_num) ?_
  · intro z
    apply h14_W_comp_meromorphic
    fun_prop
  · intro z
    have ha := h4_global_meromorphic b d z
    have hl : AnalyticAt ℂ (fun _ : ℂ => -(lam:ℂ)) z := analyticAt_const
    have hk : AnalyticAt ℂ (fun _ : ℂ => (K:ℂ)/3) z := analyticAt_const
    have he : (fun w => -(lam:ℂ)*(h4A b d w)^2-(K:ℂ)/3) = ((fun _ : ℂ => -(lam:ℂ)) * (h4A b d * h4A b d) - fun _ : ℂ => (K:ℂ)/3) := by
      funext w
      change -(lam:ℂ)*(h4A b d w)^2-(K:ℂ)/3 = -(lam:ℂ)*(h4A b d w*h4A b d w)-(K:ℂ)/3
      rw [pow_two]
    rw [he]
    exact (hl.meromorphicAt.mul (ha.mul ha)).sub hk.meromorphicAt
  · intro t _
    simpa only [h4_real_restriction b d t] using h14_half_shift_real b d t

/-- Gaussian isogeny identity for the independently constructed normalized
 candidate, globally as meromorphic germs (not an equality of junk pole values). -/
theorem h14_gaussian_trace {C lam : ℝ} (b : RadiationCycle C 0 lam)
    (d : RadiationCycle C (-(0:ℝ)) lam) : ∀ z : ℂ,
    (fun w => h10W b d w+h10W b d (w+h14Delta b d)) =ᶠ[𝓝[≠] z]
    (fun w => (-2*I)*h10W b d ((1-I)*w)) := by
  intro z
  filter_upwards [h14_half_shift_global b d z,h14_gaussian_global b d z] with w hs hg
  rw [hs,hg]
  simp [h10W]; ring

end LemScalar

#print axioms LemScalar.h14_half_shift_real
#print axioms LemScalar.h14_half_shift_global
#print axioms LemScalar.h14_gaussian_trace

namespace LemScalar
open Complex Filter Topology

/-- The actual rectangular period pair, with independence proved from positivity. -/
noncomputable def h24Periods {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) : PeriodPair where
  ω₁ := (b.L : ℂ)
  ω₂ := I*(d.L : ℂ)
  indep := by
    apply LinearIndependent.pair_iff.mpr
    intro s t h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    have hr' : s*b.L=0 := by simpa [Complex.add_re,Complex.smul_re,Complex.mul_re,smul_eq_mul] using hr
    have hi' : t*d.L=0 := by simpa [Complex.add_im,Complex.smul_im,Complex.mul_im,smul_eq_mul] using hi
    exact ⟨(mul_eq_zero.mp hr').resolve_right (ne_of_gt b.L_pos),
      (mul_eq_zero.mp hi').resolve_right (ne_of_gt d.L_pos)⟩

theorem h24_lattice {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) (z : ℂ) :
    z ∈ (h24Periods b d).lattice ↔
      ∃ m n : ℤ, z.re=(m:ℝ)*b.L ∧ z.im=(n:ℝ)*d.L := by
  rw [PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m,n,h⟩
    refine ⟨m,n,?_,?_⟩
    · simpa [h24Periods,Complex.add_re,Complex.mul_re,Complex.mul_im] using (congrArg Complex.re h).symm
    · simpa [h24Periods,Complex.add_im,Complex.mul_re,Complex.mul_im] using (congrArg Complex.im h).symm
  · rintro ⟨m,n,hr,hi⟩
    refine ⟨m,n,?_⟩
    apply Complex.ext
    · simpa [h24Periods,Complex.add_re,Complex.mul_re,Complex.mul_im] using hr.symm
    · simpa [h24Periods,Complex.add_im,Complex.mul_re,Complex.mul_im] using hi.symm

theorem h24_W_analytic_off_lattice {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) (z : ℂ) (hz : z ∉ (h24Periods b d).lattice) :
    AnalyticAt ℂ (h10W b d) z := by
  by_cases hd : h4D b d z=0
  · exact h13_W_analytic_at_background_pole b d z hd
  · have ha : h4A b d z ≠ 0 := fun h => hz ((h24_lattice b d z).2 ((h4_zero_grid b d z hd).1 h))
    unfold h10W
    exact (analyticAt_const.div ((h4_A_analytic b d z hd).pow 2) (pow_ne_zero 2 ha)).sub analyticAt_const

/-- Complex differentiation on the real axis agrees with the actual real jet. -/
theorem h24_real_complex_deriv (F : ℂ → ℂ) (f : ℝ → ℝ) (t u : ℝ)
    (hF : DifferentiableAt ℂ F (t:ℂ)) (hf : HasDerivAt f u t)
    (h : ∀ x : ℝ, F (x:ℂ)=(f x:ℂ)) : deriv F (t:ℂ)=(u:ℂ) := by
  have he : (fun x : ℝ => F (x:ℂ)) = fun x : ℝ => (f x:ℂ) := funext h
  have hd := hF.hasDerivAt.comp_ofReal
  change HasDerivAt (fun x : ℝ => F (x:ℂ)) (deriv F (t:ℂ)) t at hd
  rw [he] at hd
  exact hd.unique hf.ofReal_comp

theorem h24_A_analytic_real {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) (t : ℝ) : AnalyticAt ℂ (h4A b d) (t:ℂ) := by
  apply h4_A_analytic
  simpa [h4D,d.a_zero] using ne_of_gt b.C_pos

theorem h24_A_real_jets {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) (t : ℝ) :
    deriv (h4A b d) (t:ℂ)=(b.v t:ℂ) ∧
    deriv (deriv (h4A b d)) (t:ℂ)=((-K*b.a t-2*lam*(b.a t)^3:ℝ):ℂ) := by
  have h1 (x : ℝ) : deriv (h4A b d) (x:ℂ)=(b.v x:ℂ) :=
    h24_real_complex_deriv _ _ x _ (h24_A_analytic_real b d x).differentiableAt (b.da x) (h4_real_restriction b d)
  exact ⟨h1 t,h24_real_complex_deriv _ _ t _ (h24_A_analytic_real b d t).deriv.differentiableAt (b.dv t) h1⟩

theorem h24_A_origin_jets {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) :
    deriv (deriv (h4A b d)) 0=0 ∧
    deriv (deriv (deriv (h4A b d))) 0= -(K:ℂ)*(Real.sqrt C:ℂ) := by
  have h1 : deriv (deriv (h4A b d)) 0=0 := by
    simpa [b.a_zero] using (h24_A_real_jets b d 0).2
  have h2 : HasDerivAt (fun t : ℝ => -K*b.a t-2*lam*(b.a t)^3) (-K*Real.sqrt C) 0 := by
    have h := ((b.da 0).const_mul (-K)).sub (((b.da 0).pow 3).const_mul (2*lam))
    change HasDerivAt (fun t : ℝ => -K*b.a t-2*lam*(b.a t)^3) _ 0 at h
    simpa [b.a_zero,b.v_zero] using h
  have h := h24_real_complex_deriv (deriv (deriv (h4A b d))) _ 0 _
    (h24_A_analytic_real b d 0).deriv.deriv.differentiableAt h2 (fun t => (h24_A_real_jets b d t).2)
  exact ⟨h1,by simpa using h⟩

/-- Exact relation between the second derivative of z B and the first of B. -/
theorem h24_factor_second (F B : ℂ → ℂ) (hB : AnalyticAt ℂ B 0)
    (hFB : ∀ z, F z=z*B z) : deriv (deriv F) 0=2*deriv B 0 := by
  have he : deriv F =ᶠ[𝓝 (0:ℂ)] (fun z => B z+z*deriv B z) := by
    filter_upwards [(Complex.analyticAt_iff_eventually_differentiableAt).1 hB] with z hz
    have h := (hasDerivAt_id z).mul hz.hasDerivAt
    have hfun : (fun w : ℂ => w*B w)=F := (funext hFB).symm
    change HasDerivAt (fun w : ℂ => w*B w) _ z at h
    rw [hfun] at h
    simpa using h.deriv
  have hd := hB.differentiableAt.hasDerivAt.add ((hasDerivAt_id (0:ℂ)).mul hB.deriv.differentiableAt.hasDerivAt)
  have hh := hd.congr_of_eventuallyEq he
  simpa [two_mul] using hh.deriv

/-- The actual complex background has its normalized cubic Taylor jet. -/
theorem h24_A_cubic_factor {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ G 0= -(K:ℂ)*(Real.sqrt C:ℂ)/6 ∧
      ∀ z, h4A b d z=(Real.sqrt C:ℂ)*z+z^3*G z := by
  let A := h4A b d
  let c : ℂ := Real.sqrt C
  let F := fun z : ℂ => deriv A z-c
  have hA : AnalyticAt ℂ A 0 := by simpa using h24_A_analytic_real b d 0
  have hA0 : A 0=0 := by simpa [A,b.a_zero] using h4_real_restriction b d 0
  have hA1 : deriv A 0=c := (h10_origin_derivative b d).deriv
  have hF : AnalyticAt ℂ F 0 := hA.deriv.sub analyticAt_const
  have hF0 : F 0=0 := by simp [F,hA1]
  have hFd : deriv F 0=0 := by
    have h := hA.deriv.differentiableAt.hasDerivAt.sub_const c
    change HasDerivAt F _ 0 at h
    exact h.deriv.trans (h24_A_origin_jets b d).1
  have hFd2 : deriv (deriv F) 0= -(K:ℂ)*c := by
    have he : deriv F =ᶠ[𝓝 (0:ℂ)] deriv (deriv A) := by
      filter_upwards [(Complex.analyticAt_iff_eventually_differentiableAt).1 hA.deriv] with z hz
      have h := hz.hasDerivAt.sub_const c
      change HasDerivAt F _ z at h
      exact h.deriv
    have hh := hA.deriv.deriv.differentiableAt.hasDerivAt.congr_of_eventuallyEq he
    exact hh.deriv.trans (h24_A_origin_jets b d).2
  obtain ⟨B,hB,hB0,hFB⟩ := h1_analytic_factor F hF hF0
  obtain ⟨g,hg,hg0,hBg⟩ := h1_analytic_factor B hB (hB0.trans hFd)
  have hgval : g 0= -(K:ℂ)*c/2 := by
    have h := h24_factor_second F B hB hFB
    rw [hFd2,← hg0] at h
    linear_combination -h/2
  let Q := fun z : ℂ => A z-c*z
  have hQ : AnalyticAt ℂ Q 0 := hA.sub (analyticAt_const.mul analyticAt_id)
  have hQ0 : Q 0=0 := by simp [Q,hA0]
  have hQd : ∀ᶠ z in 𝓝 (0:ℂ), HasDerivAt Q ((0:ℂ)*Q z+z^2*g z) z := by
    filter_upwards [(Complex.analyticAt_iff_eventually_differentiableAt).1 hA] with z hz
    have h := hz.hasDerivAt.sub ((hasDerivAt_id z).const_mul c)
    change HasDerivAt Q _ z at h
    apply h.congr_deriv
    have hfg : deriv A z-c = z^2*g z := by
      change F z = _
      rw [hFB z,hBg z]
      ring
    simpa only [zero_mul,zero_add,mul_one] using hfg
  obtain ⟨G,hG,hG0,hQG⟩ := h1_regular_cubic Q (fun _ => 0) g hQ analyticAt_const hg hQ0 hQd
  refine ⟨G,hG,?_,?_⟩
  · rw [hG0,hgval]; ring
  · intro z
    have h := hQG z
    change A z-c*z=z^3*G z at h
    linear_combination h

/-- Both the pole and the finite Laurent coefficient are normalized, not merely
    the leading coefficient. The remainder is an actual holomorphic germ. -/
theorem h24_W_regular_part {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R 0 ∧ R 0=0 ∧
      (fun z => h10W b d z-1/z^2) =ᶠ[𝓝[≠] (0:ℂ)] R := by
  obtain ⟨G,hG,hG0,hA⟩ := h24_A_cubic_factor b d
  let c : ℂ := Real.sqrt C
  let B := fun z : ℂ => c+z^2*G z
  let R := fun z : ℂ => -G z*(2*c+z^2*G z)/(B z)^2-(K:ℂ)/3
  have hc : c≠0 := by
    change (Real.sqrt C:ℂ) ≠ 0
    exact_mod_cast ne_of_gt (Real.sqrt_pos.2 b.C_pos)
  have hc2 : c^2=(C:ℂ) := by
    change (Real.sqrt C:ℂ)^2=(C:ℂ)
    exact_mod_cast Real.sq_sqrt b.C_pos.le
  have hB : AnalyticAt ℂ B 0 := analyticAt_const.add ((analyticAt_id.pow 2).mul hG)
  have hB0 : B 0=c := by simp [B]
  have hBn : B 0≠0 := hB0.trans_ne hc
  have hR : AnalyticAt ℂ R 0 := ((hG.neg.mul (analyticAt_const.add ((analyticAt_id.pow 2).mul hG))).div (hB.pow 2) (pow_ne_zero 2 hBn)).sub analyticAt_const
  refine ⟨R,hR,?_,?_⟩
  · change -G 0*(2*c+0^2*G 0)/(B 0)^2-(K:ℂ)/3=0
    rw [hB0,hG0]
    simp only [zero_pow (by decide : (2:ℕ)≠0),zero_mul,add_zero]
    field_simp [hc]
    ring
  · filter_upwards [self_mem_nhdsWithin, (hB.continuousAt.eventually_ne hBn).filter_mono nhdsWithin_le_nhds] with z hz hb
    have hn : z≠0 := by simpa using hz
    have he : h4A b d z=z*B z := by rw [hA z]; dsimp [B,c]; ring
    unfold h10W
    rw [he,mul_pow,← hc2]
    change c^2/(z^2*B z^2)-(K:ℂ)/3-1/z^2=R z
    dsimp [R]
    field_simp [hn,hb]
    dsimp [B]
    ring

/-- Independent Mathlib lattice sum has exactly the same regular normalization. -/
theorem h24_classical_regular_part (L : PeriodPair) :
    AnalyticAt ℂ (L.weierstrassPExcept 0) 0 ∧ L.weierstrassPExcept 0 0=0 ∧
    ∀ z, L.weierstrassP z-1/z^2=L.weierstrassPExcept 0 z := by
  refine ⟨L.analyticAt_weierstrassPExcept 0,L.weierstrassPExcept_zero 0,?_⟩
  intro z
  have h := L.weierstrassPExcept_add (0 : L.lattice) z
  change L.weierstrassPExcept 0 z+(1/(z-0)^2-1/(0:ℂ)^2)=L.weierstrassP z at h
  simp only [sub_zero,zero_pow (by decide : (2:ℕ)≠0),div_zero] at h
  linear_combination -h

/-- The difference is patched ONLY at lattice points, where its analytic limit is zero. -/
noncomputable def h24Difference {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) (z : ℂ) : ℂ := by
  classical
  exact if z ∈ (h24Periods b d).lattice then 0 else h10W b d z-(h24Periods b d).weierstrassP z

theorem h24_difference_period {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) (l : ℂ) (hl : l ∈ (h24Periods b d).lattice) :
    Function.Periodic (h24Difference b d) l := by
  classical
  let L := h24Periods b d
  have hW : Function.Periodic (h10W b d) l := (h13_W_exact_periods b d l).2 ((h24_lattice b d l).1 hl)
  have hP := L.periodic_weierstrassP (⟨l,hl⟩ : L.lattice)
  intro z
  have hm : z+l ∈ L.lattice ↔ z ∈ L.lattice := ⟨fun h => by simpa using L.lattice.sub_mem h hl,fun h => L.lattice.add_mem h hl⟩
  unfold h24Difference
  change (if z+l ∈ L.lattice then 0 else _) = (if z ∈ L.lattice then 0 else _)
  rw [hm,hW z,show L.weierstrassP (z+l)=L.weierstrassP z from hP z]

theorem h24_difference_analytic_zero {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) : AnalyticAt ℂ (h24Difference b d) 0 := by
  classical
  let L := h24Periods b d
  obtain ⟨R,hR,hR0,he⟩ := h24_W_regular_part b d
  have hp := h24_classical_regular_part L
  let F := fun z => R z-L.weierstrassPExcept 0 z
  have hF : AnalyticAt ℂ F 0 := hR.sub hp.1
  have hF0 : F 0=0 := by simp [F,hR0,hp.2.1]
  have hloc : ∀ᶠ z in 𝓝 (0:ℂ), z ∈ L.lattice → z=0 := by
    have hn := L.compl_lattice_sdiff_singleton_mem_nhds (0:ℂ)
    filter_upwards [hn] with z hz hmem
    by_contra hne
    exact hz ⟨hmem,by simpa using hne⟩
  have hpun : ∀ᶠ z in 𝓝[≠] (0:ℂ), h24Difference b d z=F z := by
    filter_upwards [he,hloc.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hl hn
    have hne : z≠0 := by simpa using hn
    have hm : z ∉ L.lattice := fun h => hne (hl h)
    unfold h24Difference
    rw [ite_eq_right hm]
    dsimp [F]
    have hpz := hp.2.2 z
    change h10W b d z-1/z^2=R z at hz
    linear_combination hz-hpz
  have hall : h24Difference b d =ᶠ[𝓝 (0:ℂ)] F := by
    rw [eventually_nhdsWithin_iff] at hpun
    filter_upwards [hpun] with z hz
    by_cases h : z=0
    · subst z
      rw [hF0]
      unfold h24Difference
      exact ite_eq_left L.lattice.zero_mem
    · exact hz (by simpa using h)
  exact hF.congr hall.symm

theorem h24_difference_entire {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) : Differentiable ℂ (h24Difference b d) := by
  classical
  let L := h24Periods b d
  intro z
  by_cases hz : z ∈ L.lattice
  · have he : (fun w : ℂ => h24Difference b d (w-z))=h24Difference b d := by
      funext w
      have hh := h24_difference_period b d z hz (w-z)
      simpa using hh.symm
    have h' : DifferentiableAt ℂ (fun w : ℂ => h24Difference b d (w-z)) z := by
      have h0 : z-z=0 := sub_self z
      have hfun : DifferentiableAt ℂ (h24Difference b d) (z-z) := by rw [h0]; exact (h24_difference_analytic_zero b d).differentiableAt
      have hg : DifferentiableAt ℂ (fun w : ℂ => w-z) z :=
        ((hasDerivAt_id z).sub_const z).differentiableAt
      have hc : DifferentiableAt ℂ (h24Difference b d ∘ (fun w : ℂ => w-z)) z :=
        DifferentiableAt.comp (f := fun w : ℂ => w - z)
          (g := h24Difference b d) z hfun hg
      exact hc
    rw [he] at h'
    exact h'
  · have hopen : ∀ᶠ w in 𝓝 z, w ∉ L.lattice := L.isClosed_lattice.isOpen_compl.mem_nhds hz
    have he : h24Difference b d =ᶠ[𝓝 z] (fun w => h10W b d w-L.weierstrassP w) := by
      filter_upwards [hopen] with w hw
      exact ite_eq_right hw
    have ha := (h24_W_analytic_off_lattice b d z hz).sub (L.analyticOnNhd_weierstrassP z hz)
    exact (ha.congr he.symm).differentiableAt

/-- Fundamental rectangle reduction by explicit integer floors, followed by Liouville. -/
theorem h24_difference_zero {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) (z : ℂ) : h24Difference b d z=0 := by
  classical
  let L := h24Periods b d
  let F := h24Difference b d
  have hd : Differentiable ℂ F := h24_difference_entire b d
  have hb : Bornology.IsBounded (Set.range F) := by
    have hcompact := (isCompact_closedBall (0:ℂ) (b.L+d.L)).image hd.continuous
    apply hcompact.isBounded.subset
    rintro y ⟨w,rfl⟩
    let m : ℤ := ⌊w.re/b.L⌋
    let n : ℤ := ⌊w.im/d.L⌋
    let l : ℂ := (m:ℂ)*(b.L:ℂ)+(n:ℂ)*(I*(d.L:ℂ))
    have hl : l ∈ L.lattice := PeriodPair.mem_lattice.mpr ⟨m,n,rfl⟩
    have hr : (w-l).re=w.re-(m:ℝ)*b.L := by simp [l,Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.mul_im]
    have hi : (w-l).im=w.im-(n:ℝ)*d.L := by simp [l,Complex.sub_im,Complex.add_im,Complex.mul_re,Complex.mul_im]
    have hm0 : (m:ℝ)*b.L ≤ w.re := (le_div_iff₀ b.L_pos).mp (Int.floor_le _)
    have hm1 : w.re < ((m:ℝ)+1)*b.L := (div_lt_iff₀ b.L_pos).mp (Int.lt_floor_add_one _)
    have hn0 : (n:ℝ)*d.L ≤ w.im := (le_div_iff₀ d.L_pos).mp (Int.floor_le _)
    have hn1 : w.im < ((n:ℝ)+1)*d.L := (div_lt_iff₀ d.L_pos).mp (Int.lt_floor_add_one _)
    have hr0 : 0≤(w-l).re := by rw [hr]; linarith
    have hi0 : 0≤(w-l).im := by rw [hi]; linarith
    have hball : w-l ∈ Metric.closedBall (0:ℂ) (b.L+d.L) := by
      rw [Metric.mem_closedBall,dist_zero_right]
      calc
        ‖w-l‖ ≤ |(w-l).re|+|(w-l).im| := Complex.norm_le_abs_re_add_abs_im _
        _ ≤ b.L+d.L := by rw [abs_of_nonneg hr0,abs_of_nonneg hi0,hr,hi]; nlinarith
    refine ⟨w-l,hball,?_⟩
    have h := h24_difference_period b d l hl (w-l)
    simpa using h.symm
  have h := hd.apply_eq_apply_of_bounded hb z 0
  exact h.trans (by
    change h24Difference b d 0=0
    unfold h24Difference
    exact ite_eq_left ((h24Periods b d).lattice.zero_mem))

/-- The candidate equals the independently defined classical lattice series at
    every regular point. No equality of totalized pole values is asserted. -/
theorem h24_weierstrass_identification {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) (z : ℂ) (hz : z ∉ (h24Periods b d).lattice) :
    h10W b d z=(h24Periods b d).weierstrassP z := by
  classical
  have h := h24_difference_zero b d z
  unfold h24Difference at h
  rw [ite_eq_right hz] at h
  exact sub_eq_zero.mp h

/-- Global identity in meromorphic germs, including the lattice points. -/
theorem h24_weierstrass_global {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) : ∀ z : ℂ,
    h10W b d =ᶠ[𝓝[≠] z] (h24Periods b d).weierstrassP := by
  refine h14_meromorphic_identity _ _ (h13_W_meromorphic b d) (h24Periods b d).meromorphic_weierstrassP b.L b.L_pos ?_
  intro t ht
  apply h24_weierstrass_identification
  intro hm
  obtain ⟨m,_,hr,_⟩ := (h24_lattice b d (t:ℂ)).1 hm
  have ha : b.a t=0 := (fg9_zero_lattice b t).2 ⟨m,by simpa using hr⟩
  exact (ne_of_gt (b.positive t ht)) ha

/-- Classical Gaussian isogeny, now stated in the independent Mathlib function. -/
theorem h24_classical_gaussian {C lam : ℝ} (b : RadiationCycle C 0 lam)
    (d : RadiationCycle C (-(0:ℝ)) lam) : ∀ z : ℂ,
    (fun w => (h24Periods b d).weierstrassP w+(h24Periods b d).weierstrassP (w+h14Delta b d)) =ᶠ[𝓝[≠] z]
      (fun w => (-2*I)*(h24Periods b d).weierstrassP ((1-I)*w)) := by
  let L := h24Periods b d
  intro z
  have h1 := h24_weierstrass_global b d z
  have h2 := h24_weierstrass_global b d (z+h14Delta b d)
  have h3 := h24_weierstrass_global b d ((1-I)*z)
  have ht : Tendsto (fun w : ℂ => w+h14Delta b d) (𝓝[≠] z) (𝓝[≠] (z+h14Delta b d)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(continuous_id.add continuous_const).continuousAt.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    simpa using hw
  have hr : Tendsto (fun w : ℂ => (1-I)*w) (𝓝[≠] z) (𝓝[≠] ((1-I)*z)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(continuous_const.mul continuous_id).continuousAt.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hn : w≠z := by simpa using hw
    have hc : (1-I:ℂ)≠0 := by intro h; have hh := congrArg Complex.re h; simp [Complex.sub_re] at hh
    exact fun h => hn (mul_left_cancel₀ hc h)
  filter_upwards [h1,ht.eventually h2,hr.eventually h3,h14_gaussian_trace b d z] with w h1w h2w h3w hg
  change h10W b d (w+h14Delta b d)=L.weierstrassP (w+h14Delta b d) at h2w
  change h10W b d ((1-I)*w)=L.weierstrassP ((1-I)*w) at h3w
  change h10W b d w=L.weierstrassP w at h1w
  change L.weierstrassP w+L.weierstrassP (w+h14Delta b d)=(-2*I)*L.weierstrassP ((1-I)*w)
  rw [← h1w,← h2w,← h3w]
  exact hg

end LemScalar

#print axioms LemScalar.h24_lattice
#print axioms LemScalar.h24_W_analytic_off_lattice
#print axioms LemScalar.h24_real_complex_deriv
#print axioms LemScalar.h24_A_analytic_real
#print axioms LemScalar.h24_A_real_jets
#print axioms LemScalar.h24_A_origin_jets
#print axioms LemScalar.h24_factor_second
#print axioms LemScalar.h24_A_cubic_factor
#print axioms LemScalar.h24_W_regular_part
#print axioms LemScalar.h24_classical_regular_part
#print axioms LemScalar.h24_difference_period
#print axioms LemScalar.h24_difference_analytic_zero
#print axioms LemScalar.h24_difference_entire
#print axioms LemScalar.h24_difference_zero
#print axioms LemScalar.h24_weierstrass_identification
#print axioms LemScalar.h24_weierstrass_global
#print axioms LemScalar.h24_classical_gaussian

namespace LemScalar
open Complex Filter Topology

/-- Explicit convergence to the cosmologically constructed function, not a
    definitional rebranding of that function. -/
theorem h24_lattice_series {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) (z : ℂ) (hz : z ∉ (h24Periods b d).lattice) :
    HasSum (fun (l : (h24Periods b d).lattice) => 1/(z-(l:ℂ))^2-1/(l:ℂ)^2) (h10W b d z) := by
  rw [h24_weierstrass_identification b d z hz]
  exact (h24Periods b d).hasSum_weierstrassP z

/-- Tensor potential in terms of the independently defined lattice series. -/
theorem h24_classical_tensor {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) : ∀ z : ℂ,
    (fun w => (h24Periods b d).weierstrassP (w+h14Delta b d)) =ᶠ[𝓝[≠] z]
    (fun w => -(lam:ℂ)*(h4A b d w)^2-(K:ℂ)/3) := by
  intro z
  have ht : Tendsto (fun w : ℂ => w+h14Delta b d) (𝓝[≠] z) (𝓝[≠] (z+h14Delta b d)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(continuous_id.add continuous_const).continuousAt.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    simpa using hw
  filter_upwards [ht.eventually (h24_weierstrass_global b d (z+h14Delta b d)),h14_half_shift_global b d z] with w hw hs
  exact hw.symm.trans hs

/-- The general curvature elliptic trace, using genuine lattice functions. -/
theorem h24_classical_scalar_trace {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) : ∀ z : ℂ,
    (fun w => (h24Periods b d).weierstrassP w+(h24Periods b d).weierstrassP (w+h14Delta b d)+(K:ℂ)/3) =ᶠ[𝓝[≠] z]
    (fun w => (C:ℂ)/(h4A b d w)^2-(lam:ℂ)*(h4A b d w)^2-(K:ℂ)/3) := by
  intro z
  filter_upwards [h24_weierstrass_global b d z,h24_classical_tensor b d z] with w hw ht
  change h10W b d w=(h24Periods b d).weierstrassP w at hw
  change (h24Periods b d).weierstrassP (w+h14Delta b d)=-(lam:ℂ)*(h4A b d w)^2-(K:ℂ)/3 at ht
  rw [← hw,ht]
  unfold h10W
  ring

end LemScalar

#print axioms LemScalar.h24_lattice_series
#print axioms LemScalar.h24_classical_tensor
#print axioms LemScalar.h24_classical_scalar_trace

namespace LemScalar
open Complex Filter Topology

/-- The diagonal half-period has its actual real and imaginary coordinates. -/
theorem h24_delta_coordinates {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) :
    (h14Delta b d).re=b.L/2 ∧ (h14Delta b d).im=d.L/2 := by
  constructor
  · simp [h14Delta,Complex.add_re,Complex.mul_re]
  · simp [h14Delta,Complex.add_im,Complex.mul_im]

/-- The scalar lattice is the index-two enlargement of the rectangular lattice. -/
noncomputable def h24ScalarPeriods {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) : PeriodPair where
  ω₁ := (b.L:ℂ)
  ω₂ := h14Delta b d
  indep := by
    apply LinearIndependent.pair_iff.mpr
    intro s t h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    have hr' : s*b.L+t*(b.L/2)=0 := by simpa [Complex.add_re,Complex.smul_re,smul_eq_mul,(h24_delta_coordinates b d).1] using hr
    have hi' : t*(d.L/2)=0 := by simpa [Complex.add_im,Complex.smul_im,smul_eq_mul,(h24_delta_coordinates b d).2] using hi
    have ht : t=0 := (mul_eq_zero.mp hi').resolve_right (ne_of_gt (half_pos d.L_pos))
    rw [ht,zero_mul,add_zero] at hr'
    exact ⟨(mul_eq_zero.mp hr').resolve_right (ne_of_gt b.L_pos),ht⟩

theorem h24_half_im_not_lattice {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) (z : ℂ) (hz : z.im=d.L/2) :
    z ∉ (h24Periods b d).lattice := by
  intro h
  obtain ⟨_,n,_,hn⟩ := (h24_lattice b d z).1 h
  rw [hz] at hn
  have hm : (n:ℝ)*d.L=(1/2:ℝ)*d.L := by linarith
  have hn' : (n:ℝ)=1/2 := mul_right_cancel₀ (ne_of_gt d.L_pos) hm
  have hi : (2:ℤ)*n=1 := by exact_mod_cast (show (2:ℝ)*(n:ℝ)=1 by linarith)
  omega

theorem h24_delta_not_lattice {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) : h14Delta b d ∉ (h24Periods b d).lattice :=
  h24_half_im_not_lattice b d _ (h24_delta_coordinates b d).2

theorem h24_two_delta_lattice {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) : 2*h14Delta b d ∈ (h24Periods b d).lattice := by
  apply PeriodPair.mem_lattice.mpr
  refine ⟨1,1,?_⟩
  simp only [Int.cast_one, one_mul, h24Periods]
  unfold h14Delta
  ring

/-- Every point of the scalar lattice belongs to exactly one of the original
    lattice and its translate by the diagonal half-period. -/
theorem h24_scalar_lattice_cosets {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) (z : ℂ) :
    z ∈ (h24ScalarPeriods b d).lattice ↔
      z ∈ (h24Periods b d).lattice ∨ z-h14Delta b d ∈ (h24Periods b d).lattice := by
  let δ := h14Delta b d
  constructor
  · intro h
    obtain ⟨m,n,hmn⟩ := PeriodPair.mem_lattice.mp h
    change (m:ℂ)*(b.L:ℂ)+(n:ℂ)*δ=z at hmn
    let k : ℤ := n/2
    have hp : n=2*k ∨ n=2*k+1 := by dsimp [k]; omega
    rcases hp with he | ho
    · left
      apply PeriodPair.mem_lattice.mpr
      refine ⟨m+k,k,?_⟩
      change ((m+k:ℤ):ℂ)*(b.L:ℂ)+(k:ℂ)*(I*(d.L:ℂ))=z
      rw [← hmn,he]
      push_cast
      dsimp [δ,h14Delta]
      ring
    · right
      apply PeriodPair.mem_lattice.mpr
      refine ⟨m+k,k,?_⟩
      change ((m+k:ℤ):ℂ)*(b.L:ℂ)+(k:ℂ)*(I*(d.L:ℂ))=z-δ
      rw [← hmn,ho]
      push_cast
      dsimp [δ,h14Delta]
      ring
  · rintro (h|h)
    · obtain ⟨m,n,hmn⟩ := PeriodPair.mem_lattice.mp h
      change (m:ℂ)*(b.L:ℂ)+(n:ℂ)*(I*(d.L:ℂ))=z at hmn
      apply PeriodPair.mem_lattice.mpr
      refine ⟨m-n,2*n,?_⟩
      change ((m-n:ℤ):ℂ)*(b.L:ℂ)+((2*n:ℤ):ℂ)*δ=z
      rw [← hmn]
      push_cast
      dsimp [δ,h14Delta]
      ring
    · obtain ⟨m,n,hmn⟩ := PeriodPair.mem_lattice.mp h
      change (m:ℂ)*(b.L:ℂ)+(n:ℂ)*(I*(d.L:ℂ))=z-δ at hmn
      apply PeriodPair.mem_lattice.mpr
      refine ⟨m-n,2*n+1,?_⟩
      change ((m-n:ℤ):ℂ)*(b.L:ℂ)+((2*n+1:ℤ):ℂ)*δ=z
      push_cast
      dsimp [δ,h14Delta] at hmn ⊢
      linear_combination hmn

/-- Direct splitting of the convergent classical lattice series over the two
    cosets. This is independent of the candidate-function trace identity. -/
theorem h24_classical_lattice_trace {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) (z : ℂ) :
    (h24ScalarPeriods b d).weierstrassP z=
      (h24Periods b d).weierstrassP z+(h24Periods b d).weierstrassP (z+h14Delta b d)-
        (h24Periods b d).weierstrassP (h14Delta b d) := by
  classical
  let L := h24Periods b d
  let J := h24ScalarPeriods b d
  let δ := h14Delta b d
  let e : L.lattice ⊕ L.lattice → J.lattice := fun s => match s with
    | Sum.inl l => ⟨(l:ℂ),(h24_scalar_lattice_cosets b d (l:ℂ)).2 (Or.inl l.property)⟩
    | Sum.inr l => ⟨δ+(l:ℂ),(h24_scalar_lattice_cosets b d _).2 (Or.inr (by change δ + (l:ℂ) - δ ∈ L.lattice; rw [show δ + (l:ℂ) - δ = (l:ℂ) by ring]; exact l.property))⟩
  have hinj : Function.Injective e := by
    intro x y h
    rcases x with x|x
    · rcases y with y|y
      · have hh := congrArg (fun v : J.lattice => (v:ℂ)) h
        change (x:ℂ)=(y:ℂ) at hh
        exact congrArg Sum.inl (Subtype.ext hh)
      · exfalso
        have hh := congrArg (fun v : J.lattice => (v:ℂ)) h
        change (x:ℂ)=δ+(y:ℂ) at hh
        have he : (x:ℂ)-(y:ℂ)=δ := by rw [hh]; ring
        apply h24_delta_not_lattice b d
        change δ ∈ L.lattice
        rw [← he]
        exact L.lattice.sub_mem x.property y.property
    · rcases y with y|y
      · exfalso
        have hh := congrArg (fun v : J.lattice => (v:ℂ)) h
        change δ+(x:ℂ)=(y:ℂ) at hh
        have he : (y:ℂ)-(x:ℂ)=δ := by rw [← hh]; ring
        apply h24_delta_not_lattice b d
        change δ ∈ L.lattice
        rw [← he]
        exact L.lattice.sub_mem y.property x.property
      · have hh := congrArg (fun v : J.lattice => (v:ℂ)) h
        change δ+(x:ℂ)=δ+(y:ℂ) at hh
        exact congrArg Sum.inr (Subtype.ext (add_left_cancel hh))
  have hsurj : Function.Surjective e := by
    intro w
    rcases (h24_scalar_lattice_cosets b d (w:ℂ)).1 w.property with hw|hw
    · exact ⟨Sum.inl ⟨(w:ℂ),hw⟩,Subtype.ext rfl⟩
    · refine ⟨Sum.inr ⟨(w:ℂ)-δ,hw⟩,Subtype.ext ?_⟩
      change δ+((w:ℂ)-δ)=(w:ℂ)
      ring
  let E : L.lattice ⊕ L.lattice ≃ J.lattice := Equiv.ofBijective e ⟨hinj,hsurj⟩
  let f := fun l : J.lattice => 1/(z-(l:ℂ))^2-1/(l:ℂ)^2
  have h1 : HasSum ((f ∘ E) ∘ Sum.inl) (L.weierstrassP z) := by
    change HasSum (fun l : L.lattice => 1/(z-(l:ℂ))^2-1/(l:ℂ)^2) _
    exact L.hasSum_weierstrassP z
  have h2 : HasSum ((f ∘ E) ∘ Sum.inr) (L.weierstrassP (z-δ)-L.weierstrassP (-δ)) := by
    have h := (L.hasSum_weierstrassP (z-δ)).sub (L.hasSum_weierstrassP (-δ))
    change HasSum (fun l : L.lattice => 1/(z-(δ+(l:ℂ)))^2-1/(δ+(l:ℂ))^2) _
    convert h using 1
    funext l
    rw [show z-(δ+(l:ℂ))=z-δ-(l:ℂ) by ring,show (-δ-(l:ℂ))^2=(δ+(l:ℂ))^2 by ring]
    ring
  have hs := E.hasSum_iff.mp (h1.sum h2)
  have hsum := (J.hasSum_weierstrassP z).unique hs
  have hp : L.weierstrassP (z+δ)=L.weierstrassP (z-δ) := by
    have h := L.periodic_weierstrassP (⟨2*δ,h24_two_delta_lattice b d⟩ : L.lattice) (z-δ)
    change L.weierstrassP (z-δ+2*δ)=L.weierstrassP (z-δ) at h
    rwa [show z-δ+2*δ=z+δ by ring] at h
  change J.weierstrassP z=L.weierstrassP z+L.weierstrassP (z+δ)-L.weierstrassP δ
  rw [hsum, hp, L.weierstrassP_neg δ]
  ring

/-- The normalization constant in the trace is the actual classical half-period value. -/
theorem h24_classical_delta_value {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) :
    (h24Periods b d).weierstrassP (h14Delta b d)= -(K:ℂ)/3 := by
  rw [← h24_weierstrass_identification b d _ (h24_delta_not_lattice b d)]
  have h := h14_half_shift_real b d 0
  simp [b.a_zero] at h
  linear_combination h

/-- Complete analytic identification of the scalar Lamé potential with the
    classical Weierstrass function on its own index-two lattice. -/
theorem h24_scalar_weierstrass_global {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) : ∀ z : ℂ,
    (h24ScalarPeriods b d).weierstrassP =ᶠ[𝓝[≠] z]
      (fun w => (C:ℂ)/(h4A b d w)^2-(lam:ℂ)*(h4A b d w)^2-(K:ℂ)/3) := by
  intro z
  filter_upwards [h24_classical_scalar_trace b d z] with w hw
  rw [h24_classical_lattice_trace b d w,h24_classical_delta_value b d]
  change (h24Periods b d).weierstrassP w+(h24Periods b d).weierstrassP (w+h14Delta b d)+(K:ℂ)/3 = _ at hw
  linear_combination hw

end LemScalar

#print axioms LemScalar.h24_delta_coordinates
#print axioms LemScalar.h24_half_im_not_lattice
#print axioms LemScalar.h24_delta_not_lattice
#print axioms LemScalar.h24_two_delta_lattice
#print axioms LemScalar.h24_scalar_lattice_cosets
#print axioms LemScalar.h24_classical_lattice_trace
#print axioms LemScalar.h24_classical_delta_value
#print axioms LemScalar.h24_scalar_weierstrass_global

namespace LemScalar
open Complex Filter Topology

/-- The real physical interval is disjoint from both lattices, and its
    half-period translate is disjoint from the rectangular lattice. -/
theorem h24_real_off_lattices {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) (t : ℝ) (ht : t ∈ Set.Ioo 0 b.L) :
    (t:ℂ) ∉ (h24Periods b d).lattice ∧
    (t:ℂ) ∉ (h24ScalarPeriods b d).lattice ∧
    (t:ℂ)+h14Delta b d ∉ (h24Periods b d).lattice := by
  have hn : (t:ℂ) ∉ (h24Periods b d).lattice := by
    intro hm
    obtain ⟨m,_,hr,_⟩ := (h24_lattice b d (t:ℂ)).1 hm
    have ha := (fg9_zero_lattice b t).2 ⟨m,by simpa using hr⟩
    exact (ne_of_gt (b.positive t ht)) ha
  refine ⟨hn,?_,?_⟩
  · intro hm
    rcases (h24_scalar_lattice_cosets b d (t:ℂ)).1 hm with hm|hm
    · exact hn hm
    · have hh := (h24Periods b d).lattice.neg_mem hm
      exact h24_half_im_not_lattice b d (-( (t:ℂ)-h14Delta b d))
        (by simp [Complex.sub_im,(h24_delta_coordinates b d).2]) hh
  · exact h24_half_im_not_lattice b d _ (by simp [Complex.add_im,(h24_delta_coordinates b d).2])

/-- Exact values of the two independent lattice functions on the real interval. -/
theorem h24_real_lattice_values {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) (t : ℝ) (ht : t ∈ Set.Ioo 0 b.L) :
    (h24Periods b d).weierstrassP (t:ℂ)=((C/(b.a t)^2-K/3:ℝ):ℂ) ∧
    (h24ScalarPeriods b d).weierstrassP (t:ℂ)=((C/(b.a t)^2-lam*(b.a t)^2-K/3:ℝ):ℂ) := by
  have hn := h24_real_off_lattices b d t ht
  have h1 := (h24_weierstrass_identification b d (t:ℂ) hn.1).symm
  have h2 := (h24_weierstrass_identification b d ((t:ℂ)+h14Delta b d) hn.2.2).symm
  have hW : (h24Periods b d).weierstrassP (t:ℂ)=(C:ℂ)/(b.a t:ℂ)^2-(K:ℂ)/3 := by
    rw [h1,h10W,h4_real_restriction b d t]
  constructor
  · push_cast
    exact hW
  · rw [h24_classical_lattice_trace b d (t:ℂ),h24_classical_delta_value b d,hW,h2,h14_half_shift_real b d t]
    push_cast
    ring

/-- Real restriction derivative with a local, rather than global, agreement. -/
theorem h24_real_complex_deriv_local (F : ℂ → ℂ) (f : ℝ → ℝ) (t u : ℝ)
    (hF : DifferentiableAt ℂ F (t:ℂ)) (hf : HasDerivAt f u t)
    (h : (fun x : ℝ => F (x:ℂ)) =ᶠ[𝓝 t] (fun x : ℝ => (f x:ℂ))) :
    deriv F (t:ℂ)=(u:ℂ) := by
  have hh := hF.hasDerivAt.comp_ofReal
  change HasDerivAt (fun x : ℝ => F (x:ℂ)) (deriv F (t:ℂ)) t at hh
  exact (hh.congr_of_eventuallyEq h.symm).unique hf.ofReal_comp

/-- Actual scalar lattice cubic coefficients agree with the cosmological cubic
    at each regular physical point. -/
theorem h24_scalar_cubic_comparison {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) (t : ℝ) (ht : t ∈ Set.Ioo 0 b.L) :
    (h24ScalarPeriods b d).g₂*(h24ScalarPeriods b d).weierstrassP (t:ℂ)+(h24ScalarPeriods b d).g₃ =
      (g2 C K lam:ℂ)*(h24ScalarPeriods b d).weierstrassP (t:ℂ)+(g3 C K lam:ℂ) := by
  let J := h24ScalarPeriods b d
  let f := fun x : ℝ => C*((b.a x)^2)⁻¹-lam*(b.a x)^2-K/3
  let u := (-2*C/(b.a t)^3-2*lam*b.a t)*b.v t
  have hn := (h24_real_off_lattices b d t ht).2.1
  have ha : b.a t≠0 := ne_of_gt (b.positive t ht)
  have h := hubble_weierstrass C K lam b.a (b.v t) t ha (b.da t) (b.friedmann t)
  have hf : HasDerivAt f u t := h.1
  have he : (fun x : ℝ => J.weierstrassP (x:ℂ)) =ᶠ[𝓝 t] (fun x : ℝ => (f x:ℂ)) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    simpa [f,div_eq_mul_inv] using (h24_real_lattice_values b d x hx).2
  have hp : J.weierstrassP (t:ℂ)=(f t:ℂ) := by
    have hh : ∀ᶠ x : ℝ in 𝓝 t, J.weierstrassP (x:ℂ) = (f x:ℂ) := he
    exact hh.self_of_nhds
  have hd := h24_real_complex_deriv_local J.weierstrassP f t u
    (J.analyticOnNhd_weierstrassP (t:ℂ) hn).differentiableAt hf he
  rw [J.deriv_weierstrassP] at hd
  have h1 := J.derivWeierstrassP_sq (t:ℂ) hn
  have h2 : (u:ℂ)^2=4*(f t:ℂ)^3-(g2 C K lam:ℂ)*(f t:ℂ)-(g3 C K lam:ℂ) := by
    dsimp [u,f]
    exact_mod_cast h.2
  rw [← hd,← hp] at h2
  change J.g₂*J.weierstrassP (t:ℂ)+J.g₃= _
  linear_combination h1-h2

/-- Rectangular lattice cubic, derived from the real Friedmann first integral. -/
theorem h24_tensor_cubic_algebra (C K lam a v : ℝ) (ha : a≠0)
    (hv : v^2=C-K*a^2-lam*a^4) :
    ((-2*C/a^3)*v)^2 = 4*(C/a^2-K/3)^3-(4*K^2/3+4*C*lam)*(C/a^2-K/3)
      -(8*K^3/27+4*C*lam*K/3) := by
  rw [mul_pow,hv]
  field_simp [ha]
  ring

theorem h24_tensor_cubic_comparison {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) (t : ℝ) (ht : t ∈ Set.Ioo 0 b.L) :
    (h24Periods b d).g₂*(h24Periods b d).weierstrassP (t:ℂ)+(h24Periods b d).g₃ =
      ((4*K^2/3+4*C*lam:ℝ):ℂ)*(h24Periods b d).weierstrassP (t:ℂ)+((8*K^3/27+4*C*lam*K/3:ℝ):ℂ) := by
  let J := h24Periods b d
  let f := fun x : ℝ => C/(b.a x)^2-K/3
  let u := (-2*C/(b.a t)^3)*b.v t
  have hn := (h24_real_off_lattices b d t ht).1
  have ha : b.a t≠0 := ne_of_gt (b.positive t ht)
  have hf : HasDerivAt f u t := by
    have h2 : HasDerivAt (fun x : ℝ => (b.a x)^2) (2*b.a t*b.v t) t := by
      have hh := (b.da t).pow 2
      change HasDerivAt (fun x : ℝ => (b.a x)^2) _ t at hh
      exact hh.congr_deriv (by ring)
    have hh := ((hasDerivAt_const t C).div h2 (pow_ne_zero 2 ha)).sub_const (K/3)
    change HasDerivAt f _ t at hh
    apply hh.congr_deriv
    dsimp [u]
    field_simp [ha]
    ring
  have he : (fun x : ℝ => J.weierstrassP (x:ℂ)) =ᶠ[𝓝 t] (fun x : ℝ => (f x:ℂ)) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    exact (h24_real_lattice_values b d x hx).1
  have hp : J.weierstrassP (t:ℂ)=(f t:ℂ) := by
    have hh : ∀ᶠ x : ℝ in 𝓝 t, J.weierstrassP (x:ℂ) = (f x:ℂ) := he
    exact hh.self_of_nhds
  have hd := h24_real_complex_deriv_local J.weierstrassP f t u
    (J.analyticOnNhd_weierstrassP (t:ℂ) hn).differentiableAt hf he
  rw [J.deriv_weierstrassP] at hd
  have h1 := J.derivWeierstrassP_sq (t:ℂ) hn
  have h2 : (u:ℂ)^2=4*(f t:ℂ)^3-((4*K^2/3+4*C*lam:ℝ):ℂ)*(f t:ℂ)-((8*K^3/27+4*C*lam*K/3:ℝ):ℂ) := by
    dsimp [u,f]
    exact_mod_cast h24_tensor_cubic_algebra C K lam (b.a t) (b.v t) ha (b.friedmann t)
  rw [← hd,← hp] at h2
  change J.g₂*J.weierstrassP (t:ℂ)+J.g₃= _
  linear_combination h1-h2

/-- Two distinct values determine the two affine coefficients uniquely. -/
theorem h24_cubic_coefficients_unique (x y a b A B : ℂ) (hne : x≠y)
    (h1 : a*x+b=A*x+B) (h2 : a*y+b=A*y+B) : a=A ∧ b=B := by
  have h : (a-A)*(x-y)=0 := by linear_combination h1-h2
  have ha : a=A := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne))
  exact ⟨ha,by rw [ha] at h1; exact add_left_cancel h1⟩

/-- Both actual lattice functions take distinct values at the quarter and
    eighth cycle. This excludes an accidental match of just one cubic value. -/
theorem h24_distinct_lattice_values {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) :
    (h24Periods b d).weierstrassP ((b.L/2:ℝ):ℂ) ≠ (h24Periods b d).weierstrassP ((b.L/4:ℝ):ℂ) ∧
    (h24ScalarPeriods b d).weierstrassP ((b.L/2:ℝ):ℂ) ≠ (h24ScalarPeriods b d).weierstrassP ((b.L/4:ℝ):ℂ) := by
  have ht : b.L/2 ∈ Set.Ioo 0 b.L := ⟨by linarith [b.L_pos],by linarith [b.L_pos]⟩
  have hs : b.L/4 ∈ Set.Ioo 0 b.L := ⟨by linarith [b.L_pos],by linarith [b.L_pos]⟩
  have hv : b.v (b.L/2)=0 := (h4_cycle_quarter_shift b).2.1
  have hv' : b.v (b.L/4)≠0 := by
    intro h
    obtain ⟨n,hn⟩ := (h4_turning_lattice b (b.L/4)).1 h
    have he : (n:ℝ)*b.L=(-1/4:ℝ)*b.L := by linarith
    have he' : (n:ℝ)= -1/4 := mul_right_cancel₀ (ne_of_gt b.L_pos) he
    have hi : (4:ℤ)*n= -1 := by exact_mod_cast (show (4:ℝ)*(n:ℝ)= -1 by linarith)
    omega
  have ha : b.a (b.L/2)≠0 := ne_of_gt (b.positive _ ht)
  have ha' : b.a (b.L/4)≠0 := ne_of_gt (b.positive _ hs)
  have hM : (b.a (b.L/2))^2=b.M := (h4_turning_condition b _).2.1 hv
  have hM' : (b.a (b.L/4))^2≠b.M := fun h => hv' ((h4_turning_condition b _).2.2 h)
  have h1 := h24_real_lattice_values b d _ ht
  have h2 := h24_real_lattice_values b d _ hs
  constructor
  · intro he
    rw [h1.1,h2.1] at he
    have hr : C/(b.a (b.L/2))^2-K/3=C/(b.a (b.L/4))^2-K/3 := by exact_mod_cast he
    have hh : C/(b.a (b.L/2))^2=C/(b.a (b.L/4))^2 := by linarith
    have hh' : (b.a (b.L/4))^2=(b.a (b.L/2))^2 := by
      apply mul_left_cancel₀ (ne_of_gt b.C_pos)
      exact (div_eq_div_iff (pow_ne_zero 2 ha) (pow_ne_zero 2 ha')).1 hh
    exact hM' (hh'.trans hM)
  · intro he
    rw [h1.2,h2.2] at he
    have hr : C/(b.a (b.L/2))^2-lam*(b.a (b.L/2))^2-K/3=
        C/(b.a (b.L/4))^2-lam*(b.a (b.L/4))^2-K/3 := by exact_mod_cast he
    have hp (t : ℝ) (hn : b.a t≠0) : C/(b.a t)^2-lam*(b.a t)^2-K/3=(b.v t)^2/(b.a t)^2+2*K/3 := by
      rw [b.friedmann t]
      field_simp [hn]
      ring
    rw [hp _ ha,hp _ ha',hv] at hr
    have hz : (b.v (b.L/4))^2/(b.a (b.L/4))^2=0 := by
      simp only [zero_pow (by decide : (2:ℕ)≠0),zero_div,zero_add] at hr
      linarith
    exact (div_ne_zero (pow_ne_zero 2 hv') (pow_ne_zero 2 ha')) hz

/-- The independently defined Eisenstein-series invariants of BOTH actual
    period lattices are the constants obtained from the cosmological equations. -/
theorem h24_actual_lattice_invariants {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) :
    (h24Periods b d).g₂=((4*K^2/3+4*C*lam:ℝ):ℂ) ∧
    (h24Periods b d).g₃=((8*K^3/27+4*C*lam*K/3:ℝ):ℂ) ∧
    (h24ScalarPeriods b d).g₂=(g2 C K lam:ℂ) ∧
    (h24ScalarPeriods b d).g₃=(g3 C K lam:ℂ) := by
  have ht : b.L/2 ∈ Set.Ioo 0 b.L := ⟨by linarith [b.L_pos],by linarith [b.L_pos]⟩
  have hs : b.L/4 ∈ Set.Ioo 0 b.L := ⟨by linarith [b.L_pos],by linarith [b.L_pos]⟩
  have he := h24_distinct_lattice_values b d
  have hT := h24_cubic_coefficients_unique _ _ _ _ _ _ he.1
    (h24_tensor_cubic_comparison b d _ ht) (h24_tensor_cubic_comparison b d _ hs)
  have hS := h24_cubic_coefficients_unique _ _ _ _ _ _ he.2
    (h24_scalar_cubic_comparison b d _ ht) (h24_scalar_cubic_comparison b d _ hs)
  exact ⟨hT.1,hT.2,hS.1,hS.2⟩

end LemScalar

#print axioms LemScalar.h24_real_off_lattices
#print axioms LemScalar.h24_real_lattice_values
#print axioms LemScalar.h24_real_complex_deriv_local
#print axioms LemScalar.h24_scalar_cubic_comparison
#print axioms LemScalar.h24_tensor_cubic_algebra
#print axioms LemScalar.h24_tensor_cubic_comparison
#print axioms LemScalar.h24_cubic_coefficients_unique
#print axioms LemScalar.h24_distinct_lattice_values
#print axioms LemScalar.h24_actual_lattice_invariants

namespace LemScalar
open Complex Filter Topology

/-! H25: classical zeta and sigma, independent series/product definitions.
The local identities below are complemented by H26, which establishes
locally uniform convergence, entire sigma and the classical zeta derivative.
The complete infinite-product logarithmic derivative remains outside this scope. -/

noncomputable def h25ZetaTerm (w z : ℂ) : ℂ :=
  1/(z-w)+1/w+z/w^2

noncomputable def h25Zeta (J : PeriodPair) (z : ℂ) : ℂ :=
  ∑' w : J.lattice, h25ZetaTerm (w:ℂ) z

noncomputable def h25SigmaFactor (w z : ℂ) : ℂ :=
  (1-z/w)*Complex.exp (z/w+z^2/(2*w^2))

noncomputable def h25Sigma (J : PeriodPair) (z : ℂ) : ℂ :=
  z * ∏' w : J.lattice, h25SigmaFactor (w:ℂ) z

/-- Cancellation of the first two inverse powers of a nonzero lattice point. -/
theorem h25_zeta_term_rational (w z : ℂ) (hw : w ≠ 0) (hz : z ≠ w) :
    h25ZetaTerm w z = z^2/(w^2*(z-w)) := by
  unfold h25ZetaTerm
  field_simp [hw,sub_ne_zero.mpr hz]
  ring

/-- The zero lattice point contributes exactly the principal zeta term. -/
theorem h25_zeta_zero_term (z : ℂ) : h25ZetaTerm 0 z = 1/z := by
  simp [h25ZetaTerm]

/-- The zero lattice point has neutral sigma factor. -/
theorem h25_sigma_zero_factor (z : ℂ) : h25SigmaFactor 0 z = 1 := by
  simp [h25SigmaFactor]

/-- Each sigma factor is normalized at the origin. -/
theorem h25_sigma_factor_origin (w : ℂ) : h25SigmaFactor w 0 = 1 := by
  simp [h25SigmaFactor]

/-- Exactly the nonzero lattice point gives the zero of its factor. -/
theorem h25_sigma_factor_zero_iff (w z : ℂ) (hw : w ≠ 0) :
    h25SigmaFactor w z = 0 ↔ z = w := by
  unfold h25SigmaFactor
  rw [mul_eq_zero]
  have he := Complex.exp_ne_zero (z/w+z^2/(2*w^2))
  constructor
  · intro h
    have hh : 1-z/w=0 := h.resolve_right he
    have hh' : z/w=1 := by linear_combination -hh
    simpa only [one_mul] using (div_eq_iff hw).mp hh'
  · intro h
    left
    rw [h,div_self hw,sub_self]

/-- The zeta summand differentiates to minus the corresponding wp summand. -/
theorem h25_zeta_term_deriv (w z : ℂ) (hz : z ≠ w) :
    HasDerivAt (h25ZetaTerm w) (-(1/(z-w)^2-1/w^2)) z := by
  have h := (hasDerivAt_id z).sub_const w
  have hi := (hasDerivAt_const z (1:ℂ)).div h (sub_ne_zero.mpr hz)
  have hj := (hasDerivAt_id z).div_const (w^2)
  have hk := (hi.add_const (1/w)).add hj
  change HasDerivAt (h25ZetaTerm w) _ z at hk
  apply hk.congr_deriv
  simp only [id_eq]
  ring

/-- The logarithmic derivative of each nonzero sigma factor is the zeta summand.
Written without division by the factor, hence also suitable for finite products. -/
theorem h25_sigma_factor_deriv (w z : ℂ) (hw : w ≠ 0) (hz : z ≠ w) :
    HasDerivAt (h25SigmaFactor w) (h25SigmaFactor w z*h25ZetaTerm w z) z := by
  have hlin := (hasDerivAt_id z).div_const w
  have hq := ((hasDerivAt_id z).pow 2).div_const (2*w^2)
  have hexp := (Complex.hasDerivAt_exp (z/w+z^2/(2*w^2))).comp z (hlin.add hq)
  have hfac := ((hasDerivAt_const z (1:ℂ)).sub hlin).mul hexp
  change HasDerivAt (h25SigmaFactor w) _ z at hfac
  apply hfac.congr_deriv
  unfold h25SigmaFactor h25ZetaTerm
  simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id_eq]
  field_simp [hw,sub_ne_zero.mpr hz]
  ring

/-- Finite canonical products already obey the exact logarithmic derivative
identity; the infinite limit is a separate locally-uniform convergence task. -/
theorem h25_finite_sigma_deriv (s : Finset ℂ) (z : ℂ)
    (hs : ∀ w ∈ s, w ≠ 0 ∧ z ≠ w) :
    HasDerivAt (fun x => ∏ w ∈ s, h25SigmaFactor w x)
      ((∏ w ∈ s, h25SigmaFactor w z)*(∑ w ∈ s, h25ZetaTerm w z)) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (hasDerivAt_const z (1:ℂ))
  | @insert w s hw ih =>
    have hws := hs w (Finset.mem_insert_self w s)
    have hss : ∀ v ∈ s, v ≠ 0 ∧ z ≠ v := fun v hv => hs v (Finset.mem_insert_of_mem hv)
    have hp := (h25_sigma_factor_deriv w z hws.1 hws.2).mul (ih hss)
    simp only [Finset.prod_insert hw,Finset.sum_insert hw]
    apply hp.congr_deriv
    ring

/-- On the physical regular interval the constructive primitive differentiates
    to the independently defined scalar lattice wp (using H24). -/
theorem h25_real_zeta_classical_deriv {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) (t : ℝ) (ht : t ∈ Set.Ioo 0 b.L) :
    HasDerivAt (fun x : ℝ => (h1RealZeta b x:ℂ))
      (-(h24ScalarPeriods b d).weierstrassP (t:ℂ)) t := by
  rw [(h24_real_lattice_values b d t ht).2]
  simpa only [Complex.ofReal_neg] using
    (h1_zeta_derivative b t (ne_of_gt (b.positive t ht))).ofReal_comp

/-- Explicit analytic bridge obligation: once termwise differentiation is
    established, both primitives have equal derivatives on the physical interval.
    This is NOT an unconditional identification with the classical zeta series. -/
theorem h25_zeta_bridge_deriv {C K lam : ℝ} (b : RadiationCycle C K lam)
    (d : RadiationCycle C (-K) lam) (t : ℝ) (ht : t ∈ Set.Ioo 0 b.L)
    (h : HasDerivAt (h25Zeta (h24ScalarPeriods b d))
      (-(h24ScalarPeriods b d).weierstrassP (t:ℂ)) (t:ℂ)) :
    HasDerivAt (fun x : ℝ => h25Zeta (h24ScalarPeriods b d) (x:ℂ) - (h1RealZeta b x:ℂ)) 0 t := by
  have hh := h.comp_ofReal
  have hd := hh.sub (h25_real_zeta_classical_deriv b d t ht)
  change HasDerivAt (fun x : ℝ => h25Zeta (h24ScalarPeriods b d) (x:ℂ) - (h1RealZeta b x:ℂ)) _ t at hd
  exact hd.congr_deriv (by ring)

end LemScalar

#print axioms LemScalar.h25_zeta_term_rational
#print axioms LemScalar.h25_zeta_zero_term
#print axioms LemScalar.h25_sigma_zero_factor
#print axioms LemScalar.h25_sigma_factor_origin
#print axioms LemScalar.h25_sigma_factor_zero_iff
#print axioms LemScalar.h25_zeta_term_deriv
#print axioms LemScalar.h25_sigma_factor_deriv
#print axioms LemScalar.h25_finite_sigma_deriv
#print axioms LemScalar.h25_real_zeta_classical_deriv
#print axioms LemScalar.h25_zeta_bridge_deriv

namespace LemScalar
open Complex Filter Topology

/-! H26: analytic convergence of the classical lattice definitions. -/

/-- The rank-two lattice has a summable inverse cubic norm. -/
theorem h26_lattice_majorant (J : PeriodPair) :
    Summable (fun w : J.lattice => ‖(w:ℂ)‖ ^ (-3:ℤ)) := by
  apply ZLattice.summable_norm_zpow
  rw [J.finrank_lattice]
  norm_num

/-- Uniform estimate for distant zeta summands. -/
theorem h26_zeta_bound (r : ℝ) (hr : 0 < r) (z w : ℂ)
    (hz : ‖z‖ < r) (hw : 2*r ≤ ‖w‖) :
    ‖h25ZetaTerm w z‖ ≤ (2*r^2)*‖w‖ ^ (-3:ℤ) := by
  have hwp : 0 < ‖w‖ := by linarith
  have hwn : w ≠ 0 := norm_pos_iff.mp hwp
  have htri : ‖w‖ ≤ ‖z-w‖ + ‖z‖ := by
    calc
      ‖w‖ = ‖z-(z-w)‖ := by congr 1; ring
      _ ≤ ‖z‖ + ‖z-w‖ := norm_sub_le _ _
      _ = _ := add_comm _ _
  have hd : ‖w‖/2 ≤ ‖z-w‖ := by linarith
  have hdp : 0 < ‖z-w‖ := by linarith
  rw [h25_zeta_term_rational w z hwn (sub_ne_zero.mp (norm_pos_iff.mp hdp)),
    norm_div, norm_mul, norm_pow, norm_pow]
  simp only [zpow_neg]
  rw [← div_eq_mul_inv]
  apply (div_le_div_iff₀ (mul_pos (pow_pos hwp _) hdp) (pow_pos hwp _)).2
  have hz2 : ‖z‖^2 ≤ r^2 := by nlinarith [norm_nonneg z]
  have h1 : ‖z‖^2*‖w‖^3 ≤ r^2*‖w‖^3 :=
    mul_le_mul_of_nonneg_right hz2 (pow_nonneg hwp.le _)
  have h2 : r^2*‖w‖ ≤ 2*r^2*‖z-w‖ := by
    nlinarith [mul_le_mul_of_nonneg_left hd (sq_nonneg r)]
  have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖w‖)
  nlinarith

/-- The classical zeta sum converges locally uniformly (in Lean's totalized
pointwise convention; holomorphicity is asserted only off the lattice). -/
theorem h26_zeta_convergence (J : PeriodPair) :
    HasSumLocallyUniformly (fun w : J.lattice => h25ZetaTerm (w:ℂ)) (h25Zeta J) := by
  unfold h25Zeta
  apply J.hasSumLocallyUniformly_aux _ (fun r w => (2*r^2)*‖(w:ℂ)‖ ^ (-3:ℤ))
  · intro r _
    exact (h26_lattice_majorant J).mul_left _
  · intro r hr
    filter_upwards [eventually_ge_atTop (2*r)] with R hR z hz w hw
    exact h26_zeta_bound r hr z (w:ℂ) hz (hw ▸ hR)

/-- Pointwise summability is a consequence, not an additional hypothesis. -/
theorem h26_zeta_summable (J : PeriodPair) (z : ℂ) :
    Summable (fun w : J.lattice => h25ZetaTerm (w:ℂ) z) :=
  ((h26_zeta_convergence J).hasSum (x := z)).summable

/-- The canonical factor has a cubic zero after subtracting one. -/
theorem h26_sigma_cubic_factor :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧
      ∀ u : ℂ, (1-u)*Complex.exp (u+u^2/2)-1 = u^3*G u := by
  let Q : ℂ → ℂ := fun u => (1-u)*Complex.exp (u+u^2/2)-1
  let g : ℂ → ℂ := fun u => -Complex.exp (u+u^2/2)
  have hQ : AnalyticAt ℂ Q 0 := by
    unfold Q
    fun_prop
  have hg : AnalyticAt ℂ g 0 := by
    unfold g
    fun_prop
  have hzero : Q 0 = 0 := by simp [Q]
  have hder : ∀ u : ℂ, HasDerivAt Q (0*u + u^2*g u) u := by
    intro u
    have ha := (hasDerivAt_const u (1:ℂ)).sub (hasDerivAt_id u)
    have hb := (hasDerivAt_id u).add (((hasDerivAt_id u).pow 2).div_const (2:ℂ))
    have hc := (Complex.hasDerivAt_exp (u+u^2/2)).comp u hb
    have hd := (ha.mul hc).sub_const 1
    apply hd.congr_deriv
    simp only [g, Function.comp_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id_eq]
    ring
  have he : ∀ᶠ u in 𝓝 (0:ℂ), HasDerivAt Q ((0:ℂ)*Q u+u^2*g u) u :=
    Filter.Eventually.of_forall (fun u => by simpa only [zero_mul,zero_add] using hder u)
  obtain ⟨G,hG,_,hEq⟩ := h1_regular_cubic Q (fun _ => 0) g hQ analyticAt_const hg hzero he
  exact ⟨G,hG,hEq⟩

/-- A local cubic bound on the canonical sigma factor. -/
theorem h26_sigma_local_bound :
    ∃ δ M : ℝ, 0 < δ ∧ 0 < M ∧ ∀ u : ℂ, ‖u‖ < δ →
      ‖(1-u)*Complex.exp (u+u^2/2)-1‖ ≤ M*‖u‖^3 := by
  obtain ⟨G,hG,hEq⟩ := h26_sigma_cubic_factor
  have hc := hG.continuousAt
  have he : ∀ᶠ u in 𝓝 (0:ℂ), ‖G u‖ < ‖G 0‖+1 :=
    hc.norm.eventually (gt_mem_nhds (by linarith : ‖G 0‖ < ‖G 0‖+1))
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨δ,‖G 0‖+1,hδ,by positivity,?_⟩
  intro u hu
  have hGu := hball (show u ∈ Metric.ball 0 δ by simpa [Metric.mem_ball,dist_zero_right] using hu)
  rw [hEq u,norm_mul,norm_pow,mul_comm (‖G 0‖+1)]
  exact mul_le_mul_of_nonneg_left hGu.le (pow_nonneg (norm_nonneg u) _)

/-- Distant sigma factors have a uniform summable cubic majorant on each disk. -/
theorem h26_sigma_tail_bound (r : ℝ) (hr : 0 < r) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ z w : ℂ, ‖z‖ < r → B ≤ ‖w‖ →
      ‖h25SigmaFactor w z-1‖ ≤ A*‖w‖ ^ (-3:ℤ) := by
  obtain ⟨δ,M,hδ,hM,hbound⟩ := h26_sigma_local_bound
  refine ⟨M*r^3,r/δ+1,by positivity,by positivity,?_⟩
  intro z w hz hw
  have hp : 0 < ‖w‖ := lt_of_lt_of_le (by positivity : 0 < r/δ+1) hw
  have hwd : r < δ*‖w‖ := by
    have hh := mul_le_mul_of_nonneg_left hw hδ.le
    have hd : δ*(r/δ+1)=r+δ := by field_simp
    rw [hd] at hh
    linarith
  have hu : ‖z/w‖ < δ := by
    rw [norm_div]
    exact (div_lt_iff₀ hp).2 (by linarith)
  have hEq : h25SigmaFactor w z = (1-z/w)*Complex.exp (z/w+(z/w)^2/2) := by
    unfold h25SigmaFactor
    congr 2
    ring
  rw [hEq]
  calc
    _ ≤ M*‖z/w‖^3 := hbound (z/w) hu
    _ ≤ M*r^3*‖w‖^(-3:ℤ) := by
      simp only [norm_div,div_pow,zpow_neg]
      have hz3 : ‖z‖^3 ≤ r^3 := by gcongr
      rw [div_eq_mul_inv,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz3 hM.le)
        (inv_nonneg.mpr (pow_nonneg (norm_nonneg w) _))

/-- All canonical factors, including the neutral factor at the zero lattice
point, are entire. -/
theorem h26_sigma_factor_differentiable (w : ℂ) :
    Differentiable ℂ (h25SigmaFactor w) := by
  unfold h25SigmaFactor
  fun_prop

/-- Only finitely many lattice indices lie in any fixed bounded disk. -/
theorem h26_lattice_eventually_large (J : PeriodPair) (B : ℝ) :
    ∀ᶠ w : J.lattice in Filter.cofinite, B ≤ ‖(w:ℂ)‖ := by
  rw [Filter.eventually_cofinite]
  apply Set.Finite.subset ((isCompact_closedBall (0:J.lattice) B).finite_of_discrete)
  intro w hw
  have h : ‖(w:ℂ)‖ < B := lt_of_not_ge hw
  exact Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using h.le)

/-- The classical sigma product converges locally uniformly on every open disk,
including disks containing its zeros. No logarithm or nonvanishing assumption
is used in this convergence statement. -/
theorem h26_sigma_product_convergence (J : PeriodPair) (r : ℝ) (hr : 0 < r) :
    HasProdLocallyUniformlyOn (fun w : J.lattice => h25SigmaFactor (w:ℂ))
      (fun z => ∏' w : J.lattice, h25SigmaFactor (w:ℂ) z) (Metric.ball 0 r) := by
  obtain ⟨A,B,_,_,hbound⟩ := h26_sigma_tail_bound r hr
  have hsum : Summable (fun w : J.lattice => A*‖(w:ℂ)‖ ^ (-3:ℤ)) :=
    (h26_lattice_majorant J).mul_left _
  have he : ∀ᶠ w : J.lattice in Filter.cofinite, ∀ z ∈ Metric.ball (0:ℂ) r,
      ‖h25SigmaFactor (w:ℂ) z-1‖ ≤ A*‖(w:ℂ)‖ ^ (-3:ℤ) := by
    filter_upwards [h26_lattice_eventually_large J B] with w hw z hz
    exact hbound z (w:ℂ) (by simpa [Metric.mem_ball,dist_zero_right] using hz) hw
  have hc : ∀ w : J.lattice, ContinuousOn (fun z => h25SigmaFactor (w:ℂ) z-1)
      (Metric.ball (0:ℂ) r) := fun w =>
    ((h26_sigma_factor_differentiable (w:ℂ)).continuous.sub continuous_const).continuousOn
  have hh := Summable.hasProdLocallyUniformlyOn_one_add Metric.isOpen_ball hsum he hc
  simpa only [add_comm (1:ℂ), sub_add_cancel] using hh

/-- The product is holomorphic on every disk by the locally uniform limit theorem. -/
theorem h26_sigma_entire (J : PeriodPair) : Differentiable ℂ (h25Sigma J) := by
  intro z
  let r := ‖z‖+1
  have hr : 0 < r := by dsimp [r]; positivity
  have hz : z ∈ Metric.ball (0:ℂ) r := by simp [Metric.mem_ball,dist_zero_right,r]
  have hlim := (hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp
    (h26_sigma_product_convergence J r hr))
  have hf : ∀ᶠ s : Finset J.lattice in atTop,
      DifferentiableOn ℂ (fun x => ∏ w ∈ s, h25SigmaFactor (w:ℂ) x) (Metric.ball 0 r) := by
    apply Filter.Eventually.of_forall
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert w s hw ih =>
      simp only [Finset.prod_insert hw]
      exact (h26_sigma_factor_differentiable (w:ℂ)).differentiableOn.mul ih
  have hd := hlim.differentiableOn hf Metric.isOpen_ball
  exact (differentiableAt_id.mul ((hd z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)))

/-- The zeta series is holomorphic away from its lattice. -/
theorem h26_zeta_differentiable (J : PeriodPair) :
    DifferentiableOn ℂ (h25Zeta J) (↑J.lattice : Set ℂ)ᶜ := by
  have hlim := hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp
    ((h26_zeta_convergence J).hasSumLocallyUniformlyOn (s := (↑J.lattice : Set ℂ)ᶜ))
  have hf : ∀ᶠ s : Finset J.lattice in atTop,
      DifferentiableOn ℂ (fun x => ∑ w ∈ s, h25ZetaTerm (w:ℂ) x) (↑J.lattice : Set ℂ)ᶜ := by
    apply Filter.Eventually.of_forall
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert w s hw ih =>
      simp only [Finset.sum_insert hw]
      apply DifferentiableOn.add _ ih
      intro z hz
      have hn : z ≠ (w:ℂ) := by
        intro h
        apply hz
        rw [h]
        exact w.property
      exact (h25_zeta_term_deriv (w:ℂ) z hn).differentiableAt.differentiableWithinAt
  exact hlim.differentiableOn hf J.isClosed_lattice.isOpen_compl

end LemScalar

#print axioms LemScalar.h26_lattice_majorant
#print axioms LemScalar.h26_zeta_bound
#print axioms LemScalar.h26_zeta_convergence
#print axioms LemScalar.h26_zeta_summable
#print axioms LemScalar.h26_sigma_cubic_factor
#print axioms LemScalar.h26_sigma_local_bound
#print axioms LemScalar.h26_sigma_tail_bound
#print axioms LemScalar.h26_sigma_factor_differentiable
#print axioms LemScalar.h26_lattice_eventually_large
#print axioms LemScalar.h26_sigma_product_convergence
#print axioms LemScalar.h26_sigma_entire
#print axioms LemScalar.h26_zeta_differentiable

namespace LemScalar
open Complex Filter Topology

/-- Termwise differentiation of the convergent zeta series gives the classical wp. -/
theorem h26_zeta_deriv (J : PeriodPair) (z : ℂ) (hz : z ∉ J.lattice) :
    HasDerivAt (h25Zeta J) (-J.weierstrassP z) z := by
  classical
  let U : Set ℂ := (↑J.lattice : Set ℂ)ᶜ
  have hU : IsOpen U := J.isClosed_lattice.isOpen_compl
  have hzU : z ∈ U := hz
  let F := fun (s : Finset J.lattice) (x : ℂ) => ∑ w ∈ s, h25ZetaTerm (w:ℂ) x
  have hF (s : Finset J.lattice) (x : ℂ) (hx : x ∈ U) :
      HasDerivAt (F s) (∑ w ∈ s, -(1/(x-(w:ℂ))^2-1/(w:ℂ)^2)) x := by
    apply HasDerivAt.fun_sum
    intro w _
    apply h25_zeta_term_deriv
    intro h
    apply hx
    rw [h]
    exact w.property
  have hlim : TendstoLocallyUniformlyOn F (h25Zeta J) atTop U :=
    hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp
      ((h26_zeta_convergence J).hasSumLocallyUniformlyOn (s := U))
  have hd : ∀ᶠ s in (atTop : Filter (Finset J.lattice)), DifferentiableOn ℂ (F s) U :=
    Filter.Eventually.of_forall (fun s x hx => (hF s x hx).differentiableAt.differentiableWithinAt)
  have hlimD := (hlim.deriv hd hU).tendsto_at hzU
  have hp := (J.hasSum_weierstrassP z).neg
  have hp' : Tendsto (fun s : Finset J.lattice => deriv (F s) z) atTop (𝓝 (-J.weierstrassP z)) := by
    have hh : Tendsto (fun s : Finset J.lattice => ∑ w ∈ s, -(1/(z-(w:ℂ))^2-1/(w:ℂ)^2)) atTop (𝓝 (-J.weierstrassP z)) := by
      change Tendsto (fun s : Finset J.lattice => ∑ w ∈ s, -(1/(z-(w:ℂ))^2-1/(w:ℂ)^2)) atTop (𝓝 (-J.weierstrassP z)) at hp
      exact hp
    exact hh.congr' (Filter.Eventually.of_forall (fun s => (hF s z hzU).deriv.symm))
  have hEq : deriv (h25Zeta J) z = -J.weierstrassP z := tendsto_nhds_unique hlimD hp'
  have hda := (h26_zeta_differentiable J z hz).differentiableAt (hU.mem_nhds hzU)
  simpa only [hEq] using hda.hasDerivAt

end LemScalar
#print axioms LemScalar.h26_zeta_deriv
