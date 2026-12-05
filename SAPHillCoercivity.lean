module
public import SAPHillGap
@[expose] public section
open Set Filter MeasureTheory
open scoped Topology MeasureTheory
namespace SAP

/-! S019: unconditional real core coercivity classification, and its
connection with the covariance obstruction. This is not yet the spectrum
of a closed self-adjoint complex Hilbert-space operator. -/

theorem hill_core_coercive_iff_gap {q : ℝ → ℝ} {E L : ℝ}
    (F : HillFrame q E) (hq : Continuous q) (hp : Function.Periodic q L)
    (hL : 0<L) : HillCoreCoercive q E ↔ 4<(F.y L+F.r L)^2 := by
  constructor
  · intro hc
    by_contra! h
    exact hill_core_band_not_coercive hL hq ((hill_bloch_band_iff F hp).2 h) hc
  · exact hill_gap_core_coercive F hq hp hL

theorem hill_core_noncoercive_iff_band {q : ℝ → ℝ} {E L : ℝ}
    (F : HillFrame q E) (hq : Continuous q) (hp : Function.Periodic q L)
    (hL : 0<L) : ¬ HillCoreCoercive q E ↔ HillBlochBand q L E := by
  rw [hill_core_coercive_iff_gap F hq hp hL,hill_bloch_band_iff F hp,not_lt]

theorem hill_covariance_forces_noncoercive_halfline (q : ℝ → ℝ) (L : ℝ) (hL : 0<L)
    (hq : Continuous q) (hp : Function.Periodic q L)
    (hcov : ∀ᵐ E ∂(volume : Measure ℝ), 0<E →
      ∃ u v w, QuantumCovariance ((hillPeriodicFrame q E L hL.ne' hq hp).y L)
        ((hillPeriodicFrame q E L hL.ne' hq hp).z L) ((hillPeriodicFrame q E L hL.ne' hq hp).p L)
        ((hillPeriodicFrame q E L hL.ne' hq hp).r L) u v w) :
    ∀ E, 0≤E → ¬ HillCoreCoercive q E := by
  intro E hE
  exact hill_core_band_not_coercive hL hq
    (hill_covariance_forces_bloch_halfline q L hL.ne' hq hp hcov E hE)

end SAP
#print axioms SAP.hill_core_coercive_iff_gap
#print axioms SAP.hill_core_noncoercive_iff_band
#print axioms SAP.hill_covariance_forces_noncoercive_halfline
