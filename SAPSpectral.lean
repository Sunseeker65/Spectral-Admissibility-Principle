module

public import SAPCovariance

@[expose] public section

open Filter MeasureTheory
open scoped Topology MeasureTheory
namespace SAP

/-! S004: explicit elliptic covariance, continuity, quantitative Jordan-edge
escape, and a Lebesgue-a.e. energy-density bridge. All statements concern
mode covariances; the CCR distribution and Hill operator realization are open. -/

noncomputable def spectralDelta (a d : ℝ) : ℝ := 1-((a+d)/2)^2

noncomputable def spectralU (a b d : ℝ) : ℝ :=
  |b|/(2*Real.sqrt (spectralDelta a d))

noncomputable def spectralW (a c d : ℝ) : ℝ :=
  |c|/(2*Real.sqrt (spectralDelta a d))

noncomputable def spectralV (a b d : ℝ) : ℝ :=
  (d-a)*spectralU a b d/(2*b)

theorem spectral_delta_pos {a d : ℝ} (h : (a+d)^2<4) :
    0<spectralDelta a d := by
  unfold spectralDelta
  nlinarith

theorem spectral_b_ne {a b c d : ℝ} (hd : a*d-b*c=1)
    (ht : (a+d)^2<4) : b≠0 := by
  exact elliptic_offdiag_ne (a:=a) (b:=c) (c:=b) (d:=d) (by linear_combination hd) ht

/-- The positive square root selects the physical sign without a branch choice. -/
theorem spectral_positive_root {x y δ : ℝ} (hx : 0<x) (hδ : 0<δ)
    (h : y^2=4*x^2*δ) : x=|y|/(2*Real.sqrt δ) := by
  have hs : 0<Real.sqrt δ := Real.sqrt_pos.2 hδ
  have hs2 := Real.sq_sqrt hδ.le
  have hy2 : |y|^2=y^2 := sq_abs y
  have he : (2*x*Real.sqrt δ-|y|)*(2*x*Real.sqrt δ+|y|)=0 := by
    linear_combination 4*x^2*hs2-h-hy2
  have hplus : 0<2*x*Real.sqrt δ+|y| := by positivity
  have hz := (mul_eq_zero.mp he).resolve_right (ne_of_gt hplus)
  apply (eq_div_iff (ne_of_gt (show 0<2*Real.sqrt δ by positivity))).2
  linear_combination hz

theorem spectral_covariance_formula {a b c d u v w : ℝ}
    (hd : a*d-b*c=1) (ht : (a+d)^2<4) (hp : PositiveForm u v w)
    (hi : InvariantForm a c b d u v w) (hn : u*w-v^2=1/4) :
    u=spectralU a b d ∧ v=spectralV a b d ∧ w=spectralW a c d := by
  have hδ := spectral_delta_pos ht
  have hu : u=spectralU a b d := spectral_positive_root hp.1 hδ
    (pure_covariance_edge_identity hd hi hn)
  have hw : w=spectralW a c d := spectral_positive_root (positive_second hp) hδ
    (pure_covariance_edge_identity_second hd hi hn)
  have hdt : a*d-c*b=1 := by linear_combination hd
  obtain ⟨h1,_,_⟩ := invariant_intertwining hdt hi
  refine ⟨hu,?_,hw⟩
  unfold spectralV
  rw [← hu]
  apply (eq_div_iff (mul_ne_zero (by norm_num) (spectral_b_ne hd ht))).2
  linear_combination h1

/-- Existence is constructive: the explicit formula is itself the pure covariance. -/
theorem spectral_formula_pure {a b c d : ℝ} (hd : a*d-b*c=1)
    (ht : (a+d)^2<4) :
    PositiveForm (spectralU a b d) (spectralV a b d) (spectralW a c d) ∧
    InvariantForm a c b d (spectralU a b d) (spectralV a b d) (spectralW a c d) ∧
    spectralU a b d*spectralW a c d-(spectralV a b d)^2=1/4 := by
  obtain ⟨u,v,w,hp,hi,hn⟩ := (pure_covariance_admissible_iff a b c d hd).mpr (Or.inl ht)
  obtain ⟨hu,hv,hw⟩ := spectral_covariance_formula hd ht hp hi hn
  rw [← hu,← hv,← hw]
  exact ⟨hp,hi,hn⟩

theorem spectral_formula_all_covariances {a b c d u v w : ℝ}
    (hd : a*d-b*c=1) (ht : (a+d)^2<4) :
    QuantumCovariance a b c d u v w ↔ ∃ r : ℝ, 1≤r ∧
      u=r*spectralU a b d ∧ v=r*spectralV a b d ∧ w=r*spectralW a c d := by
  obtain ⟨hp,hi,hn⟩ := spectral_formula_pure hd ht
  exact elliptic_covariance_ray hd ht hp hi hn

theorem spectral_delta_continuous (a d : ℝ → ℝ) (ha : Continuous a) (hd : Continuous d) :
    Continuous (fun E => spectralDelta (a E) (d E)) := by
  unfold spectralDelta
  fun_prop

theorem spectral_U_continuousOn (a b d : ℝ → ℝ) (ha : Continuous a)
    (hb : Continuous b) (hd : Continuous d) :
    ContinuousOn (fun E => spectralU (a E) (b E) (d E)) {E | (a E+d E)^2<4} := by
  unfold spectralU
  apply ContinuousOn.div
  · exact hb.abs.continuousOn
  · exact (continuous_const.mul ((spectral_delta_continuous a d ha hd).sqrt)).continuousOn
  · intro E hE
    exact ne_of_gt (mul_pos (by norm_num) (Real.sqrt_pos.2 (spectral_delta_pos hE)))

theorem spectral_W_continuousOn (a c d : ℝ → ℝ) (ha : Continuous a)
    (hc : Continuous c) (hd : Continuous d) :
    ContinuousOn (fun E => spectralW (a E) (c E) (d E)) {E | (a E+d E)^2<4} :=
  spectral_U_continuousOn a c d ha hc hd

theorem spectral_V_continuousOn (a b c d : ℝ → ℝ) (ha : Continuous a)
    (hb : Continuous b) (hd : Continuous d) (hdet : ∀ E, a E*d E-b E*c E=1) :
    ContinuousOn (fun E => spectralV (a E) (b E) (d E)) {E | (a E+d E)^2<4} := by
  unfold spectralV
  apply ContinuousOn.div
  · exact (hd.sub ha).continuousOn.mul (spectral_U_continuousOn a b d ha hb hd)
  · exact (continuous_const.mul hb).continuousOn
  · intro E hE
    exact mul_ne_zero (by norm_num) (spectral_b_ne (hdet E) hE)

/-- A non-scalar trace-edge matrix has at least one nonzero shear entry. -/
theorem spectral_edge_shear {a b c d : ℝ} (hd : a*d-b*c=1) (ht : (a+d)^2=4)
    (hn : ¬(a=1 ∧ b=0 ∧ c=0 ∧ d=1))
    (hm : ¬(a=-1 ∧ b=0 ∧ c=0 ∧ d=-1)) : b≠0 ∨ c≠0 := by
  by_contra! h
  obtain ⟨hb,hc⟩ := h
  have he : (a-d)^2=0 := by nlinarith [hd,ht,show b*c=0 by simp [hb]]
  have had : a=d := by
    have hz := (mul_eq_zero.mp (show (a-d)*(a-d)=0 by nlinarith [he]))
    rcases hz with hz | hz
    · linarith
    · linarith
  have hz : (a-1)*(a+1)=0 := by rw [← had,hb] at hd; nlinarith
  rcases mul_eq_zero.mp hz with h | h
  · exact hn ⟨by linarith,hb,hc,by linarith⟩
  · exact hm ⟨by linarith,hb,hc,by linarith⟩

/-- A continuous nonzero shear at a trace edge forces the quantitative escape
    inequality in an entire neighborhood, not just along a selected sequence. -/
theorem spectral_edge_neighborhood (a d s : ℝ → ℝ) (ha : Continuous a)
    (hd : Continuous d) (hs : Continuous s) (E₀ R : ℝ)
    (ht : (a E₀+d E₀)^2=4) (hn : s E₀≠0) :
    ∀ᶠ E in nhds E₀, 4*R^2*spectralDelta (a E) (d E)<(s E)^2 := by
  let f : ℝ → ℝ := fun E => (s E)^2-4*R^2*spectralDelta (a E) (d E)
  have hf : Continuous f := (hs.pow 2).sub (continuous_const.mul (spectral_delta_continuous a d ha hd))
  have hδ : spectralDelta (a E₀) (d E₀)=0 := by unfold spectralDelta; nlinarith
  have hpos : 0<f E₀ := by dsimp [f]; rw [hδ]; nlinarith [sq_pos_of_ne_zero hn]
  have hopen : IsOpen {E : ℝ | 0<f E} := isOpen_lt continuous_const hf
  filter_upwards [hopen.mem_nhds hpos] with E hE
  change 0<f E at hE
  dsimp [f] at hE
  linarith

/-- Every pure elliptic covariance escapes bounded sets near a genuine Jordan
    edge. The conclusion is conditional on approach from elliptic energies. -/
theorem spectral_jordan_escape (a b c d : ℝ → ℝ) (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) (hd : Continuous d)
    (hdet : ∀ E, a E*d E-b E*c E=1) (E₀ R : ℝ)
    (ht : (a E₀+d E₀)^2=4) (hs : b E₀≠0 ∨ c E₀≠0) :
    ∀ᶠ E in nhds E₀, (a E+d E)^2<4 →
      R<spectralU (a E) (b E) (d E) ∨ R<spectralW (a E) (c E) (d E) := by
  have hnear : ∀ᶠ E in nhds E₀,
      4*R^2*spectralDelta (a E) (d E)<(b E)^2 ∨
      4*R^2*spectralDelta (a E) (d E)<(c E)^2 := by
    rcases hs with h | h
    · filter_upwards [spectral_edge_neighborhood a d b ha hd hb E₀ R ht h] with E hE
      exact Or.inl hE
    · filter_upwards [spectral_edge_neighborhood a d c ha hd hc E₀ R ht h] with E hE
      exact Or.inr hE
  filter_upwards [hnear] with E hE hEll
  obtain ⟨hp,hi,hn⟩ := spectral_formula_pure (hdet E) hEll
  exact pure_covariance_edge_escape (hdet E) hEll hp hi hn hE

/-- The positive trace-gap set is open. This is the bridge from a.e. mode
    admissibility to a pointwise trace bound on a physical energy interval. -/
theorem spectral_hyperbolic_open (a d : ℝ → ℝ) (ha : Continuous a) (hd : Continuous d) :
    IsOpen {E | 4<(a E+d E)^2} :=
  isOpen_lt continuous_const ((ha.add hd).pow 2)

/-- Abstract full-support bridge: a measure assigning positive mass to every
    nonempty open subset of the physical domain cannot ignore a hyperbolic gap.
    The a.e. covariance assumption is explicit; no field-state extraction yet. -/
theorem spectral_ae_trace_bound (a b c d : ℝ → ℝ) (ha : Continuous a)
    (hd : Continuous d) (hdet : ∀ E, a E*d E-b E*c E=1)
    (μ : MeasureTheory.Measure ℝ) (D : Set ℝ) (hD : IsOpen D)
    (hfull : ∀ U : Set ℝ, IsOpen U → U.Nonempty → U ⊆ D → μ U ≠ 0)
    (hcov : ∀ᵐ E ∂μ, E ∈ D → ∃ u v w, QuantumCovariance (a E) (b E) (c E) (d E) u v w) :
    ∀ E ∈ D, (a E+d E)^2≤4 := by
  intro E hE
  by_contra! hgap
  let U : Set ℝ := D ∩ {x | 4<(a x+d x)^2}
  have hU : IsOpen U := hD.inter (spectral_hyperbolic_open a d ha hd)
  have hNE : U.Nonempty := ⟨E,hE,hgap⟩
  have hsub : U ⊆ {x | ¬(x ∈ D → ∃ u v w, QuantumCovariance (a x) (b x) (c x) (d x) u v w)} := by
    intro x hx h
    have hq := h hx.1
    have he := (uncertainty_covariance_admissible_iff (a x) (b x) (c x) (d x) (hdet x)).mp hq
    have hg : 4<(a x+d x)^2 := hx.2
    rcases he with he | ⟨h1,_,_,h2⟩ | ⟨h1,_,_,h2⟩
    · linarith
    · rw [h1,h2] at hg; norm_num at hg
    · rw [h1,h2] at hg; norm_num at hg
  have hz := MeasureTheory.ae_iff.mp hcov
  have hzero : μ U = 0 := le_antisymm ((measure_mono hsub).trans_eq hz) bot_le
  exact hfull U hU hNE (fun _ hx => hx.1) hzero

/-- Lebesgue measure has full support on the real energy axis. -/
theorem spectral_volume_open_nonzero (U : Set ℝ) (hU : IsOpen U) (hN : U.Nonempty) :
    (volume : Measure ℝ) U ≠ 0 := by
  obtain ⟨x,hx⟩ := hN
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hU x hx
  have hsub : Set.Ioo (x-ε) (x+ε) ⊆ U := by
    intro y hy
    apply hball
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor
    · linarith [hy.1]
    · linarith [hy.2]
  have hp : 0 < (volume : Measure ℝ) (Set.Ioo (x-ε) (x+ε)) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  exact ne_of_gt (lt_of_lt_of_le hp (measure_mono hsub))

/-- The physical half-line admits no positive-energy open hyperbolic gap
    if admissible covariances exist Lebesgue-almost everywhere there. -/
theorem spectral_positive_energy_ae (a b c d : ℝ → ℝ) (ha : Continuous a)
    (hd : Continuous d) (hdet : ∀ E, a E*d E-b E*c E=1)
    (hcov : ∀ᵐ E ∂(volume : Measure ℝ), 0<E →
      ∃ u v w, QuantumCovariance (a E) (b E) (c E) (d E) u v w) :
    ∀ E, 0<E → (a E+d E)^2≤4 := by
  exact spectral_ae_trace_bound a b c d ha hd hdet volume (Set.Ioi 0)
    isOpen_Ioi (fun U hU hN _ => spectral_volume_open_nonzero U hU hN) hcov

/-- Continuity extends the trace bound to zero energy, without asserting
    that the individual zero mode has an admissible covariance. -/
theorem spectral_nonnegative_energy_bound (a d : ℝ → ℝ) (ha : Continuous a)
    (hd : Continuous d) (h : ∀ E, 0<E → (a E+d E)^2≤4) :
    ∀ E, 0≤E → (a E+d E)^2≤4 := by
  intro E hE
  by_contra! hg
  have hopen := spectral_hyperbolic_open a d ha hd
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hopen E hg
  have hmem : E+ε/2 ∈ Metric.ball E ε := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor
    · linarith
    · linarith
  have hbad : 4<(a (E+ε/2)+d (E+ε/2))^2 := hball hmem
  have hgood := h (E+ε/2) (by linarith)
  linarith

end SAP

#print axioms SAP.spectral_delta_pos
#print axioms SAP.spectral_b_ne
#print axioms SAP.spectral_positive_root
#print axioms SAP.spectral_covariance_formula
#print axioms SAP.spectral_formula_pure
#print axioms SAP.spectral_formula_all_covariances
#print axioms SAP.spectral_delta_continuous
#print axioms SAP.spectral_U_continuousOn
#print axioms SAP.spectral_W_continuousOn
#print axioms SAP.spectral_V_continuousOn
#print axioms SAP.spectral_edge_shear
#print axioms SAP.spectral_edge_neighborhood
#print axioms SAP.spectral_jordan_escape
#print axioms SAP.spectral_hyperbolic_open
#print axioms SAP.spectral_ae_trace_bound
#print axioms SAP.spectral_volume_open_nonzero
#print axioms SAP.spectral_positive_energy_ae
#print axioms SAP.spectral_nonnegative_energy_bound
