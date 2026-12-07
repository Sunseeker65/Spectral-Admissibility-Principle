module
public import SAPHillIntegrability
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Topology.Algebra.Order.Polynomial
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.MeasurableSpace.Prod
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.MeasureTheory.Function.SimpleFuncDense
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Finset.Sort
@[expose] public section
open Set Filter MeasureTheory
open scoped Topology MeasureTheory Polynomial NNReal
namespace SAP

/-! S035: the Hermitian adjoint graph in complex coordinates. -/
theorem hill_complex_coordinate_adjoint {q : ℝ → ℝ} {L : ℝ}
    (hq : Continuous q) (hp : Function.Periodic q L) (hL : 0<L)
    (x y : HillL2 × HillL2) :
    HillComplexGraphPair hq x y ↔
      ∀ u v, HillComplexGraphPair hq u v → hillComplexInner u y=hillComplexInner v x := by
  constructor
  · intro h u v hg
    exact hill_complex_hermitian_symmetry hq hg h
  · intro h
    have ha := hill_l2_closed_selfadjoint hq hp hL
    have he := LinearPMap.isSelfAdjoint_def.mp ha
    have hg : (hillL2ClosedGraph q hq).adjoint=hillL2ClosedGraph q hq := by
      rw [← hill_l2_closed_map_graph q hq,
        ← LinearPMap.adjoint_graph_eq_graph_adjoint (hill_l2_closed_domain_dense q hq)]
      exact congrArg LinearPMap.graph he
    have hz : (0,0) ∈ hillL2ClosedGraph q hq := (hillL2ClosedGraph q hq).zero_mem
    constructor
    · rw [← hg]
      apply (Submodule.mem_adjoint_iff (hillL2ClosedGraph q hq) (x.1,y.1)).2
      intro a b hab
      have hr := congrArg Complex.re (h (a,0) (b,0) ⟨hab,hz⟩)
      change inner ℝ a y.1+inner ℝ (0:HillL2) y.2=inner ℝ b x.1+inner ℝ (0:HillL2) x.2 at hr
      simp at hr
      exact sub_eq_zero.mpr hr.symm
    · rw [← hg]
      apply (Submodule.mem_adjoint_iff (hillL2ClosedGraph q hq) (x.2,y.2)).2
      intro a b hab
      have hr := congrArg Complex.re (h (0,a) (0,b) ⟨hz,hab⟩)
      change inner ℝ (0:HillL2) y.1+inner ℝ a y.2=inner ℝ (0:HillL2) x.1+inner ℝ b x.2 at hr
      simp at hr
      exact sub_eq_zero.mpr hr.symm

/-! S036: bounded real resolvents in the complex coordinate realization. -/
noncomputable def HillCoordinateResolvent {q : ℝ → ℝ} (hq : Continuous q) (E : ℝ) : Prop :=
  ∃ B : (HillL2 × HillL2) →L[ℝ] (HillL2 × HillL2),
    (∀ f, HillComplexGraphPair hq (B f) (f+E • B f)) ∧
    (∀ x y, HillComplexGraphPair hq x y → B (y-E • x)=x)

theorem hill_coordinate_resolvent_iff {q : ℝ → ℝ} (hq : Continuous q) (E : ℝ) :
    HillCoordinateResolvent hq E ↔ HillRealResolvent hq E := by
  constructor
  · rintro ⟨B,hB,hI⟩
    let J : HillL2 →L[ℝ] (HillL2 × HillL2) := (ContinuousLinearMap.id ℝ HillL2).prod 0
    let C := (ContinuousLinearMap.fst ℝ HillL2 HillL2).comp (B.comp J)
    refine ⟨C,?_,?_⟩
    · intro f
      exact (hB (f,0)).1
    · intro p hp
      have hz : (0,0) ∈ hillL2ClosedGraph q hq := (hillL2ClosedGraph q hq).zero_mem
      have hh := congrArg Prod.fst (hI (p.1,0) (p.2,0) ⟨hp,hz⟩)
      change (B (p.2-E • p.1,0-E • (0:HillL2))).1=p.1 at hh
      simp only [smul_zero,sub_zero] at hh
      exact hh
  · rintro ⟨B,hB,hI⟩
    let C := (B.comp (ContinuousLinearMap.fst ℝ HillL2 HillL2)).prod
      (B.comp (ContinuousLinearMap.snd ℝ HillL2 HillL2))
    refine ⟨C,?_,?_⟩
    · intro f
      exact ⟨hB f.1,hB f.2⟩
    · intro x y h
      exact Prod.ext (hI (x.1,y.1) h.1) (hI (x.2,y.2) h.2)

theorem hill_coordinate_spectrum_real_slice {q : ℝ → ℝ} {L E : ℝ}
    (hq : Continuous q) (hp : Function.Periodic q L) (hL : 0<L) (F : HillFrame q E) :
    (¬ HillCoordinateResolvent hq E) ↔ (F.y L+F.r L)^2≤4 := by
  rw [hill_coordinate_resolvent_iff, hill_real_resolvent_iff_gap F hq hp hL,not_lt]

/-! S037: exact cancellation in the elliptic covariance at scalar resonances.
The mixed Gram entries are continuous in the second energy; no derivative
of the square root at the vanishing discriminant is required. -/
theorem hill_scaled_covariance_discriminant {a b c d h X Y Z : ℝ}
    (hd : a*d-b*c=1) (hb : b=h*Z) (hc : c= -h*X) (hy : d-a= -2*h*Y) :
    spectralDelta a d=h^2*(X*Z-Y^2) := by
  unfold spectralDelta
  linear_combination -hd - c*hb - h*Z*hc - (d-a-2*h*Y)/4*hy

theorem hill_scaled_covariance_exact {a b c d h X Y Z : ℝ}
    (hd : a*d-b*c=1) (hb : b=h*Z) (hc : c= -h*X) (hy : d-a= -2*h*Y)
    (hh : h≠0) (hx : 0<X) (hz : 0<Z) (hg : 0<X*Z-Y^2) :
    (spectralU a b d,spectralV a b d,spectralW a c d)=hillResonantCovariance X Y Z := by
  have hs := Real.sqrt_pos.2 hg
  have hh' := abs_pos.mpr hh
  have hsqr : Real.sqrt (spectralDelta a d)=|h| * Real.sqrt (X*Z-Y^2) := by
    rw [hill_scaled_covariance_discriminant hd hb hc hy,Real.sqrt_mul (sq_nonneg h),Real.sqrt_sq_eq_abs]
  have hu : spectralU a b d=Z/(2*Real.sqrt (X*Z-Y^2)) := by
    unfold spectralU
    rw [hb,abs_mul,abs_of_pos hz,hsqr]
    field_simp [hh'.ne',hs.ne']
  have hw : spectralW a c d=X/(2*Real.sqrt (X*Z-Y^2)) := by
    unfold spectralW
    rw [hc,abs_mul,abs_neg,abs_of_pos hx,hsqr]
    field_simp [hh'.ne',hs.ne']
  have hv : spectralV a b d= -Y/(2*Real.sqrt (X*Z-Y^2)) := by
    unfold spectralV
    rw [hy,hu,hb]
    field_simp [hh,hz.ne',hs.ne']
  unfold hillResonantCovariance
  rw [hu,hv,hw]

noncomputable def hillMixedX {q : ℝ → ℝ} {E B : ℝ} (F : HillFrame q E) (G : HillFrame q B) (L : ℝ) : ℝ :=
  ∫ t in 0..L,F.y t*G.y t
noncomputable def hillMixedY {q : ℝ → ℝ} {E B : ℝ} (F : HillFrame q E) (G : HillFrame q B) (L : ℝ) : ℝ :=
  ((∫ t in 0..L,F.y t*G.z t)+(∫ t in 0..L,F.z t*G.y t))/2
noncomputable def hillMixedZ {q : ℝ → ℝ} {E B : ℝ} (F : HillFrame q E) (G : HillFrame q B) (L : ℝ) : ℝ :=
  ∫ t in 0..L,F.z t*G.z t

theorem hill_mixed_covariance_diagonal {q : ℝ → ℝ} {E L : ℝ} (F : HillFrame q E) :
    hillMixedX F F L=hillGramX F L ∧ hillMixedY F F L=hillGramY F L ∧ hillMixedZ F F L=hillGramZ F L := by
  unfold hillMixedX hillMixedY hillMixedZ hillGramX hillGramY hillGramZ
  have h : (∫ t in 0..L,F.z t*F.y t) = ∫ t in 0..L,F.y t*F.z t := by
    apply intervalIntegral.integral_congr
    intro t _
    ring
  rw [h]
  simp [pow_two]

theorem hill_mixed_covariance_continuous {q : ℝ → ℝ} {E L : ℝ}
    (F : HillFrame q E) (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) :
    Continuous (fun B => hillMixedX F (hillEnergyFrame q L hL hq hp B) L) ∧
    Continuous (fun B => hillMixedY F (hillEnergyFrame q L hL hq hp B) L) ∧
    Continuous (fun B => hillMixedZ F (hillEnergyFrame q L hL hq hp B) L) := by
  obtain ⟨hy,hz⟩ := hill_frame_positions_continuous F
  obtain ⟨hy',_,hz',_⟩ := hill_periodic_family_joint q L hL.ne' hq hp
  have hyj : Continuous (Function.uncurry (fun B t => (hillEnergyFrame q L hL hq hp B).y t)) := hy'
  have hzj : Continuous (Function.uncurry (fun B t => (hillEnergyFrame q L hL hq hp B).z t)) := hz'
  exact ⟨hill_mixed_integral_continuous hy hyj L,
    ((hill_mixed_integral_continuous hy hzj L).add (hill_mixed_integral_continuous hz hyj L)).div_const 2,
    hill_mixed_integral_continuous hz hzj L⟩

theorem hill_scalar_resonance_covariance_limit {q : ℝ → ℝ} {E L s : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) (hs : s^2=1)
    (ha : (hillEnergyFrame q L hL hq hp E).y L=s)
    (hb : (hillEnergyFrame q L hL hq hp E).z L=0)
    (hc : (hillEnergyFrame q L hL hq hp E).p L=0)
    (hd : (hillEnergyFrame q L hL hq hp E).r L=s) :
    let F := hillEnergyFrame q L hL hq hp E
    Tendsto (fun B => let G := hillEnergyFrame q L hL hq hp B
      (spectralU (G.y L) (G.z L) (G.r L),spectralV (G.y L) (G.z L) (G.r L),
       spectralW (G.y L) (G.p L) (G.r L))) (𝓝[≠] E)
      (𝓝 (hillResonantCovariance (hillGramX F L) (hillGramY F L) (hillGramZ F L))) := by
  let F := hillEnergyFrame q L hL hq hp E
  let G := hillEnergyFrame q L hL hq hp
  let X := fun B => hillMixedX F (G B) L
  let Y := fun B => hillMixedY F (G B) L
  let Z := fun B => hillMixedZ F (G B) L
  obtain ⟨hX,hY,hZ⟩ := hill_mixed_covariance_continuous F hL hq hp
  obtain ⟨hx,hy,hz⟩ := hill_mixed_covariance_diagonal (L:=L) F
  have hx' : X E=hillGramX F L := hx
  have hy' : Y E=hillGramY F L := hy
  have hz' : Z E=hillGramZ F L := hz
  obtain ⟨hpX,hpD⟩ := hill_gram_positive F hL
  have h0X : 0<X E := by rw [hx']; exact hpX
  have h0D : 0<X E*Z E-Y E^2 := by rw [hx',hy',hz']; exact hpD
  have h0Z : 0<Z E := by
    have h : 0<X E*Z E := by nlinarith [sq_nonneg (Y E)]
    exact pos_of_mul_pos_right h h0X.le
  have hD : Continuous (fun B => X B*Z B-Y B^2) := (hX.mul hZ).sub (hY.pow 2)
  have hxpos : ∀ᶠ B in 𝓝 E, 0<X B := hX.continuousAt (Ioi_mem_nhds h0X)
  have hzpos : ∀ᶠ B in 𝓝 E, 0<Z B := hZ.continuousAt (Ioi_mem_nhds h0Z)
  have hdpos : ∀ᶠ B in 𝓝 E, 0<X B*Z B-Y B^2 := hD.continuousAt (Ioi_mem_nhds h0D)
  have hsqrt : Continuous (fun B => 2*Real.sqrt (X B*Z B-Y B^2)) := continuous_const.mul hD.sqrt
  have hn : 2*Real.sqrt (X E*Z E-Y E^2)≠0 :=
    mul_ne_zero (by norm_num) (Real.sqrt_pos.2 h0D).ne'
  have hcont : ContinuousAt (fun B => hillResonantCovariance (X B) (Y B) (Z B)) E := by
    unfold hillResonantCovariance
    exact (hZ.continuousAt.div hsqrt.continuousAt hn).prodMk
      ((hY.neg.continuousAt.div hsqrt.continuousAt hn).prodMk (hX.continuousAt.div hsqrt.continuousAt hn))
  have ht : Tendsto (fun B => hillResonantCovariance (X B) (Y B) (Z B)) (𝓝[≠] E)
    (𝓝 (hillResonantCovariance (X E) (Y E) (Z E))) := hcont.tendsto.mono_left nhdsWithin_le_nhds
  rw [hx',hy',hz'] at ht
  apply ht.congr'
  filter_upwards [hxpos.filter_mono nhdsWithin_le_nhds,hzpos.filter_mono nhdsWithin_le_nhds,
    hdpos.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with B hxb hzb hdb hne
  have hne' : B≠E := hne
  obtain ⟨h1,h2,h3,h4⟩ := hill_scalar_edge_transfer F (G B) ha hb hc hd
  have hb' : (G B).z L=(s*(B-E))*Z B := by
    change s*(G B).z L=(B-E)*Z B at h3
    linear_combination s*h3-(G B).z L*hs
  have hc' : (G B).p L= -(s*(B-E))*X B := by
    change s*(G B).p L= -(B-E)*X B at h2
    linear_combination s*h2-(G B).p L*hs
  have hy' : (G B).r L-(G B).y L= -2*(s*(B-E))*Y B := by
    dsimp [Y,hillMixedY]
    linear_combination s*(h4-h1)-((G B).r L-(G B).y L)*hs
  exact (hill_scaled_covariance_exact (hill_frame_det (G B) L) hb' hc' hy'
    (mul_ne_zero (by intro h; rw [h] at hs; norm_num at hs) (sub_ne_zero.mpr hne')) hxb hzb hdb).symm

/-! S038: bounded gaps are finite, as actual endpoint pairs. -/
def HillBoundedGap (S : Set ℝ) (p : ℝ × ℝ) : Prop :=
  p.1<p.2 ∧ p.1∈S ∧ p.2∈S ∧ ∀ x∈Ioo p.1 p.2, x∉S

theorem hill_gap_endpoint_trace {D : ℝ → ℝ} (hD : Continuous D) {a b : ℝ}
    (hg : HillBoundedGap {E | D E^2≤4} (a,b)) : D a^2=4 ∧ D b^2=4 := by
  obtain ⟨hab,ha,hb,hgap⟩ := hg
  change a<b at hab
  change D a^2≤4 at ha
  change D b^2≤4 at hb
  have haux (x y : ℝ) (hxy : x<y) (hx : D x^2≤4)
      (hgap' : ∀ z∈Ioo x y, 4<D z^2) : D x^2=4 := by
    by_contra hn
    have hlt : D x^2<4 := lt_of_le_of_ne hx hn
    have hmem : {z | D z^2<4} ∈ 𝓝 x := (hD.pow 2).continuousAt (Iio_mem_nhds hlt)
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hmem
    let z := x+min (r/2) ((y-x)/2)
    have hz : z∈Ioo x y := by
      constructor
      · dsimp [z]; linarith [lt_min (show 0<r/2 by linarith) (show 0<(y-x)/2 by linarith)]
      · dsimp [z]; linarith [min_le_right (r/2) ((y-x)/2)]
    have hball : z∈Metric.ball x r := by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hz.1)]
      dsimp [z]; linarith [min_le_left (r/2) ((y-x)/2)]
    exact (not_lt_of_ge (le_of_lt (hgap' z hz))) (hs hball)
  have hleft : D a^2=4 := haux a b hab ha (fun z hz => lt_of_not_ge (hgap z hz))
  have hright : D b^2=4 := by
    by_contra hn
    have hlt : D b^2<4 := lt_of_le_of_ne hb hn
    have hmem : {z | D z^2<4} ∈ 𝓝 b := (hD.pow 2).continuousAt (Iio_mem_nhds hlt)
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hmem
    let z := b-min (r/2) ((b-a)/2)
    have hz : z∈Ioo a b := by
      constructor
      · dsimp [z]; linarith [min_le_right (r/2) ((b-a)/2)]
      · dsimp [z]; linarith [lt_min (show 0<r/2 by linarith) (show 0<(b-a)/2 by linarith)]
    have hball : z∈Metric.ball b r := by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr hz.2)]
      dsimp [z]; linarith [min_le_left (r/2) ((b-a)/2)]
    apply hgap z hz
    change D z^2≤4
    exact le_of_lt (hs hball)
  exact ⟨hleft,hright⟩

theorem hill_gapless_finite_bounded_gaps {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hb : Ici (0:ℝ) ⊆ hillRealSpectrum hq) :
    {p | HillBoundedGap (hillRealSpectrum hq) p}.Finite := by
  obtain ⟨Q,_,hbound,_⟩ := hill_negative_gap_confinement hL hq hp hb
  let D := hillEnergyTrace q L hL hq hp
  let A := {E ∈ Icc (-Q-1) 0 | D E^2=4}
  have hA : A.Finite := hill_trace_edges_finite hL hq hp
  apply (hA.prod hA).subset
  intro p hp'
  obtain ⟨hlt,ha,hb',hg⟩ := hp'
  have hneg : p.2≤0 := by
    by_contra hn
    have hh : max p.1 0<p.2 := max_lt hlt (lt_of_not_ge hn)
    obtain ⟨z,hz1,hz2⟩ := exists_between hh
    exact hg z ⟨(le_max_left _ _).trans_lt hz1,hz2⟩ (hb ((le_max_right _ _).trans hz1.le))
  have hspec : hillRealSpectrum hq={E | D E^2≤4} := hill_real_spectrum_eq_discriminant hq hp hL
  have hgap : HillBoundedGap {E | D E^2≤4} p := by
    rw [← hspec]
    exact ⟨hlt,ha,hb',hg⟩
  obtain ⟨he1,he2⟩ := hill_gap_endpoint_trace (hill_energy_trace_continuous hL hq hp) (show HillBoundedGap {E | D E^2≤4} (p.1,p.2) from hgap)
  exact ⟨⟨⟨(hbound ha).le,hlt.le.trans hneg⟩,he1⟩,⟨⟨(hbound hb').le,hneg⟩,he2⟩⟩

/-! S039: coefficient relations for the arbitrary-degree stationary
hierarchy and its conserved spectral polynomial. Polynomial existence
from finite gaps is not asserted here. -/
theorem hill_kdv_coefficient_step (q dq f df dddf dnext : ℝ)
    (h : dddf+4*q*df+2*dq*f+4*dnext=0) :
    dnext= -dddf/4-q*df-dq*f/2 := by linarith

theorem hill_kdv_degree_two_coefficients (q dq dddq f df dddf c : ℝ)
    (h : ∀ E : ℝ, -dddq*E/2+dddf+4*(E+q)*(-dq*E/2+df)+
      2*dq*(E^2+(c-q/2)*E+f)=0) :
    df=dddq/8+3*q*dq/4-c*dq/2 ∧ dddf+4*q*df+2*dq*f=0 := by
  have h0 := h 0
  have h1 := h 1
  constructor
  · linear_combination (h1-h0)/4
  · linear_combination h0


/-! S040: a single global choice of pure mode covariance. At every
scalar resonance it takes the limiting Gram value, not an arbitrary
invariant covariance. -/
noncomputable def hillCanonicalCovariance {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) (E : ℝ) : ℝ × ℝ × ℝ :=
  let F := hillEnergyFrame q L hL hq hp E
  if (F.y L+F.r L)^2<4 then
    (spectralU (F.y L) (F.z L) (F.r L),spectralV (F.y L) (F.z L) (F.r L),
      spectralW (F.y L) (F.p L) (F.r L))
  else hillResonantCovariance (hillGramX F L) (hillGramY F L) (hillGramZ F L)

theorem hill_canonical_covariance_elliptic {q : ℝ → ℝ} {L E : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (he : (hillEnergyTrace q L hL hq hp E)^2<4) :
    let F := hillEnergyFrame q L hL hq hp E
    hillCanonicalCovariance hL hq hp E =
      (spectralU (F.y L) (F.z L) (F.r L),spectralV (F.y L) (F.z L) (F.r L),
      spectralW (F.y L) (F.p L) (F.r L)) := by
  exact ite_eq_left he

theorem hill_canonical_covariance_scalar {q : ℝ → ℝ} {L E s : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) (hs : s^2=1)
    (ha : (hillEnergyFrame q L hL hq hp E).y L=s)
    (hd : (hillEnergyFrame q L hL hq hp E).r L=s) :
    let F := hillEnergyFrame q L hL hq hp E
    hillCanonicalCovariance hL hq hp E = hillResonantCovariance (hillGramX F L) (hillGramY F L) (hillGramZ F L) := by
  apply ite_eq_right
  change ¬ ((hillEnergyFrame q L hL hq hp E).y L+(hillEnergyFrame q L hL hq hp E).r L)^2<4
  rw [ha,hd]
  nlinarith

theorem hill_canonical_scalar_continuous {q : ℝ → ℝ} {L E s : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) (hs : s^2=1)
    (ha : (hillEnergyFrame q L hL hq hp E).y L=s)
    (hb : (hillEnergyFrame q L hL hq hp E).z L=0)
    (hc : (hillEnergyFrame q L hL hq hp E).p L=0)
    (hd : (hillEnergyFrame q L hL hq hp E).r L=s) :
    ContinuousAt (hillCanonicalCovariance hL hq hp) E := by
  rw [continuousAt_iff_punctured_nhds]
  rw [hill_canonical_covariance_scalar hL hq hp hs ha hd]
  apply (hill_scalar_resonance_covariance_limit hL hq hp hs ha hb hc hd).congr'
  filter_upwards [hill_scalar_edge_punctured_elliptic hL hq hp hs ha hb hc hd] with B hB
  exact (hill_canonical_covariance_elliptic hL hq hp hB).symm

theorem hill_energy_endpoint_continuity {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) :
    Continuous (fun E => (hillEnergyFrame q L hL hq hp E).y L) ∧
    Continuous (fun E => (hillEnergyFrame q L hL hq hp E).z L) ∧
    Continuous (fun E => (hillEnergyFrame q L hL hq hp E).p L) ∧
    Continuous (fun E => (hillEnergyFrame q L hL hq hp E).r L) := by
  obtain ⟨a,c,b,d⟩ := hill_periodic_family_joint q L hL.ne' hq hp
  exact ⟨a.comp (continuous_id.prodMk continuous_const),b.comp (continuous_id.prodMk continuous_const),
    c.comp (continuous_id.prodMk continuous_const),d.comp (continuous_id.prodMk continuous_const)⟩

theorem hill_canonical_elliptic_continuous {q : ℝ → ℝ} {L E : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (he : (hillEnergyTrace q L hL hq hp E)^2<4) :
    ContinuousAt (hillCanonicalCovariance hL hq hp) E := by
  let F := hillEnergyFrame q L hL hq hp
  let a := fun B => (F B).y L
  let b := fun B => (F B).z L
  let c := fun B => (F B).p L
  let d := fun B => (F B).r L
  obtain ⟨ha,hb,hc,hd⟩ := hill_energy_endpoint_continuity hL hq hp
  have hdet : ∀ B, a B*d B-b B*c B=1 := fun B => hill_frame_det (F B) L
  let S := {B : ℝ | (a B+d B)^2<4}
  have hS : S ∈ 𝓝 E := ((ha.add hd).pow 2).continuousAt (Iio_mem_nhds he)
  have hU := (spectral_U_continuousOn a b d ha hb hd).continuousAt hS
  have hV := (spectral_V_continuousOn a b c d ha hb hd hdet).continuousAt hS
  have hW := (spectral_W_continuousOn a c d ha hc hd).continuousAt hS
  have ht := (hU.prodMk (hV.prodMk hW)).tendsto
  rw [ContinuousAt,hill_canonical_covariance_elliptic hL hq hp he]
  apply ht.congr'
  filter_upwards [hS] with B hB
  exact (hill_canonical_covariance_elliptic hL hq hp hB).symm

theorem hill_canonical_positive_continuous {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hb : Ici (0:ℝ) ⊆ hillRealSpectrum hq) :
    ContinuousOn (hillCanonicalCovariance hL hq hp) (Ioi 0) := by
  have hband : ∀ E : ℝ, 0≤E → (hillEnergyTrace q L hL hq hp E)^2≤4 := by
    intro E hE
    have h := hb hE
    rw [hill_real_spectrum_eq_discriminant hq hp hL] at h
    exact h
  intro E hE
  have he : 0<E := hE
  apply ContinuousAt.continuousWithinAt
  rcases lt_or_eq_of_le (hband E he.le) with h | h
  · exact hill_canonical_elliptic_continuous hL hq hp h
  · have hs := hill_interior_resonance_scalar hL hq hp h (by
      filter_upwards [Ioi_mem_nhds he] with B hB
      exact hband B (le_of_lt hB))
    rcases hs with ⟨ha,hb',hc,hd⟩ | ⟨ha,hb',hc,hd⟩
    · exact hill_canonical_scalar_continuous hL hq hp (s:=1) (by norm_num) ha hb' hc hd
    · exact hill_canonical_scalar_continuous hL hq hp (s:= -1) (by norm_num) ha hb' hc hd

theorem hill_canonical_positive_pure {q : ℝ → ℝ} {L E : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hb : Ici (0:ℝ) ⊆ hillRealSpectrum hq) (he : 0<E) :
    let F := hillEnergyFrame q L hL hq hp E
    let C := hillCanonicalCovariance hL hq hp E
    QuantumCovariance (F.y L) (F.z L) (F.p L) (F.r L) C.1 C.2.1 C.2.2 ∧
      C.1*C.2.2-C.2.1^2=1/4 := by
  let F := hillEnergyFrame q L hL hq hp E
  have hband : ∀ B : ℝ, 0≤B → (hillEnergyTrace q L hL hq hp B)^2≤4 := by
    intro B hB
    have h := hb hB
    rw [hill_real_spectrum_eq_discriminant hq hp hL] at h
    exact h
  rcases lt_or_eq_of_le (hband E he.le) with ht | ht
  · dsimp only
    rw [hill_canonical_covariance_elliptic hL hq hp ht]
    obtain ⟨hP,hI,hD⟩ := spectral_formula_pure (hill_frame_det F L) ht
    exact ⟨⟨hP,hI,hD.ge⟩,hD⟩
  · have hs := hill_interior_resonance_scalar hL hq hp ht (by
      filter_upwards [Ioi_mem_nhds he] with B hB
      exact hband B (le_of_lt hB))
    have hC : hillCanonicalCovariance hL hq hp E =
        hillResonantCovariance (hillGramX F L) (hillGramY F L) (hillGramZ F L) := by
      rcases hs with ⟨ha,_,_,hd⟩ | ⟨ha,_,_,hd⟩
      · exact hill_canonical_covariance_scalar hL hq hp (s:=1) (by norm_num) ha hd
      · exact hill_canonical_covariance_scalar hL hq hp (s:= -1) (by norm_num) ha hd
    dsimp only
    rw [hC]
    exact ⟨hill_gram_resonant_covariance F hL hs,
      (hill_resonant_covariance_pure (hill_gram_positive F hL).1 (hill_gram_positive F hL).2).2⟩

/-! S041: concrete Lp identification, not a formal copy of a real graph. -/
noncomputable abbrev HillComplexL2 := Lp ℂ 2 (volume : Measure ℝ)
noncomputable def hillL2Re : HillComplexL2 →L[ℝ] HillL2 := Complex.reCLM.compLpL 2 volume
noncomputable def hillL2Im : HillComplexL2 →L[ℝ] HillL2 := Complex.imCLM.compLpL 2 volume
noncomputable def hillL2Lift : HillL2 →L[ℝ] HillComplexL2 := Complex.ofRealCLM.compLpL 2 volume
noncomputable def hillL2Coordinates : HillComplexL2 →L[ℝ] (HillL2 × HillL2) := hillL2Re.prod hillL2Im
noncomputable def hillL2Assemble (x : HillL2 × HillL2) : HillComplexL2 :=
  hillL2Lift x.1 + Complex.I • hillL2Lift x.2

theorem hill_l2_re_ae (u : HillComplexL2) : ∀ᵐ t ∂(volume : Measure ℝ), hillL2Re u t=(u t).re :=
  Complex.reCLM.coeFn_compLpL u
theorem hill_l2_im_ae (u : HillComplexL2) : ∀ᵐ t ∂(volume : Measure ℝ), hillL2Im u t=(u t).im :=
  Complex.imCLM.coeFn_compLpL u
theorem hill_l2_lift_ae (u : HillL2) : ∀ᵐ t ∂(volume : Measure ℝ), hillL2Lift u t=(u t : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL u

theorem hill_l2_assemble_ae (x : HillL2 × HillL2) :
    ∀ᵐ t ∂(volume : Measure ℝ), hillL2Assemble x t=⟨x.1 t,x.2 t⟩ := by
  unfold hillL2Assemble
  filter_upwards [hill_l2_lift_ae x.1,hill_l2_lift_ae x.2,
    Lp.coeFn_smul Complex.I (hillL2Lift x.2),Lp.coeFn_add (hillL2Lift x.1) (Complex.I • hillL2Lift x.2)] with t h1 h2 h3 h4
  rw [h4]
  change hillL2Lift x.1 t+(Complex.I • hillL2Lift x.2) t= _
  rw [h1,h3]
  change (x.1 t : ℂ)+Complex.I*hillL2Lift x.2 t= _
  rw [h2]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

theorem hill_l2_coordinates_assemble (x : HillL2 × HillL2) :
    hillL2Coordinates (hillL2Assemble x)=x := by
  apply Prod.ext
  · change hillL2Re (hillL2Assemble x)=x.1
    apply Lp.ext
    filter_upwards [hill_l2_re_ae (hillL2Assemble x),hill_l2_assemble_ae x] with t h1 h2
    rw [h1,h2]
  · change hillL2Im (hillL2Assemble x)=x.2
    apply Lp.ext
    filter_upwards [hill_l2_im_ae (hillL2Assemble x),hill_l2_assemble_ae x] with t h1 h2
    rw [h1,h2]

theorem hill_l2_assemble_coordinates (u : HillComplexL2) : hillL2Assemble (hillL2Coordinates u)=u := by
  apply Lp.ext
  filter_upwards [hill_l2_assemble_ae (hillL2Coordinates u),hill_l2_re_ae u,hill_l2_im_ae u] with t h h1 h2
  rw [h]
  change (⟨hillL2Re u t,hillL2Im u t⟩ : ℂ)=u t
  rw [h1,h2]

theorem hill_l2_coordinates_injective : Function.Injective hillL2Coordinates := by
  intro u v h
  have hh := congrArg hillL2Assemble h
  simpa only [hill_l2_assemble_coordinates] using hh

theorem hill_l2_assemble_continuous : Continuous hillL2Assemble := by
  unfold hillL2Assemble
  have h₁ : Continuous (fun x : HillL2 × HillL2 => hillL2Lift x.1) := hillL2Lift.continuous.comp continuous_fst
  have h₂ : Continuous (fun x : HillL2 × HillL2 => hillL2Lift x.2) := hillL2Lift.continuous.comp continuous_snd
  exact h₁.add (h₂.const_smul Complex.I)

theorem hill_l2_coordinates_smul (z : ℂ) (u : HillComplexL2) :
    hillL2Coordinates (z • u)=hillComplexScalar z (hillL2Coordinates u) := by
  apply Prod.ext
  · change hillL2Re (z • u)=z.re • hillL2Re u+z.im • (-hillL2Im u)
    apply Lp.ext
    filter_upwards [hill_l2_re_ae (z • u),Lp.coeFn_smul z u,hill_l2_re_ae u,hill_l2_im_ae u,
      Lp.coeFn_neg (hillL2Im u),Lp.coeFn_smul z.re (hillL2Re u),Lp.coeFn_smul z.im (-hillL2Im u),
      Lp.coeFn_add (z.re • hillL2Re u) (z.im • (-hillL2Im u))] with t h1 h2 h3 h4 h5 h6 h7 h8
    simp only [h1,h2,h8,Pi.add_apply,h6,h7,Pi.smul_apply,h3,h5,Pi.neg_apply,h4,smul_eq_mul,Complex.mul_re]; ring
  · change hillL2Im (z • u)=z.re • hillL2Im u+z.im • hillL2Re u
    apply Lp.ext
    filter_upwards [hill_l2_im_ae (z • u),Lp.coeFn_smul z u,hill_l2_re_ae u,hill_l2_im_ae u,
      Lp.coeFn_smul z.re (hillL2Im u),Lp.coeFn_smul z.im (hillL2Re u),
      Lp.coeFn_add (z.re • hillL2Im u) (z.im • hillL2Re u)] with t h1 h2 h3 h4 h5 h6 h7
    simp only [h1,h2,h7,Pi.add_apply,h5,h6,Pi.smul_apply,h3,h4,smul_eq_mul,Complex.mul_im]

noncomputable def hillComplexL2Graph {q : ℝ → ℝ} (hq : Continuous q) : Submodule ℂ (HillComplexL2 × HillComplexL2) where
  carrier := {p | HillComplexGraphPair hq (hillL2Coordinates p.1) (hillL2Coordinates p.2)}
  zero_mem' := by
    change HillComplexGraphPair hq (hillL2Coordinates 0) (hillL2Coordinates 0)
    rw [map_zero]
    exact ⟨(hillL2ClosedGraph q hq).zero_mem,(hillL2ClosedGraph q hq).zero_mem⟩
  add_mem' := by
    intro a b ha hb
    change HillComplexGraphPair hq (hillL2Coordinates (a.1+b.1)) (hillL2Coordinates (a.2+b.2))
    rw [map_add,map_add]
    exact hill_complex_pair_add hq ha hb
  smul_mem' := by
    intro z a ha
    change HillComplexGraphPair hq (hillL2Coordinates (z • a.1)) (hillL2Coordinates (z • a.2))
    rw [hill_l2_coordinates_smul,hill_l2_coordinates_smul]
    exact hill_complex_graph_complex_scalar hq z ha

theorem hill_complex_l2_graph_closed {q : ℝ → ℝ} (hq : Continuous q) :
    IsClosed (↑(hillComplexL2Graph hq) : Set (HillComplexL2 × HillComplexL2)) := by
  exact (hill_complex_graph_closed hq).preimage ((hillL2Coordinates.continuous.comp continuous_fst).prodMk
    (hillL2Coordinates.continuous.comp continuous_snd))

theorem hill_complex_l2_graph_vertical {q : ℝ → ℝ} (hq : Continuous q)
    (p : HillComplexL2 × HillComplexL2) (hp : p∈hillComplexL2Graph hq) (hz : p.1=0) : p.2=0 := by
  apply hill_l2_coordinates_injective
  change HillComplexGraphPair hq (hillL2Coordinates p.1) (hillL2Coordinates p.2) at hp
  rw [hz,map_zero] at hp
  rw [map_zero]
  exact hill_complex_pair_single hq hp ⟨(hillL2ClosedGraph q hq).zero_mem,(hillL2ClosedGraph q hq).zero_mem⟩

noncomputable def hillComplexL2Map {q : ℝ → ℝ} (hq : Continuous q) : HillComplexL2 →ₗ.[ℂ] HillComplexL2 :=
  (hillComplexL2Graph hq).toLinearPMap

theorem hill_complex_l2_map_graph {q : ℝ → ℝ} (hq : Continuous q) :
    (hillComplexL2Map hq).graph=hillComplexL2Graph hq :=
  Submodule.toLinearPMap_graph_eq _ (hill_complex_l2_graph_vertical hq)

theorem hill_complex_l2_map_closed {q : ℝ → ℝ} (hq : Continuous q) : (hillComplexL2Map hq).IsClosed := by
  unfold LinearPMap.IsClosed
  rw [hill_complex_l2_map_graph]
  exact hill_complex_l2_graph_closed hq

theorem hill_complex_l2_domain_dense {q : ℝ → ℝ} (hq : Continuous q) :
    Dense (↑(hillComplexL2Map hq).domain : Set HillComplexL2) := by
  let A := (hillL2ClosedMap q hq).domain
  have hA : Dense (↑A : Set HillL2) := hill_l2_closed_domain_dense q hq
  have hprod : Dense ((↑A : Set HillL2) ×ˢ (↑A : Set HillL2)) := hA.prod hA
  have hr : Function.Surjective hillL2Assemble := fun u => ⟨hillL2Coordinates u,hill_l2_assemble_coordinates u⟩
  have hd : Dense (hillL2Assemble '' ((↑A : Set HillL2) ×ˢ (↑A : Set HillL2))) := by
    intro u
    obtain ⟨x,rfl⟩ := hr u
    exact closure_minimal (s := ((↑A : Set HillL2) ×ˢ (↑A : Set HillL2)))
      (t := hillL2Assemble ⁻¹' closure (hillL2Assemble '' ((↑A : Set HillL2) ×ˢ (↑A : Set HillL2))))
      (fun y hy => subset_closure ⟨y,hy,rfl⟩)
      (isClosed_closure.preimage hill_l2_assemble_continuous) (hprod x)
  apply hd.mono
  rintro u ⟨x,hx,rfl⟩
  have h1 := hx.1
  have h2 := hx.2
  change x.1∈(hillL2ClosedMap q hq).domain at h1
  change x.2∈(hillL2ClosedMap q hq).domain at h2
  rw [hillL2ClosedMap,Submodule.toLinearPMap_domain] at h1 h2
  obtain ⟨p,hp,he⟩ := h1
  obtain ⟨r,hr',hf⟩ := h2
  change hillL2Assemble x ∈ (hillComplexL2Map hq).domain
  rw [hillComplexL2Map,Submodule.toLinearPMap_domain]
  refine ⟨(hillL2Assemble x,hillL2Assemble (p.2,r.2)),?_,rfl⟩
  change HillComplexGraphPair hq (hillL2Coordinates (hillL2Assemble x)) (hillL2Coordinates (hillL2Assemble (p.2,r.2)))
  rw [hill_l2_coordinates_assemble,hill_l2_coordinates_assemble]
  change p.1=x.1 at he
  change r.1=x.2 at hf
  exact ⟨by rw [← he]; exact hp,by rw [← hf]; exact hr'⟩

/-! S042: transport of the actual complex L2 inner product and adjoint. -/
theorem hill_complex_l2_inner_coordinates (u v : HillComplexL2) :
    inner ℂ u v = hillComplexInner (hillL2Coordinates u) (hillL2Coordinates v) := by
  let a := hillL2Re u
  let b := hillL2Im u
  let c := hillL2Re v
  let d := hillL2Im v
  have hac : Integrable (fun t : ℝ => a t*c t) volume := by
    simpa only [Real.inner_apply] using (L2.integrable_inner (𝕜:=ℝ) a c)
  have hbd : Integrable (fun t : ℝ => b t*d t) volume := by
    simpa only [Real.inner_apply] using (L2.integrable_inner (𝕜:=ℝ) b d)
  have had : Integrable (fun t : ℝ => a t*d t) volume := by
    simpa only [Real.inner_apply] using (L2.integrable_inner (𝕜:=ℝ) a d)
  have hbc : Integrable (fun t : ℝ => b t*c t) volume := by
    simpa only [Real.inner_apply] using (L2.integrable_inner (𝕜:=ℝ) b c)
  have huv := L2.integrable_inner (𝕜:=ℂ) u v
  apply Complex.ext
  · change (inner ℂ u v).re=inner ℝ a c+inner ℝ b d
    rw [L2.inner_def,L2.inner_def,L2.inner_def]
    change RCLike.re (∫ t, inner ℂ (u t) (v t)) = _
    rw [← integral_re huv]
    simp only [Real.inner_apply]
    rw [← integral_add hac hbd]
    apply integral_congr_ae
    filter_upwards [hill_l2_re_ae u,hill_l2_im_ae u,hill_l2_re_ae v,hill_l2_im_ae v] with t h1 h2 h3 h4
    change RCLike.re (inner ℂ (u t) (v t))=a t*c t+b t*d t
    change a t=(u t).re at h1
    change b t=(u t).im at h2
    change c t=(v t).re at h3
    change d t=(v t).im at h4
    rw [h1,h2,h3,h4]
    simp [RCLike.inner_apply]
    ring
  · change (inner ℂ u v).im=inner ℝ a d-inner ℝ b c
    rw [L2.inner_def,L2.inner_def,L2.inner_def]
    change RCLike.im (∫ t, inner ℂ (u t) (v t)) = _
    rw [← integral_im huv]
    simp only [Real.inner_apply]
    rw [← integral_sub had hbc]
    apply integral_congr_ae
    filter_upwards [hill_l2_re_ae u,hill_l2_im_ae u,hill_l2_re_ae v,hill_l2_im_ae v] with t h1 h2 h3 h4
    change a t=(u t).re at h1
    change b t=(u t).im at h2
    change c t=(v t).re at h3
    change d t=(v t).im at h4
    rw [h1,h2,h3,h4]
    simp [RCLike.inner_apply]
    ring

theorem hill_complex_l2_pair_symmetry {q : ℝ → ℝ} (hq : Continuous q)
    {p r : HillComplexL2 × HillComplexL2} (hp : p∈hillComplexL2Graph hq)
    (hr : r∈hillComplexL2Graph hq) : inner ℂ p.1 r.2=inner ℂ p.2 r.1 := by
  rw [hill_complex_l2_inner_coordinates,hill_complex_l2_inner_coordinates]
  exact hill_complex_hermitian_symmetry hq hp hr

theorem hill_complex_l2_graph_adjoint {q : ℝ → ℝ} {L : ℝ}
    (hq : Continuous q) (hp : Function.Periodic q L) (hL : 0<L) :
    (hillComplexL2Graph hq).adjoint=hillComplexL2Graph hq := by
  ext p
  constructor
  · intro h
    change HillComplexGraphPair hq (hillL2Coordinates p.1) (hillL2Coordinates p.2)
    apply (hill_complex_coordinate_adjoint hq hp hL _ _).2
    intro u v huv
    have hg : (hillL2Assemble u,hillL2Assemble v)∈hillComplexL2Graph hq := by
      change HillComplexGraphPair hq (hillL2Coordinates (hillL2Assemble u)) (hillL2Coordinates (hillL2Assemble v))
      rw [hill_l2_coordinates_assemble,hill_l2_coordinates_assemble]
      exact huv
    have he := sub_eq_zero.mp ((Submodule.mem_adjoint_iff _ _).1 h _ _ hg)
    rw [hill_complex_l2_inner_coordinates,hill_complex_l2_inner_coordinates,
      hill_l2_coordinates_assemble,hill_l2_coordinates_assemble] at he
    exact he.symm
  · intro h
    apply (Submodule.mem_adjoint_iff _ _).2
    intro u v huv
    exact sub_eq_zero.mpr (hill_complex_l2_pair_symmetry hq huv h).symm

theorem hill_complex_l2_selfadjoint {q : ℝ → ℝ} {L : ℝ}
    (hq : Continuous q) (hp : Function.Periodic q L) (hL : 0<L) : IsSelfAdjoint (hillComplexL2Map hq) := by
  apply LinearPMap.isSelfAdjoint_def.mpr
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint (hill_complex_l2_domain_dense hq),
    hill_complex_l2_map_graph,hill_complex_l2_graph_adjoint hq hp hL]

/-! S043: genuine nonreal spectral estimates. -/
noncomputable def hillComplexL2Shift {q : ℝ → ℝ} (hq : Continuous q) (z : ℂ) :
    hillComplexL2Graph hq →L[ℂ] HillComplexL2 :=
  ((ContinuousLinearMap.snd ℂ HillComplexL2 HillComplexL2)-z •
    (ContinuousLinearMap.fst ℂ HillComplexL2 HillComplexL2)).comp (hillComplexL2Graph hq).subtypeL

theorem hill_complex_shift_imaginary_identity {q : ℝ → ℝ} (hq : Continuous q) (z : ℂ)
    (p : hillComplexL2Graph hq) :
    (inner ℂ p.val.1 (hillComplexL2Shift hq z p)).im= -z.im*‖p.val.1‖^2 := by
  have h := hill_complex_l2_pair_symmetry hq p.property p.property
  have hc := inner_conj_symm (𝕜:=ℂ) p.val.1 p.val.2
  have he := congrArg Complex.im hc
  have hi : (inner ℂ p.val.1 p.val.2).im=0 := by
    rw [← h] at he
    change -(inner ℂ p.val.1 p.val.2).im=(inner ℂ p.val.1 p.val.2).im at he
    linarith
  change (inner ℂ p.val.1 (p.val.2-z • p.val.1)).im= _
  rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K]
  have hre : ((↑‖p.val.1‖ : ℂ)^2).re = ‖p.val.1‖^2 := by
    rw [← Complex.ofReal_pow]
    rfl
  have him : ((↑‖p.val.1‖ : ℂ)^2).im = 0 := by
    rw [← Complex.ofReal_pow]
    rfl
  simp [Complex.sub_im,Complex.mul_im,hi,hre,him]

theorem hill_complex_shift_lower {q : ℝ → ℝ} (hq : Continuous q) (z : ℂ)
    (p : hillComplexL2Graph hq) : |z.im| * ‖p.val.1‖≤‖hillComplexL2Shift hq z p‖ := by
  have h := Complex.abs_im_le_norm (inner ℂ p.val.1 (hillComplexL2Shift hq z p))
  rw [hill_complex_shift_imaginary_identity hq z p,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg ‖p.val.1‖)] at h
  have hc := h.trans (norm_inner_le_norm p.val.1 (hillComplexL2Shift hq z p))
  by_cases hz : ‖p.val.1‖=0
  · simp [hz]
  · have hp : 0<‖p.val.1‖ := lt_of_le_of_ne (norm_nonneg _) (fun hzero => hz hzero.symm)
    by_contra hn
    have hlt : ‖hillComplexL2Shift hq z p‖ < |z.im| * ‖p.val.1‖ := lt_of_not_ge hn
    have hm := mul_lt_mul_of_pos_left hlt hp
    nlinarith only [hc, hm]

theorem hill_complex_shift_bound {q : ℝ → ℝ} (hq : Continuous q) {z : ℂ} (hz : z.im≠0) :
    ∃ C : ℝ, 0<C ∧ ∀ p : hillComplexL2Graph hq, ‖p‖≤C*‖hillComplexL2Shift hq z p‖ := by
  let A := 1/|z.im|
  have hA : 0<A := one_div_pos.mpr (abs_pos.mpr hz)
  refine ⟨A+1+‖z‖*A,by positivity,?_⟩
  intro p
  have hl := hill_complex_shift_lower hq z p
  have hx : ‖p.val.1‖≤A*‖hillComplexL2Shift hq z p‖ := by
    dsimp [A]
    rw [one_div_mul_eq_div]
    exact (le_div_iff₀ (abs_pos.mpr hz)).mpr (by simpa only [mul_comm] using hl)
  have he : p.val.2=hillComplexL2Shift hq z p+z • p.val.1 := by
    change p.val.2=(p.val.2-z • p.val.1)+z • p.val.1
    abel
  have hy : ‖p.val.2‖≤(1+‖z‖*A)*‖hillComplexL2Shift hq z p‖ := by
    calc
      _ = ‖hillComplexL2Shift hq z p+z • p.val.1‖ := congrArg norm he
      _ ≤ ‖hillComplexL2Shift hq z p‖+‖z • p.val.1‖ := norm_add_le _ _
      _ = ‖hillComplexL2Shift hq z p‖+‖z‖*‖p.val.1‖ := by rw [norm_smul]
      _ ≤ ‖hillComplexL2Shift hq z p‖+‖z‖*(A*‖hillComplexL2Shift hq z p‖) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hx (norm_nonneg _)) _
      _ = _ := by ring
  change max ‖p.val.1‖ ‖p.val.2‖≤_
  apply max_le
  · exact hx.trans (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg (norm_nonneg z) hA.le]) (norm_nonneg _))
  · exact hy.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

theorem hill_complex_shift_antilipschitz {q : ℝ → ℝ} (hq : Continuous q) {z : ℂ} (hz : z.im≠0) :
    ∃ C : ℝ≥0, AntilipschitzWith C (hillComplexL2Shift hq z) := by
  obtain ⟨C,hC,hb⟩ := hill_complex_shift_bound hq hz
  refine ⟨⟨C,hC.le⟩,AntilipschitzWith.of_le_mul_dist ?_⟩
  intro x y
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact hb (x-y)

theorem hill_complex_shift_closed_range {q : ℝ → ℝ} (hq : Continuous q) {z : ℂ} (hz : z.im≠0) :
    IsClosed (Set.range (hillComplexL2Shift hq z)) := by
  let : CompleteSpace (hillComplexL2Graph hq) := (hill_complex_l2_graph_closed hq).completeSpace_coe
  obtain ⟨C,hC⟩ := hill_complex_shift_antilipschitz hq hz
  exact hC.isClosed_range (hillComplexL2Shift hq z).uniformContinuous

theorem hill_complex_shift_nonreal_onto {q : ℝ → ℝ} {L : ℝ}
    (hq : Continuous q) (hp : Function.Periodic q L) (hL : 0<L) {z : ℂ} (hz : z.im≠0) :
    Function.Surjective (hillComplexL2Shift hq z) := by
  let T := hillComplexL2Shift hq z
  let R := T.toLinearMap.range
  have hclosed : IsClosed (↑R : Set HillComplexL2) := hill_complex_shift_closed_range hq hz
  have hortho : Rᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro w hw
    have horth : ∀ p : hillComplexL2Graph hq, inner ℂ (T p) w=0 := by
      intro p
      exact hw (T p) ⟨p,rfl⟩
    have hgraph : (w,star z • w)∈hillComplexL2Graph hq := by
      rw [← hill_complex_l2_graph_adjoint hq hp hL]
      apply (Submodule.mem_adjoint_iff _ _).2
      intro a b hab
      have h := horth ⟨(a,b),hab⟩
      change inner ℂ (b-z • a) w=0 at h
      rw [inner_sub_left,inner_smul_left] at h
      rw [inner_smul_right]
      exact h
    have hconj : (star z : ℂ).im≠0 := by simpa using hz
    have hl := hill_complex_shift_lower hq (star z) ⟨(w,star z • w),hgraph⟩
    change |(star z : ℂ).im| * ‖w‖≤‖star z • w-star z • w‖ at hl
    rw [sub_self,norm_zero] at hl
    have hw0 : ‖w‖=0 := by
      by_contra hn
      exact (not_lt_of_ge hl) (mul_pos (abs_pos.mpr hconj) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)))
    have he : w=0 := norm_eq_zero.mp hw0
    rw [he]
    exact Submodule.zero_mem _
  have htop : R.topologicalClosure=⊤ := Submodule.topologicalClosure_eq_top_iff.mpr hortho
  have hr : R=⊤ := by
    rw [← htop]
    exact hclosed.submodule_topologicalClosure_eq.symm
  intro w
  have hw : w∈R := by rw [hr]; trivial
  exact hw

/-! S044: arbitrary polynomial degree and a stationary coefficient system.
These are exact consequences of the polynomial equation; the inverse
spectral construction of such a polynomial is not assumed or hidden. -/
open Polynomial in
theorem hill_kdv_polynomial_coeff_zero (q dq : ℝ) (F G J : ℝ[X])
    (h : J + C 4 * (X+C q)*G + C (2*dq)*F=0) :
    J.coeff 0+4*q*G.coeff 0+2*dq*F.coeff 0=0 := by
  have h0 := congrArg (fun P : ℝ[X] => P.coeff 0) h
  simp [mul_add,add_mul] at h0
  nlinarith only [h0]

open Polynomial in
theorem hill_kdv_polynomial_coeff_succ (q dq : ℝ) (F G J : ℝ[X])
    (h : J + C 4 * (X+C q)*G + C (2*dq)*F=0) (n : ℕ) :
    J.coeff (n+1)+4*q*G.coeff (n+1)+2*dq*F.coeff (n+1)+4*G.coeff n=0 := by
  have hn := congrArg (fun P : ℝ[X] => P.coeff (n+1)) h
  simp [add_mul, mul_add, mul_assoc, coeff_X_mul] at hn
  linarith only [hn]

open Polynomial in
theorem hill_kdv_polynomial_recursion (q dq : ℝ) (F G J : ℝ[X])
    (h : J + C 4 * (X+C q)*G + C (2*dq)*F=0) (n : ℕ) :
    G.coeff n= -J.coeff (n+1)/4-q*G.coeff (n+1)-dq*F.coeff (n+1)/2 := by
  linarith only [hill_kdv_polynomial_coeff_succ q dq F G J h n]

open Polynomial in
noncomputable def hillSpectralPolynomial (q : ℝ) (F G H : ℝ[X]) : ℝ[X] :=
  (X+C q)*F^2+C (1/2)*F*H-C (1/4)*G^2

open Polynomial in
theorem hill_spectral_polynomial_eval (q E : ℝ) (F G H : ℝ[X]) :
    (hillSpectralPolynomial q F G H).eval E=(E+q)*(F.eval E)^2+F.eval E*H.eval E/2-(G.eval E)^2/4 := by
  simp [hillSpectralPolynomial]; ring

open Polynomial in
theorem hill_spectral_polynomial_constant {q dq : ℝ → ℝ} {F G H J : ℝ → ℝ[X]}
    (hq : ∀ t, HasDerivAt q (dq t) t)
    (hF : ∀ E t, HasDerivAt (fun x => (F x).eval E) ((G t).eval E) t)
    (hG : ∀ E t, HasDerivAt (fun x => (G x).eval E) ((H t).eval E) t)
    (hH : ∀ E t, HasDerivAt (fun x => (H x).eval E) ((J t).eval E) t)
    (he : ∀ t, J t+C 4*(X+C (q t))*G t+C (2*dq t)*F t=0) (t s : ℝ) :
    hillSpectralPolynomial (q t) (F t) (G t) (H t)=hillSpectralPolynomial (q s) (F s) (G s) (H s) := by
  apply Polynomial.funext
  intro E
  have hode : ∀ x, (J x).eval E+4*(E+q x)*(G x).eval E+2*dq x*(F x).eval E=0 := by
    intro x
    have hx := congrArg (fun P : ℝ[X] => P.eval E) (he x)
    simpa using hx
  rw [hill_spectral_polynomial_eval,hill_spectral_polynomial_eval]
  exact hill_squared_eigenfunction_invariant hq (hF E) (hG E) (hH E) hode t s

/-! S045: the actual finite set of gap endpoints defines a polynomial
curve. Identifying its reduced polynomial with the conserved polynomial
of an actual stationary solution remains the inverse problem. -/
open Polynomial in
noncomputable def hillEndpointPolynomial (A : Finset ℝ) : ℝ[X] := ∏ e ∈ A, (X-C e)

open Polynomial in
theorem hill_endpoint_polynomial_monic (A : Finset ℝ) : (hillEndpointPolynomial A).Monic := by
  classical
  unfold hillEndpointPolynomial
  induction A using Finset.induction_on with
  | empty => simp
  | @insert e A he ih =>
    rw [Finset.prod_insert he]
    exact (monic_X_sub_C e).mul ih

open Polynomial in
theorem hill_endpoint_polynomial_eval (A : Finset ℝ) (E : ℝ) :
    (hillEndpointPolynomial A).eval E=∏ e ∈ A,(E-e) := by
  classical
  unfold hillEndpointPolynomial
  induction A using Finset.induction_on with
  | empty => simp
  | @insert e A he ih => rw [Finset.prod_insert he,Finset.prod_insert he,eval_mul,ih]; simp

open Polynomial in
theorem hill_endpoint_polynomial_root_iff (A : Finset ℝ) (E : ℝ) :
    (hillEndpointPolynomial A).eval E=0 ↔ E∈A := by
  classical
  rw [hill_endpoint_polynomial_eval,Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨e,he,hzero⟩
    exact (sub_eq_zero.mp hzero) ▸ he
  · intro he
    exact ⟨E,he,sub_self E⟩


/-! S046: a bounded inverse on the full complex L2 space for every
nonreal parameter, and transport of the previously verified real resolvent.
The inverse is genuinely complex-linear, not only real-linear. -/
def HillComplexResolvent {q : ℝ → ℝ} (hq : Continuous q) (z : ℂ) : Prop :=
  ∃ B : HillComplexL2 →L[ℂ] HillComplexL2,
    (∀ f, (B f,f+z • B f)∈hillComplexL2Graph hq) ∧
    (∀ p∈hillComplexL2Graph hq, B (p.2-z • p.1)=p.1)

theorem hill_complex_nonreal_resolvent {q : ℝ → ℝ} {L : ℝ}
    (hq : Continuous q) (hp : Function.Periodic q L) (hL : 0<L) {z : ℂ} (hz : z.im≠0) :
    HillComplexResolvent hq z := by
  obtain ⟨K,_,hb⟩ := hill_complex_shift_bound hq hz
  obtain ⟨C,hC⟩ := hill_complex_shift_antilipschitz hq hz
  let e : hillComplexL2Graph hq ≃ₗ[ℂ] HillComplexL2 :=
    LinearEquiv.ofBijective (hillComplexL2Shift hq z).toLinearMap
      ⟨hC.injective,hill_complex_shift_nonreal_onto hq hp hL hz⟩
  have hbound (f : HillComplexL2) : ‖e.symm f‖≤K*‖f‖ := by
    have hh := hb (e.symm f)
    have he : hillComplexL2Shift hq z (e.symm f)=f := e.apply_symm_apply f
    rwa [he] at hh
  let J : HillComplexL2 →L[ℂ] hillComplexL2Graph hq := e.symm.toLinearMap.mkContinuous K hbound
  let B : HillComplexL2 →L[ℂ] HillComplexL2 :=
    (ContinuousLinearMap.fst ℂ HillComplexL2 HillComplexL2).comp ((hillComplexL2Graph hq).subtypeL.comp J)
  refine ⟨B,?_,?_⟩
  · intro f
    have he : (e.symm f).val.2-z • (e.symm f).val.1=f := e.apply_symm_apply f
    have h : f+z • (e.symm f).val.1=(e.symm f).val.2 := by
      calc
        f+z • (e.symm f).val.1 = ((e.symm f).val.2-z • (e.symm f).val.1)+z • (e.symm f).val.1 := congrArg (fun w => w+z • (e.symm f).val.1) he.symm
        _ = _ := sub_add_cancel _ _
    change ((e.symm f).val.1,f+z • (e.symm f).val.1)∈hillComplexL2Graph hq
    rw [h]
    exact (e.symm f).property
  · intro p hp'
    have he : e ⟨p,hp'⟩=p.2-z • p.1 := rfl
    change (e.symm (p.2-z • p.1)).val.1=p.1
    rw [← he,e.symm_apply_apply]

theorem hill_l2_coordinates_real_smul (r : ℝ) (u : HillComplexL2) :
    hillL2Coordinates ((r : ℂ) • u)=r • hillL2Coordinates u := by
  rw [hill_l2_coordinates_smul]
  simp [hillComplexScalar]

theorem hill_l2_assemble_add (u v : HillL2 × HillL2) :
    hillL2Assemble (u+v)=hillL2Assemble u+hillL2Assemble v := by
  apply hill_l2_coordinates_injective
  rw [map_add,hill_l2_coordinates_assemble,hill_l2_coordinates_assemble,hill_l2_coordinates_assemble]

theorem hill_l2_assemble_complex_smul (z : ℂ) (u : HillL2 × HillL2) :
    hillL2Assemble (hillComplexScalar z u)=z • hillL2Assemble u := by
  apply hill_l2_coordinates_injective
  rw [hill_l2_coordinates_assemble,hill_l2_coordinates_smul,hill_l2_coordinates_assemble]

noncomputable def hillL2AssembleCLM : (HillL2 × HillL2) →L[ℝ] HillComplexL2 :=
  { toFun := hillL2Assemble
    map_add' := hill_l2_assemble_add
    map_smul' := by
      intro r x
      apply hill_l2_coordinates_injective
      rw [hill_l2_coordinates_assemble,map_smul,hill_l2_coordinates_assemble]
      rfl
    cont := hill_l2_assemble_continuous }

theorem hill_coordinate_diagonal_commutes (B : HillL2 →L[ℝ] HillL2) (z : ℂ) (x : HillL2 × HillL2) :
    (B (hillComplexScalar z x).1,B (hillComplexScalar z x).2)=
      hillComplexScalar z (B x.1,B x.2) := by
  apply Prod.ext <;> simp [hillComplexScalar,hillComplexRotate,map_add,map_smul]

noncomputable def hillComplexDiagonal (B : HillL2 →L[ℝ] HillL2) : HillComplexL2 →L[ℂ] HillComplexL2 := by
  let C := (B.comp (ContinuousLinearMap.fst ℝ HillL2 HillL2)).prod
    (B.comp (ContinuousLinearMap.snd ℝ HillL2 HillL2))
  let R := hillL2AssembleCLM.comp (C.comp hillL2Coordinates)
  exact { toFun := R
          map_add' := R.map_add
          map_smul' := by
            intro z u
            change hillL2Assemble (B (hillL2Coordinates (z • u)).1,B (hillL2Coordinates (z • u)).2)=
              z • hillL2Assemble (B (hillL2Coordinates u).1,B (hillL2Coordinates u).2)
            rw [hill_l2_coordinates_smul,hill_coordinate_diagonal_commutes,hill_l2_assemble_complex_smul]
          cont := R.continuous }

theorem hill_complex_diagonal_coordinates (B : HillL2 →L[ℝ] HillL2) (u : HillComplexL2) :
    hillL2Coordinates (hillComplexDiagonal B u)=(B (hillL2Coordinates u).1,B (hillL2Coordinates u).2) := by
  change hillL2Coordinates (hillL2Assemble (B (hillL2Coordinates u).1,B (hillL2Coordinates u).2))=_
  exact hill_l2_coordinates_assemble _

theorem hill_complex_real_resolvent_iff {q : ℝ → ℝ} (hq : Continuous q) (E : ℝ) :
    HillComplexResolvent hq (E : ℂ) ↔ HillRealResolvent hq E := by
  constructor
  · rintro ⟨B,hB,hI⟩
    let C : HillL2 →L[ℝ] HillL2 := hillL2Re.comp ((B.restrictScalars ℝ).comp
      (hillL2AssembleCLM.comp ((ContinuousLinearMap.id ℝ HillL2).prod 0)))
    refine ⟨C,?_,?_⟩
    · intro f
      have h := hB (hillL2Assemble (f,0))
      change HillComplexGraphPair hq (hillL2Coordinates (B (hillL2Assemble (f,0))))
        (hillL2Coordinates (hillL2Assemble (f,0)+(E:ℂ) • B (hillL2Assemble (f,0)))) at h
      rw [map_add,hill_l2_coordinates_real_smul,hill_l2_coordinates_assemble] at h
      exact h.1
    · intro p hp
      have hz : (0,0)∈hillL2ClosedGraph q hq := (hillL2ClosedGraph q hq).zero_mem
      have hg : (hillL2Assemble (p.1,0),hillL2Assemble (p.2,0))∈hillComplexL2Graph hq := by
        change HillComplexGraphPair hq (hillL2Coordinates (hillL2Assemble (p.1,0))) (hillL2Coordinates (hillL2Assemble (p.2,0)))
        rw [hill_l2_coordinates_assemble,hill_l2_coordinates_assemble]
        exact ⟨hp,hz⟩
      have he : hillL2Assemble (p.2,0)-(E:ℂ) • hillL2Assemble (p.1,0)=hillL2Assemble (p.2-E • p.1,0) := by
        apply hill_l2_coordinates_injective
        rw [map_sub,hill_l2_coordinates_real_smul,hill_l2_coordinates_assemble,hill_l2_coordinates_assemble,hill_l2_coordinates_assemble]
        exact Prod.ext rfl (by simp)
      have hh := hI _ hg
      change B (hillL2Assemble (p.2,0)-(E:ℂ) • hillL2Assemble (p.1,0))=hillL2Assemble (p.1,0) at hh
      rw [he] at hh
      have hcoord := congrArg hillL2Coordinates hh
      rw [hill_l2_coordinates_assemble] at hcoord
      exact congrArg Prod.fst hcoord
  · rintro ⟨B,hB,hI⟩
    refine ⟨hillComplexDiagonal B,?_,?_⟩
    · intro f
      change HillComplexGraphPair hq (hillL2Coordinates (hillComplexDiagonal B f))
        (hillL2Coordinates (f+(E:ℂ) • hillComplexDiagonal B f))
      rw [map_add,hill_l2_coordinates_real_smul,hill_complex_diagonal_coordinates]
      exact ⟨hB (hillL2Coordinates f).1,hB (hillL2Coordinates f).2⟩
    · intro p hp
      change HillComplexGraphPair hq (hillL2Coordinates p.1) (hillL2Coordinates p.2) at hp
      apply hill_l2_coordinates_injective
      rw [hill_complex_diagonal_coordinates,map_sub,hill_l2_coordinates_real_smul]
      exact Prod.ext (hI _ hp.1) (hI _ hp.2)

def hillComplexSpectrum {q : ℝ → ℝ} (hq : Continuous q) : Set ℂ := {z | ¬ HillComplexResolvent hq z}

theorem hill_complex_spectrum_identification {q : ℝ → ℝ} {L : ℝ}
    (hq : Continuous q) (hp : Function.Periodic q L) (hL : 0<L) :
    hillComplexSpectrum hq = {z : ℂ | z.im=0 ∧ (hillEnergyTrace q L hL hq hp z.re)^2≤4} := by
  ext z
  change (¬ HillComplexResolvent hq z) ↔ z.im=0 ∧ (hillEnergyTrace q L hL hq hp z.re)^2≤4
  by_cases hz : z.im=0
  · have he : z=(z.re : ℂ) := by apply Complex.ext <;> simp [hz]
    rw [he,hill_complex_real_resolvent_iff]
    simp only [Complex.ofReal_im,Complex.ofReal_re,true_and]
    rw [hill_real_resolvent_iff_gap (hillEnergyFrame q L hL hq hp z.re) hq hp hL,not_lt]
    rfl
  · exact ⟨fun hn => False.elim (hn (hill_complex_nonreal_resolvent hq hp hL hz)),fun h => False.elim (hz h.1)⟩


/-! S047: quantitative infrared control. The covariance is at worst
of order E^(-1/2) at a genuine lower band edge. No zero-mode
covariance is imposed at a Jordan edge. -/

theorem hill_elliptic_covariance_middle_abs {a b c d : ℝ}
    (hd : a*d-b*c=1) (he : (a+d)^2<4) :
    |spectralV a b d|=|d-a| /(4*Real.sqrt (spectralDelta a d)) := by
  have hb := spectral_b_ne hd he
  have hs := Real.sqrt_pos.2 (spectral_delta_pos he)
  unfold spectralV spectralU
  simp only [abs_div,abs_mul,abs_abs,abs_of_nonneg (show (0:ℝ)≤2 by norm_num),abs_of_nonneg (Real.sqrt_nonneg _)]
  field_simp [abs_ne_zero.mpr hb,hs.ne']; norm_num

theorem hill_infrared_discriminant_factor {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (he : (hillEnergyTrace q L hL hq hp 0)^2=4) :
    ∃ K : ℝ → ℝ, Continuous K ∧
      ∀ E, spectralDelta ((hillEnergyFrame q L hL hq hp E).y L)
        ((hillEnergyFrame q L hL hq hp E).r L)=E*K E := by
  let F := hillEnergyFrame q L hL hq hp 0
  let D := hillEnergyTrace q L hL hq hp
  let C := fun E => hillTraceCoefficient F (hillEnergyFrame q L hL hq hp E) L
  let K := fun E => -(C E*(D E+D 0))/4
  refine ⟨K,?_,?_⟩
  · exact (((hill_trace_coefficient_continuous F hL hq hp).mul
      ((hill_energy_trace_continuous hL hq hp).add continuous_const)).neg).div_const 4
  · intro E
    have hd : D E-D 0=E*C E := by
      have h := hill_mixed_trace_difference F (hillEnergyFrame q L hL hq hp E) L
      change D E-D 0=(E-0)*C E at h
      simpa only [sub_zero] using h
    change D 0^2=4 at he
    change 1-(D E/2)^2=E*K E
    dsimp [K]
    linear_combination -(D E+D 0)/4*hd-he/4

theorem hill_infrared_jordan_lower {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hb : Ici (0:ℝ) ⊆ hillRealSpectrum hq)
    (he : (hillEnergyTrace q L hL hq hp 0)^2=4)
    (hj : (hillEnergyFrame q L hL hq hp 0).z L≠0 ∨ (hillEnergyFrame q L hL hq hp 0).p L≠0) :
    ∃ μ : ℝ, 0 < μ ∧ (∀ᶠ E in 𝓝 (0:ℝ), 0 < E →
      μ * E ≤ spectralDelta ((hillEnergyFrame q L hL hq hp E).y L)
        ((hillEnergyFrame q L hL hq hp E).r L)) := by
  let F := hillEnergyFrame q L hL hq hp 0
  let D := hillEnergyTrace q L hL hq hp
  let C := fun E => hillTraceCoefficient F (hillEnergyFrame q L hL hq hp E) L
  let K := fun E => -(C E*(D E+D 0))/4
  have hC : Continuous C := hill_trace_coefficient_continuous F hL hq hp
  have hK : Continuous K := ((hC.mul ((hill_energy_trace_continuous hL hq hp).add continuous_const)).neg).div_const 4
  have hc0 : C 0≠0 := by
    change hillTraceCoefficient F F L≠0
    rw [hill_trace_coefficient_diagonal]
    exact hill_jordan_trace_coefficient_ne (hill_frame_det F L) he (hill_gram_positive F hL).1 (hill_gram_positive F hL).2 hj
  have hd0 : D 0+D 0≠0 := by
    change D 0^2=4 at he
    intro h
    nlinarith
  have hk0 : K 0≠0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hc0 hd0)) (by norm_num)
  let μ := |K 0| /2
  have hm : 0 < μ := div_pos (abs_pos.mpr hk0) (by norm_num)
  have hh : μ < |K 0| := by dsimp [μ]; linarith [abs_pos.mpr hk0]
  have hnear : ∀ᶠ E in 𝓝 (0:ℝ), μ < |K E| := hK.abs.continuousAt (Ioi_mem_nhds hh)
  refine ⟨μ,hm,?_⟩
  filter_upwards [hnear] with E hE hpos
  have hband := hb (show E∈Ici (0:ℝ) from hpos.le)
  rw [hill_real_spectrum_eq_discriminant hq hp hL] at hband
  change D E^2≤4 at hband
  have hdiff : D E-D 0=E*C E := by
    have h := hill_mixed_trace_difference F (hillEnergyFrame q L hL hq hp E) L
    change D E-D 0=(E-0)*C E at h
    simpa only [sub_zero] using h
  have he0 : D 0^2=4 := he
  have hfactor : 1-(D E/2)^2=E*K E := by
    dsimp [K]
    linear_combination -(D E+D 0)/4*hdiff-he0/4
  have hnonneg : 0≤E*K E := by rw [← hfactor]; nlinarith
  have hkp : 0≤K E := nonneg_of_mul_nonneg_right hnonneg hpos
  rw [abs_of_nonneg hkp] at hE
  change μ * E ≤ 1-(D E/2)^2
  rw [hfactor]
  nlinarith [mul_nonneg (sub_nonneg.mpr hE.le) hpos.le]

/-! An elementary bound for the three covariance components when the
spectral discriminant is bounded below linearly. -/
theorem hill_infrared_covariance_estimate {a b c d E μ M : ℝ}
    (hd : a*d-b*c=1) (hE : 0 < E) (hm : 0 < μ) (hM : 0<M)
    (hl : μ * E ≤ spectralDelta a d) (hb : abs (b) ≤ M) (hc : abs (c) ≤ M) (hv : abs (d-a) ≤ M) :
    Real.sqrt E* |spectralU a b d| ≤M/Real.sqrt μ ∧
    Real.sqrt E* |spectralV a b d| ≤M/Real.sqrt μ ∧
    Real.sqrt E* |spectralW a c d| ≤M/Real.sqrt μ := by
  have hδ := lt_of_lt_of_le (mul_pos hm hE) hl
  have ht : (a+d)^2<4 := by unfold spectralDelta at hδ; nlinarith
  have hs := Real.sqrt_pos.2 hδ
  have hsm := Real.sqrt_pos.2 hm
  have hsle := Real.sqrt_le_sqrt hl
  rw [Real.sqrt_mul hm.le] at hsle
  have haux (x r : ℝ) (hx : 0≤x) (hxM : x≤M) (hr : 1≤r) :
      Real.sqrt E*(x/(r*Real.sqrt (spectralDelta a d)))≤M/Real.sqrt μ := by
    have hrp : 0<r := by linarith
    have hden : 0<r*Real.sqrt (spectralDelta a d) := mul_pos hrp hs
    rw [← mul_div_assoc,div_le_div_iff₀ hden hsm]
    have h1 := mul_le_mul_of_nonneg_left hsle hx
    have h2 := mul_le_mul_of_nonneg_right hxM hs.le
    have h3 : M ≤ r * M := by
      calc
        M = 1 * M := by ring
        _ ≤ r * M := mul_le_mul_of_nonneg_right hr hM.le
    have h4 := mul_le_mul_of_nonneg_right h3 hs.le
    calc
      Real.sqrt E * x * Real.sqrt μ = x * (Real.sqrt μ * Real.sqrt E) := by ring
      _ ≤ x * Real.sqrt (spectralDelta a d) := h1
      _ ≤ M * Real.sqrt (spectralDelta a d) := h2
      _ ≤ M * (r * Real.sqrt (spectralDelta a d)) := by
        calc
          M * Real.sqrt (spectralDelta a d) ≤ (r * M) * Real.sqrt (spectralDelta a d) := h4
          _ = M * (r * Real.sqrt (spectralDelta a d)) := by ring
  have hu : 0 ≤ spectralU a b d := by unfold spectralU; positivity
  have hw : 0 ≤ spectralW a c d := by unfold spectralW; positivity
  rw [abs_of_nonneg hu,abs_of_nonneg hw,hill_elliptic_covariance_middle_abs hd ht]
  exact ⟨haux (abs b) 2 (abs_nonneg _) hb (by norm_num),
    haux (abs (d-a)) 4 (abs_nonneg _) hv (by norm_num),
    haux (abs c) 2 (abs_nonneg _) hc (by norm_num)⟩

/-! S048: the moving-base-point Dirichlet entry of the actual
monodromy. Its squared-eigenfunction equation and invariant follow
without an inverse-spectral hypothesis. -/
noncomputable def hillMovingDirichlet {q : ℝ → ℝ} {E : ℝ} (F : HillFrame q E) (L t : ℝ) : ℝ :=
  F.y t*F.z (t+L)-F.z t*F.y (t+L)

noncomputable def hillMovingQuadratic {q : ℝ → ℝ} {E : ℝ} (F : HillFrame q E) (L t : ℝ) : ℝ :=
  F.z L*F.y t^2+(F.r L-F.y L)*(F.y t*F.z t)-F.p L*F.z t^2

noncomputable def hillMovingQuadraticD {q : ℝ → ℝ} {E : ℝ} (F : HillFrame q E) (L t : ℝ) : ℝ :=
  (2*F.z L)*(F.y t*F.p t)+(F.r L-F.y L)*(F.p t*F.z t+F.y t*F.r t)-(2*F.p L)*(F.z t*F.r t)

noncomputable def hillMovingQuadraticDD {q : ℝ → ℝ} {E : ℝ} (F : HillFrame q E) (L t : ℝ) : ℝ :=
  2*(F.z L*F.p t^2+(F.r L-F.y L)*(F.p t*F.r t)-F.p L*F.r t^2)-2*(E+q t)*hillMovingQuadratic F L t

theorem hill_moving_dirichlet_quadratic {q : ℝ → ℝ} {E L : ℝ} (F : HillFrame q E)
    (hp : Function.Periodic q L) (t : ℝ) : hillMovingDirichlet F L t=hillMovingQuadratic F L t := by
  obtain ⟨hy,hz,_,_⟩ := hill_frame_period F hp t
  unfold hillMovingDirichlet hillMovingQuadratic
  rw [hy,hz]
  ring

theorem hill_moving_dirichlet_periodic {q : ℝ → ℝ} {E L : ℝ} (F : HillFrame q E)
    (hp : Function.Periodic q L) : Function.Periodic (hillMovingDirichlet F L) L := by
  intro t
  have h1 := hill_frame_period F hp t
  have h2 := hill_frame_period F hp (t+L)
  unfold hillMovingDirichlet
  rw [h2.1,h2.2.1]
  rw [h1.1,h1.2.1]
  linear_combination (F.z L*F.y t^2+(F.r L-F.y L)*(F.y t*F.z t)-F.p L*F.z t^2)*(hill_frame_det F L)

theorem hill_moving_dirichlet_resonance_zero {q : ℝ → ℝ} {E L s : ℝ} (F : HillFrame q E)
    (hp : Function.Periodic q L) (ha : F.y L=s) (hb : F.z L=0) (hc : F.p L=0) (hd : F.r L=s) (t : ℝ) :
    hillMovingDirichlet F L t=0 := by
  rw [hill_moving_dirichlet_quadratic F hp]
  simp [hillMovingQuadratic,ha,hb,hc,hd]

theorem hill_moving_quadratic_jet {q dq : ℝ → ℝ} {E L : ℝ} (F : HillFrame q E)
    (hq : ∀ t, HasDerivAt q (dq t) t) (t : ℝ) :
    HasDerivAt (hillMovingQuadratic F L) (hillMovingQuadraticD F L t) t ∧
    HasDerivAt (hillMovingQuadraticD F L) (hillMovingQuadraticDD F L t) t ∧
    HasDerivAt (hillMovingQuadraticDD F L)
      (-4*(E+q t)*hillMovingQuadraticD F L t-2*dq t*hillMovingQuadratic F L t) t := by
  have hy := F.first.1 t
  have hp := F.first.2 t
  have hz := F.second.1 t
  have hr := F.second.2 t
  have hc (c : ℝ) := hasDerivAt_const (x:=t) (c:=c)
  have h1 := (((hc (F.z L)).mul (hy.pow 2)).add
    ((hc (F.r L-F.y L)).mul (hy.mul hz))).sub ((hc (F.p L)).mul (hz.pow 2))
  have h1' : HasDerivAt (hillMovingQuadratic F L) (hillMovingQuadraticD F L t) t := by
    apply h1.congr_deriv
    unfold hillMovingQuadraticD
    ring
  have h2 := (((hc (2*F.z L)).mul (hy.mul hp)).add
    ((hc (F.r L-F.y L)).mul ((hp.mul hz).add (hy.mul hr)))).sub
    ((hc (2*F.p L)).mul (hz.mul hr))
  have h2' : HasDerivAt (hillMovingQuadraticD F L) (hillMovingQuadraticDD F L t) t := by
    apply h2.congr_deriv
    unfold hillMovingQuadraticDD hillMovingQuadratic
    ring
  have h3 := ((hc 2).mul ((((hc (F.z L)).mul (hp.pow 2)).add
    ((hc (F.r L-F.y L)).mul (hp.mul hr))).sub ((hc (F.p L)).mul (hr.pow 2)))).sub
    (((hc 2).mul ((hc E).add (hq t))).mul h1')
  refine ⟨h1',h2',?_⟩
  apply h3.congr_deriv
  unfold hillMovingQuadraticD hillMovingQuadratic
  simp only [Pi.mul_apply, Pi.add_apply]
  ring

theorem hill_moving_dirichlet_invariant {q : ℝ → ℝ} {E L : ℝ} (F : HillFrame q E) (t : ℝ) :
    (E+q t)*(hillMovingQuadratic F L t)^2+
      hillMovingQuadratic F L t*hillMovingQuadraticDD F L t/2-(hillMovingQuadraticD F L t)^2/4=
      spectralDelta (F.y L) (F.r L) := by
  have h := hill_quadratic_solution_invariant E (q t) (F.y t) (F.p t) (F.z t) (F.r t)
    (F.z L) ((F.r L-F.y L)/2) (-F.p L)
  dsimp only at h
  unfold hillMovingQuadraticDD hillMovingQuadraticD hillMovingQuadratic spectralDelta
  have ht := hill_frame_det F t
  have ht' : F.y t * F.r t - F.p t * F.z t = 1 := by
    linear_combination ht
  rw [ht'] at h
  norm_num only [one_pow, mul_one] at h
  linear_combination h+hill_frame_det F L

/-! S049: polynomial reduction of the actual moving Dirichlet function.
The analytic finite-gap division is a separate obligation. Once a
base-point independent factor has been removed, the conservation law
and the stationary differential equation follow from the actual frame. -/
theorem hill_reduced_dirichlet_invariant {q : ℝ → ℝ} {E L : ℝ} (F : HillFrame q E)
    (t h f g j : ℝ) (hh : h≠0)
    (hF : hillMovingQuadratic F L t=h*f)
    (hG : hillMovingQuadraticD F L t=h*g)
    (hJ : hillMovingQuadraticDD F L t=h*j) :
    (E+q t)*f^2+f*j/2-g^2/4=spectralDelta (F.y L) (F.r L)/h^2 := by
  have hi := hill_moving_dirichlet_invariant (L:=L) F t
  rw [hF,hG,hJ] at hi
  apply (eq_div_iff (pow_ne_zero 2 hh)).2
  linear_combination hi

open Polynomial in
theorem hill_reduced_dirichlet_stationary {q dq : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hqd : ∀ t, HasDerivAt q (dq t) t)
    (H : ℝ → ℝ) (P P1 P2 P3 : ℝ → ℝ[X])
    (S : Set ℝ) (hS : S.Infinite) (hH : ∀ E∈S, H E≠0)
    (hP : ∀ E t, hillMovingQuadratic (hillEnergyFrame q L hL hq hp E) L t=H E*(P t).eval E)
    (h1 : ∀ E t, HasDerivAt (fun x => (P x).eval E) ((P1 t).eval E) t)
    (h2 : ∀ E t, HasDerivAt (fun x => (P1 x).eval E) ((P2 t).eval E) t)
    (h3 : ∀ E t, HasDerivAt (fun x => (P2 x).eval E) ((P3 t).eval E) t) :
    ∀ t, P3 t+C 4*(X+C (q t))*P1 t+C (2*dq t)*P t=0 := by
  intro t
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply hS.mono
  intro E hE
  change (P3 t+C 4*(X+C (q t))*P1 t+C (2*dq t)*P t).eval E=0
  let F := hillEnergyFrame q L hL hq hp E
  have hj (x : ℝ) := hill_moving_quadratic_jet F hqd x (L:=L)
  have hg (x : ℝ) : hillMovingQuadraticD F L x=H E*(P1 x).eval E := by
    have hd := ((hasDerivAt_const (x:=x) (c:=H E)).mul (h1 E x))
    have hd' : HasDerivAt (hillMovingQuadratic F L) (H E*(P1 x).eval E) x := by
      have he : (fun s => H E*(P s).eval E)=hillMovingQuadratic F L := funext (fun s => (hP E s).symm)
      change HasDerivAt (fun s => H E*(P s).eval E) _ x at hd
      rw [he] at hd
      simpa only [zero_mul,zero_add] using hd
    exact (hj x).1.unique hd'
  have hk (x : ℝ) : hillMovingQuadraticDD F L x=H E*(P2 x).eval E := by
    have hd := ((hasDerivAt_const (x:=x) (c:=H E)).mul (h2 E x))
    have hd' : HasDerivAt (hillMovingQuadraticD F L) (H E*(P2 x).eval E) x := by
      have he : (fun s => H E*(P1 s).eval E)=hillMovingQuadraticD F L := funext (fun s => (hg s).symm)
      change HasDerivAt (fun s => H E*(P1 s).eval E) _ x at hd
      rw [he] at hd
      simpa only [zero_mul,zero_add] using hd
    exact (hj x).2.1.unique hd'
  have hd := ((hasDerivAt_const (x:=t) (c:=H E)).mul (h3 E t))
  have hd' : HasDerivAt (hillMovingQuadraticDD F L) (H E*(P3 t).eval E) t := by
    have he : (fun s => H E*(P2 s).eval E)=hillMovingQuadraticDD F L := funext (fun s => (hk s).symm)
    change HasDerivAt (fun s => H E*(P2 s).eval E) _ t at hd
    rw [he] at hd
    simpa only [zero_mul,zero_add] using hd
  have hz := (hj t).2.2.unique hd'
  rw [hg t,hP E t] at hz
  have hzero : H E*((P3 t).eval E+4*(E+q t)*(P1 t).eval E+2*dq t*(P t).eval E)=0 := by
    linear_combination -hz
  have he := (mul_eq_zero.mp hzero).resolve_left (hH E hE)
  simpa using he

/-! S050: the finite branch-point set excludes every double closed gap.
The bottom of the spectrum, when it is a genuine edge, is included. -/
def HillSimpleEdge {q : ℝ → ℝ} {L : ℝ} (hL : 0<L) (hq : Continuous q)
    (hp : Function.Periodic q L) (E : ℝ) : Prop :=
  (hillEnergyTrace q L hL hq hp E)^2=4 ∧
    ((hillEnergyFrame q L hL hq hp E).z L≠0 ∨ (hillEnergyFrame q L hL hq hp E).p L≠0)

theorem hill_simple_edges_finite {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hb : Ici (0:ℝ) ⊆ hillRealSpectrum hq) :
    {E | HillSimpleEdge hL hq hp E}.Finite := by
  obtain ⟨Q,_,hbound,_⟩ := hill_negative_gap_confinement hL hq hp hb
  apply (hill_trace_edges_finite (A:= -Q-1) (B:=0) hL hq hp).subset
  intro E hE
  obtain ⟨ht,hj⟩ := hE
  have hs : E∈hillRealSpectrum hq := by
    rw [hill_real_spectrum_eq_discriminant hq hp hL]
    exact ht.le
  have hneg : E≤0 := by
    by_contra hn
    have he : 0<E := lt_of_not_ge hn
    have hi := hill_interior_resonance_scalar hL hq hp ht (by
      filter_upwards [Ioi_mem_nhds he] with B hB
      have hh := hb (show B∈Ici (0:ℝ) from le_of_lt hB)
      rw [hill_real_spectrum_eq_discriminant hq hp hL] at hh
      exact hh)
    rcases hi with ⟨_,hz,hp',_⟩ | ⟨_,hz,hp',_⟩
    · exact hj.elim (fun h => h hz) (fun h => h hp')
    · exact hj.elim (fun h => h hz) (fun h => h hp')
  exact ⟨⟨(hbound hs).le,hneg⟩,ht⟩

open Polynomial in
theorem hill_simple_edge_polynomial_exists {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hb : Ici (0:ℝ) ⊆ hillRealSpectrum hq) :
    ∃ A : Finset ℝ, (∀ E, E∈A ↔ HillSimpleEdge hL hq hp E) ∧
      (hillEndpointPolynomial A).Monic ∧
      (∀ E, (hillEndpointPolynomial A).eval E=0 ↔ HillSimpleEdge hL hq hp E) ∧
      (∀ E : ℝ, 0<E → 0<(hillEndpointPolynomial A).eval E) := by
  classical
  let hfin := hill_simple_edges_finite hL hq hp hb
  let A := hfin.toFinset
  have hA (E : ℝ) : E∈A ↔ HillSimpleEdge hL hq hp E := by
    exact Set.Finite.mem_toFinset hfin
  refine ⟨A,hA,hill_endpoint_polynomial_monic A,?_,?_⟩
  · intro E
    exact (hill_endpoint_polynomial_root_iff A E).trans (hA E)
  · intro E hE
    rw [hill_endpoint_polynomial_eval]
    apply Finset.prod_pos
    intro e he
    have h := (hA e).mp he
    have he0 : e≤0 := by
      by_contra hn
      have hpos : 0<e := lt_of_not_ge hn
      have hi := hill_interior_resonance_scalar hL hq hp h.1 (by
        filter_upwards [Ioi_mem_nhds hpos] with B hB
        have hh := hb (show B∈Ici (0:ℝ) from le_of_lt hB)
        rw [hill_real_spectrum_eq_discriminant hq hp hL] at hh
        exact hh)
      rcases hi with ⟨_,hz,hp',_⟩ | ⟨_,hz,hp',_⟩
      · exact h.2.elim (fun h => h hz) (fun h => h hp')
      · exact h.2.elim (fun h => h hz) (fun h => h hp')
    linarith

/-! S051: infrared control for the actual canonical covariance,
including the scalar and the genuine Jordan possibilities at zero. -/
def HillInfraredBound (C : ℝ → ℝ × ℝ × ℝ) : Prop :=
  ∃ M : ℝ, 0<M ∧ ∀ᶠ E in 𝓝 (0:ℝ), 0<E →
    Real.sqrt E* |(C E).1| ≤M ∧ Real.sqrt E* |(C E).2.1| ≤M ∧ Real.sqrt E* |(C E).2.2| ≤M

theorem hill_infrared_of_continuous {C : ℝ → ℝ × ℝ × ℝ} (hC : ContinuousAt C 0) :
    HillInfraredBound C := by
  let M := |(C 0).1| + |(C 0).2.1| + |(C 0).2.2| + 1
  have hM : 0<M := by dsimp [M]; positivity
  have h1 : |(C 0).1| <M := by dsimp [M]; linarith [abs_nonneg (C 0).2.1,abs_nonneg (C 0).2.2]
  have h2 : |(C 0).2.1| <M := by dsimp [M]; linarith [abs_nonneg (C 0).1,abs_nonneg (C 0).2.2]
  have h3 : |(C 0).2.2| <M := by dsimp [M]; linarith [abs_nonneg (C 0).1,abs_nonneg (C 0).2.1]
  have ha : ∀ᶠ E in 𝓝 (0:ℝ), |(C E).1| <M := hC.fst.abs (Iio_mem_nhds h1)
  have hb : ∀ᶠ E in 𝓝 (0:ℝ), |(C E).2.1| <M := hC.snd.fst.abs (Iio_mem_nhds h2)
  have hc : ∀ᶠ E in 𝓝 (0:ℝ), |(C E).2.2| <M := hC.snd.snd.abs (Iio_mem_nhds h3)
  refine ⟨M,hM,?_⟩
  filter_upwards [ha,hb,hc,Iio_mem_nhds (show (0:ℝ)<1 by norm_num)] with E ha' hb' hc' hE _
  have hs : Real.sqrt E≤1 := by
    simpa using Real.sqrt_le_sqrt hE.le
  have hh (x : ℝ) (hx : |x| <M) : Real.sqrt E* |x| ≤M := by
    calc
      Real.sqrt E* |x| ≤1* |x| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
      _≤M := by simpa using hx.le
  exact ⟨hh _ ha',hh _ hb',hh _ hc'⟩

theorem hill_canonical_infrared_bound {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hb : Ici (0:ℝ) ⊆ hillRealSpectrum hq) : HillInfraredBound (hillCanonicalCovariance hL hq hp) := by
  let F := hillEnergyFrame q L hL hq hp
  let D := hillEnergyTrace q L hL hq hp
  have hband := hb (show (0:ℝ)∈Ici 0 from le_rfl)
  rw [hill_real_spectrum_eq_discriminant hq hp hL] at hband
  change D 0^2≤4 at hband
  rcases lt_or_eq_of_le hband with he | he
  · exact hill_infrared_of_continuous (hill_canonical_elliptic_continuous hL hq hp he)
  · by_cases hj : (F 0).z L≠0 ∨ (F 0).p L≠0
    · obtain ⟨m,hm,hnear⟩ := hill_infrared_jordan_lower hL hq hp hb he hj
      obtain ⟨ha,hz,hp',hr⟩ := hill_energy_endpoint_continuity hL hq hp
      let M := |(F 0).z L| + |(F 0).p L| + |(F 0).r L-(F 0).y L| + 1
      have hM : 0<M := by dsimp [M]; positivity
      have hzM : |(F 0).z L| <M := by dsimp [M]; linarith [abs_nonneg ((F 0).p L),abs_nonneg ((F 0).r L-(F 0).y L)]
      have hpM : |(F 0).p L| <M := by dsimp [M]; linarith [abs_nonneg ((F 0).z L),abs_nonneg ((F 0).r L-(F 0).y L)]
      have hdM : |(F 0).r L-(F 0).y L| <M := by dsimp [M]; linarith [abs_nonneg ((F 0).z L),abs_nonneg ((F 0).p L)]
      have hzN : ∀ᶠ E in 𝓝 (0:ℝ), |(F E).z L| <M := hz.abs.continuousAt (Iio_mem_nhds hzM)
      have hpN : ∀ᶠ E in 𝓝 (0:ℝ), |(F E).p L| <M := hp'.abs.continuousAt (Iio_mem_nhds hpM)
      have hdN : ∀ᶠ E in 𝓝 (0:ℝ), |(F E).r L-(F E).y L| <M := (hr.sub ha).abs.continuousAt (Iio_mem_nhds hdM)
      refine ⟨M/Real.sqrt m,div_pos hM (Real.sqrt_pos.2 hm),?_⟩
      filter_upwards [hnear,hzN,hpN,hdN] with E hN hz' hp'' hd' hE
      have hl := hN hE
      have hδ := lt_of_lt_of_le (mul_pos hm hE) hl
      have ht : (D E)^2<4 := by
        change 0<1-(D E/2)^2 at hδ
        nlinarith
      rw [hill_canonical_covariance_elliptic hL hq hp ht]
      exact hill_infrared_covariance_estimate (hill_frame_det (F E) L) hE hm hM hl hz'.le hp''.le hd'.le
    · have hz : (F 0).z L=0 := Classical.byContradiction (fun h => hj (Or.inl h))
      have hp0 : (F 0).p L=0 := Classical.byContradiction (fun h => hj (Or.inr h))
      have hdet := hill_frame_det (F 0) L
      change ((F 0).y L+(F 0).r L)^2=4 at he
      rw [hz,hp0] at hdet
      have ha : (F 0).y L=(F 0).r L := by nlinarith [sq_nonneg ((F 0).y L-(F 0).r L)]
      have hs : (F 0).y L^2=1 := by rw [← ha] at hdet; nlinarith
      exact hill_infrared_of_continuous (hill_canonical_scalar_continuous hL hq hp hs rfl hz hp0 ha.symm)

theorem hill_infrared_radial_majorant {C : ℝ → ℝ × ℝ × ℝ} (hC : HillInfraredBound C) :
    ∃ r M : ℝ, 0<r ∧ 0<M ∧ ∀ k∈Ioo 0 r,
      k^2* |(C (k^2)).1| ≤M*k ∧ k^2* |(C (k^2)).2.1| ≤M*k ∧ k^2* |(C (k^2)).2.2| ≤M*k := by
  obtain ⟨M,hM,hN⟩ := hC
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hN
  refine ⟨Real.sqrt δ,M,Real.sqrt_pos.2 hδ,hM,?_⟩
  intro k hk
  have hk0 : 0<k := hk.1
  have hs : k^2<δ := by nlinarith [Real.sq_sqrt hδ.le, mul_pos (sub_pos.mpr hk.2) (show 0<Real.sqrt δ+k by positivity)]
  have hmem : k^2∈Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (sq_nonneg _)]
    exact hs
  obtain ⟨h1,h2,h3⟩ := hball hmem (sq_pos_of_ne_zero hk0.ne')
  rw [Real.sqrt_sq_eq_abs,abs_of_pos hk0] at h1 h2 h3
  have hh (x : ℝ) (hx : k* |x| ≤M) : k^2* |x| ≤M*k := by
    nlinarith only [mul_le_mul_of_nonneg_right hx hk0.le]
  exact ⟨hh _ h1,hh _ h2,hh _ h3⟩

theorem hill_infrared_radial_integrable {C : ℝ → ℝ × ℝ × ℝ}
    (hC : ContinuousOn C (Ioi 0)) (hi : HillInfraredBound C) :
    ∃ r : ℝ, 0<r ∧
      IntegrableOn (fun k => k^2*(C (k^2)).1) (Ioo 0 r) ∧
      IntegrableOn (fun k => k^2*(C (k^2)).2.1) (Ioo 0 r) ∧
      IntegrableOn (fun k => k^2*(C (k^2)).2.2) (Ioo 0 r) := by
  obtain ⟨r,M,hr,hM,hbound⟩ := hill_infrared_radial_majorant hi
  have hcomp : ContinuousOn (fun k : ℝ => C (k^2)) (Ioo 0 r) :=
    hC.comp (continuous_id.pow 2).continuousOn (fun k hk => sq_pos_of_ne_zero (ne_of_gt hk.1))
  have hmajor : IntegrableOn (fun k : ℝ => M*k) (Ioo 0 r) :=
    ((continuous_const.mul continuous_id).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hh (f : ℝ → ℝ) (hf : ContinuousOn f (Ioo 0 r))
      (hb : ∀ k∈Ioo 0 r, k^2* |f k| ≤M*k) : IntegrableOn (fun k => k^2*f k) (Ioo 0 r) := by
    apply hmajor.mono' (((continuous_id.pow 2).continuousOn.mul hf).aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with k hk
    change ‖k^2*f k‖ ≤ M*k
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact hb k hk
  exact ⟨r,hr,hh _ hcomp.fst (fun k hk => (hbound k hk).1),
    hh _ hcomp.snd.fst (fun k hk => (hbound k hk).2.1),hh _ hcomp.snd.snd (fun k hk => (hbound k hk).2.2)⟩

theorem hill_canonical_infrared_radial_integrable {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hb : Ici (0:ℝ) ⊆ hillRealSpectrum hq) :
    let C := hillCanonicalCovariance hL hq hp
    ∃ r : ℝ, 0<r ∧ IntegrableOn (fun k => k^2*(C (k^2)).1) (Ioo 0 r) ∧
      IntegrableOn (fun k => k^2*(C (k^2)).2.1) (Ioo 0 r) ∧
      IntegrableOn (fun k => k^2*(C (k^2)).2.2) (Ioo 0 r) := by
  exact hill_infrared_radial_integrable (hill_canonical_positive_continuous hL hq hp hb)
    (hill_canonical_infrared_bound hL hq hp hb)

/-! S052: genuine local cancellation of each closed gap in the moving
Dirichlet function. The residual factor is strictly positive at the
resonance after the sign of the monodromy has been extracted. This is
not a replacement for the global entire-function product theorem. -/
theorem hill_moving_dirichlet_scalar_factor {q : ℝ → ℝ} {E L s : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) (hs : s^2=1)
    (ha : (hillEnergyFrame q L hL hq hp E).y L=s)
    (hb : (hillEnergyFrame q L hL hq hp E).z L=0)
    (hc : (hillEnergyFrame q L hL hq hp E).p L=0)
    (hd : (hillEnergyFrame q L hL hq hp E).r L=s) (t : ℝ) :
    ∃ K : ℝ → ℝ, Continuous K ∧ 0<K E ∧
      ∀ B, hillMovingDirichlet (hillEnergyFrame q L hL hq hp B) L t=s*(B-E)*K B := by
  let F := hillEnergyFrame q L hL hq hp E
  let G := hillEnergyFrame q L hL hq hp
  let X := fun B => hillMixedX F (G B) L
  let Y := fun B => hillMixedY F (G B) L
  let Z := fun B => hillMixedZ F (G B) L
  let K := fun B => Z B*((G B).y t)^2-2*Y B*(G B).y t*(G B).z t+X B*((G B).z t)^2
  obtain ⟨hX,hY,hZ⟩ := hill_mixed_covariance_continuous F hL hq hp
  obtain ⟨hy,_,hz,_⟩ := hill_periodic_family_joint q L hL.ne' hq hp
  have hy' : Continuous (fun B => (G B).y t) := hy.comp (continuous_id.prodMk continuous_const)
  have hz' : Continuous (fun B => (G B).z t) := hz.comp (continuous_id.prodMk continuous_const)
  have hK : Continuous K := ((hZ.mul (hy'.pow 2)).sub
    (((continuous_const.mul hY).mul hy').mul hz')).add (hX.mul (hz'.pow 2))
  obtain ⟨hx,hm,hz0⟩ := hill_mixed_covariance_diagonal (L:=L) F
  obtain ⟨hpos,hdet⟩ := hill_gram_positive F hL
  have h0 : 0<K E := by
    change 0<hillMixedZ F F L*(F.y t)^2-2*hillMixedY F F L*F.y t*F.z t+hillMixedX F F L*(F.z t)^2
    rw [hx,hm,hz0]
    let A := hillGramX F L
    let B := hillGramY F L
    let C := hillGramZ F L
    let y := F.y t
    let z := F.z t
    change 0<C*y^2-2*B*y*z+A*z^2
    have hd' : 0<A*C-B^2 := hdet
    have hA : 0<A := hpos
    have hf := hill_frame_det F t
    by_cases hy0 : y=0
    · have hzn : z≠0 := by
        intro h
        change F.y t=0 at hy0
        change F.z t=0 at h
        rw [hy0,h] at hf
        norm_num at hf
      rw [hy0]
      have hh := mul_pos hA (sq_pos_of_ne_zero hzn)
      nlinarith only [hh]
    · have hsq := mul_pos hd' (sq_pos_of_ne_zero hy0)
      have hiden : A*(C*y^2-2*B*y*z+A*z^2)=(A*z-B*y)^2+(A*C-B^2)*y^2 := by ring
      have hmul : 0<A*(C*y^2-2*B*y*z+A*z^2) := by rw [hiden]; linarith [sq_nonneg (A*z-B*y)]
      exact pos_of_mul_pos_right hmul hA.le
  refine ⟨K,hK,h0,?_⟩
  intro B
  obtain ⟨h1,h2,h3,h4⟩ := hill_scalar_edge_transfer F (G B) ha hb hc hd
  have hb' : (G B).z L=(s*(B-E))*Z B := by
    change s*(G B).z L=(B-E)*Z B at h3
    linear_combination s*h3-(G B).z L*hs
  have hc' : (G B).p L= -(s*(B-E))*X B := by
    change s*(G B).p L= -(B-E)*X B at h2
    linear_combination s*h2-(G B).p L*hs
  have hy' : (G B).r L-(G B).y L= -2*(s*(B-E))*Y B := by
    dsimp [Y,hillMixedY]
    linear_combination s*(h4-h1)-((G B).r L-(G B).y L)*hs
  rw [hill_moving_dirichlet_quadratic (G B) hp]
  unfold hillMovingQuadratic
  rw [hb',hc',hy']
  dsimp [K]
  ring

theorem hill_moving_dirichlet_scalar_derivative_ne {q : ℝ → ℝ} {E L s : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) (hs : s^2=1)
    (ha : (hillEnergyFrame q L hL hq hp E).y L=s)
    (hb : (hillEnergyFrame q L hL hq hp E).z L=0)
    (hc : (hillEnergyFrame q L hL hq hp E).p L=0)
    (hd : (hillEnergyFrame q L hL hq hp E).r L=s) (t : ℝ) :
    ∃ v : ℝ, v≠0 ∧ HasDerivAt
      (fun B => hillMovingDirichlet (hillEnergyFrame q L hL hq hp B) L t) v E := by
  obtain ⟨K,hK,hpos,hid⟩ := hill_moving_dirichlet_scalar_factor hL hq hp hs ha hb hc hd t
  have hs0 : s≠0 := by intro h; rw [h] at hs; norm_num at hs
  refine ⟨s*K E,mul_ne_zero hs0 hpos.ne',?_⟩
  apply hasDerivAt_iff_tendsto_slope.mpr
  have ht : Tendsto (fun B => s*K B) (𝓝[≠] E) (𝓝 (s*K E)) :=
    (continuous_const.mul hK).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with B hB
  have hne : B≠E := hB
  rw [slope_fun_def_field]
  change s*K B=(hillMovingDirichlet (hillEnergyFrame q L hL hq hp B) L t-
    hillMovingDirichlet (hillEnergyFrame q L hL hq hp E) L t)/(B-E)
  rw [hid B,hid E]
  field_simp [sub_ne_zero.mpr hne]; ring

end SAP

#print axioms SAP.hill_complex_coordinate_adjoint
#print axioms SAP.hill_coordinate_resolvent_iff
#print axioms SAP.hill_coordinate_spectrum_real_slice
#print axioms SAP.hill_scaled_covariance_discriminant
#print axioms SAP.hill_scaled_covariance_exact
#print axioms SAP.hill_mixed_covariance_diagonal
#print axioms SAP.hill_mixed_covariance_continuous
#print axioms SAP.hill_scalar_resonance_covariance_limit
#print axioms SAP.hill_gap_endpoint_trace
#print axioms SAP.hill_gapless_finite_bounded_gaps
#print axioms SAP.hill_kdv_coefficient_step
#print axioms SAP.hill_kdv_degree_two_coefficients
#print axioms SAP.hill_canonical_covariance_elliptic
#print axioms SAP.hill_canonical_covariance_scalar
#print axioms SAP.hill_canonical_scalar_continuous
#print axioms SAP.hill_energy_endpoint_continuity
#print axioms SAP.hill_canonical_elliptic_continuous
#print axioms SAP.hill_canonical_positive_continuous
#print axioms SAP.hill_canonical_positive_pure
#print axioms SAP.hill_l2_re_ae
#print axioms SAP.hill_l2_im_ae
#print axioms SAP.hill_l2_lift_ae
#print axioms SAP.hill_l2_assemble_ae
#print axioms SAP.hill_l2_coordinates_assemble
#print axioms SAP.hill_l2_assemble_coordinates
#print axioms SAP.hill_l2_coordinates_injective
#print axioms SAP.hill_l2_assemble_continuous
#print axioms SAP.hill_l2_coordinates_smul
#print axioms SAP.hill_complex_l2_graph_closed
#print axioms SAP.hill_complex_l2_graph_vertical
#print axioms SAP.hill_complex_l2_map_graph
#print axioms SAP.hill_complex_l2_map_closed
#print axioms SAP.hill_complex_l2_domain_dense
#print axioms SAP.hill_complex_l2_inner_coordinates
#print axioms SAP.hill_complex_l2_pair_symmetry
#print axioms SAP.hill_complex_l2_graph_adjoint
#print axioms SAP.hill_complex_l2_selfadjoint
#print axioms SAP.hill_complex_shift_imaginary_identity
#print axioms SAP.hill_complex_shift_lower
#print axioms SAP.hill_complex_shift_bound
#print axioms SAP.hill_complex_shift_antilipschitz
#print axioms SAP.hill_complex_shift_closed_range
#print axioms SAP.hill_complex_shift_nonreal_onto
#print axioms SAP.hill_kdv_polynomial_coeff_zero
#print axioms SAP.hill_kdv_polynomial_coeff_succ
#print axioms SAP.hill_kdv_polynomial_recursion
#print axioms SAP.hill_spectral_polynomial_eval
#print axioms SAP.hill_spectral_polynomial_constant
#print axioms SAP.hill_endpoint_polynomial_monic
#print axioms SAP.hill_endpoint_polynomial_eval
#print axioms SAP.hill_endpoint_polynomial_root_iff
#print axioms SAP.hill_complex_nonreal_resolvent
#print axioms SAP.hill_l2_coordinates_real_smul
#print axioms SAP.hill_l2_assemble_add
#print axioms SAP.hill_l2_assemble_complex_smul
#print axioms SAP.hill_coordinate_diagonal_commutes
#print axioms SAP.hill_complex_diagonal_coordinates
#print axioms SAP.hill_complex_real_resolvent_iff
#print axioms SAP.hill_complex_spectrum_identification
#print axioms SAP.hill_elliptic_covariance_middle_abs
#print axioms SAP.hill_infrared_discriminant_factor
#print axioms SAP.hill_infrared_jordan_lower
#print axioms SAP.hill_infrared_covariance_estimate
#print axioms SAP.hill_moving_dirichlet_quadratic
#print axioms SAP.hill_moving_dirichlet_periodic
#print axioms SAP.hill_moving_dirichlet_resonance_zero
#print axioms SAP.hill_moving_quadratic_jet
#print axioms SAP.hill_moving_dirichlet_invariant
#print axioms SAP.hill_reduced_dirichlet_invariant
#print axioms SAP.hill_reduced_dirichlet_stationary
#print axioms SAP.hill_simple_edges_finite
#print axioms SAP.hill_simple_edge_polynomial_exists
#print axioms SAP.hill_infrared_of_continuous
#print axioms SAP.hill_canonical_infrared_bound
#print axioms SAP.hill_infrared_radial_majorant
#print axioms SAP.hill_infrared_radial_integrable
#print axioms SAP.hill_canonical_infrared_radial_integrable
#print axioms SAP.hill_moving_dirichlet_scalar_factor
#print axioms SAP.hill_moving_dirichlet_scalar_derivative_ne

namespace SAP

/-! S053: normalized transport to an arbitrary base point. This is the
actual Dirichlet family, not an abstract candidate spectral polynomial. -/
noncomputable def hillRebasedFrame {q : ℝ → ℝ} {E : ℝ}
    (F : HillFrame q E) (t : ℝ) : HillFrame (fun x => q (x+t)) E := by
  have hy : HillSolution (fun x => q (x+t)) E (fun x => F.y (x+t)) (fun x => F.p (x+t)) := by
    constructor
    · intro x
      simpa [Function.comp_def] using (F.first.1 (x+t)).comp x ((hasDerivAt_id x).add_const t)
    · intro x
      simpa [Function.comp_def] using (F.first.2 (x+t)).comp x ((hasDerivAt_id x).add_const t)
  have hz : HillSolution (fun x => q (x+t)) E (fun x => F.z (x+t)) (fun x => F.r (x+t)) := by
    constructor
    · intro x
      simpa [Function.comp_def] using (F.second.1 (x+t)).comp x ((hasDerivAt_id x).add_const t)
    · intro x
      simpa [Function.comp_def] using (F.second.2 (x+t)).comp x ((hasDerivAt_id x).add_const t)
  refine ⟨_,_,_,_,hill_linear_solution hy hz (F.r t) (-F.p t),
    hill_linear_solution hy hz (-F.z t) (F.y t),?_,?_,?_,?_⟩
  · simp only [zero_add]
    linear_combination hill_frame_det F t
  · simp only [zero_add]
    ring
  · simp only [zero_add]
    ring
  · simp only [zero_add]
    linear_combination hill_frame_det F t

theorem hill_rebased_dirichlet {q : ℝ → ℝ} {E : ℝ} (F : HillFrame q E) (L t : ℝ) :
    (hillRebasedFrame F t).z L=hillMovingDirichlet F L t := by
  change -F.z t*F.y (L+t)+F.y t*F.z (L+t)=_
  unfold hillMovingDirichlet
  rw [add_comm L t]
  ring

theorem hill_rebased_trace {q : ℝ → ℝ} {E L : ℝ} (F : HillFrame q E)
    (hp : Function.Periodic q L) (t : ℝ) :
    (hillRebasedFrame F t).y L+(hillRebasedFrame F t).r L=F.y L+F.r L := by
  change F.r t*F.y (L+t)+(-F.p t)*F.z (L+t)+
    ((-F.z t)*F.p (L+t)+F.y t*F.r (L+t))=_
  rw [add_comm L t]
  obtain ⟨hy,hz,hp',hr⟩ := hill_frame_period F hp t
  rw [hy,hz,hp',hr]
  linear_combination (F.y L+F.r L)*(hill_frame_det F t)

theorem hill_dirichlet_zero_trace_bound {q : ℝ → ℝ} {E L : ℝ} (F : HillFrame q E)
    (hp : Function.Periodic q L) (t : ℝ) (hz : hillMovingDirichlet F L t=0) :
    4≤(F.y L+F.r L)^2 := by
  let G := hillRebasedFrame F t
  have hG : G.z L=0 := (hill_rebased_dirichlet F L t).trans hz
  have hd := hill_frame_det G L
  rw [hG,zero_mul,sub_zero] at hd
  rw [← hill_rebased_trace F hp t]
  change 4≤(G.y L+G.r L)^2
  nlinarith only [hd,sq_nonneg (G.y L-G.r L)]

/-- A scalar monodromy is the common zero locus removed from the actual
Dirichlet divisor, independently of the base point. -/
def HillClosedResonance {q : ℝ → ℝ} {L : ℝ} (hL : 0<L) (hq : Continuous q)
    (hp : Function.Periodic q L) (E : ℝ) : Prop :=
  let F := hillEnergyFrame q L hL hq hp E
  ∃ s : ℝ, s^2=1 ∧ F.y L=s ∧ F.z L=0 ∧ F.p L=0 ∧ F.r L=s

theorem hill_closed_resonance_dirichlet_zero {q : ℝ → ℝ} {L E : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hr : HillClosedResonance hL hq hp E) (t : ℝ) :
    hillMovingDirichlet (hillEnergyFrame q L hL hq hp E) L t=0 := by
  obtain ⟨s,_,ha,hb,hc,hd⟩ := hr
  exact hill_moving_dirichlet_resonance_zero _ hp ha hb hc hd t

theorem hill_positive_dirichlet_zero_iff {q : ℝ → ℝ} {L E : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hb : Ici (0:ℝ) ⊆ hillRealSpectrum hq) (hE : 0<E) (t : ℝ) :
    hillMovingDirichlet (hillEnergyFrame q L hL hq hp E) L t=0 ↔
      HillClosedResonance hL hq hp E := by
  constructor
  · intro hz
    have hlo := hill_dirichlet_zero_trace_bound _ hp t hz
    have hall : ∀ B : ℝ, 0≤B → (hillEnergyTrace q L hL hq hp B)^2≤4 := by
      intro B hB
      have hs := hb (show B∈Ici (0:ℝ) from hB)
      rw [hill_real_spectrum_eq_discriminant hq hp hL] at hs
      exact hs
    have he : (hillEnergyTrace q L hL hq hp E)^2=4 := le_antisymm (hall E hE.le) hlo
    have hn : ∀ᶠ B in 𝓝 E, (hillEnergyTrace q L hL hq hp B)^2≤4 := by
      filter_upwards [Ioi_mem_nhds hE] with B hB
      exact hall B (le_of_lt hB)
    rcases hill_interior_resonance_scalar hL hq hp he hn with h | h
    · exact ⟨1,by norm_num,h⟩
    · exact ⟨-1,by norm_num,h⟩
  · intro h
    exact hill_closed_resonance_dirichlet_zero hL hq hp h t

/-! S054: all real Dirichlet zeros are simple, including the movable
ones inside the open gaps. The factor and its nonzero value are obtained
from the mixed Wronskian, rather than assumed as analytic data. -/
theorem hill_dirichlet_endpoint_factor {q : ℝ → ℝ} {L E : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hz : (hillEnergyFrame q L hL hq hp E).z L=0) :
    ∃ K : ℝ → ℝ, Continuous K ∧ K E≠0 ∧
      ∀ B, (hillEnergyFrame q L hL hq hp B).z L=(B-E)*K B := by
  let F := hillEnergyFrame q L hL hq hp E
  let G := hillEnergyFrame q L hL hq hp
  let K := fun B => (∫ x in 0..L, F.z x*(G B).z x)/F.r L
  have hd := hill_frame_det F L
  change F.z L=0 at hz
  rw [hz,zero_mul,sub_zero] at hd
  have hr : F.r L≠0 := by
    intro h
    rw [h,mul_zero] at hd
    norm_num at hd
  obtain ⟨_,_,hj,_⟩ := hill_periodic_family_joint q L hL.ne' hq hp
  have hZ : Continuous (Function.uncurry (fun B x => (G B).z x)) := hj
  have hK : Continuous K := (hill_mixed_integral_continuous
    (hill_frame_positions_continuous F).2 hZ L).div_const _
  have hpos : 0<hillGramZ F L := by
    simpa using hill_gram_quadratic_pos F hL 0 1 (Or.inr (by norm_num))
  refine ⟨K,hK,div_ne_zero ?_ hr,?_⟩
  · change (∫ x in 0..L,F.z x*F.z x)≠0
    have hEq : (∫ x in 0..L,F.z x*F.z x)=hillGramZ F L := by
      unfold hillGramZ
      apply intervalIntegral.integral_congr
      intro x _
      ring
    rw [hEq]
    exact hpos.ne'
  · intro B
    have hm := (hill_mixed_frame_transfer F (G B) L).2.2.1
    rw [hz,zero_mul,sub_zero] at hm
    change (G B).z L=(B-E)*K B
    dsimp only [K]
    rw [← mul_div_assoc]
    apply (eq_div_iff hr).2
    linear_combination hm

theorem hill_moving_dirichlet_general_factor {q : ℝ → ℝ} {L E : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) (t : ℝ)
    (hz : hillMovingDirichlet (hillEnergyFrame q L hL hq hp E) L t=0) :
    ∃ K : ℝ → ℝ, Continuous K ∧ K E≠0 ∧
      ∀ B, hillMovingDirichlet (hillEnergyFrame q L hL hq hp B) L t=(B-E)*K B := by
  let Q := fun x : ℝ => q (x+t)
  have hQ : Continuous Q := hq.comp (continuous_id.add continuous_const)
  have hP : Function.Periodic Q L := by
    intro x
    change q (x+L+t)=q (x+t)
    rw [show x+L+t=x+t+L by ring, hp (x+t)]
  have he (B : ℝ) : (hillEnergyFrame Q L hL hQ hP B).z L=
      hillMovingDirichlet (hillEnergyFrame q L hL hq hp B) L t := by
    have ha := (hill_frames_agree (hillEnergyFrame Q L hL hQ hP B)
      (hillRebasedFrame (hillEnergyFrame q L hL hq hp B) t)).2.2.1
    rw [ha]
    exact hill_rebased_dirichlet _ L t
  obtain ⟨K,hK,hne,hid⟩ := hill_dirichlet_endpoint_factor hL hQ hP ((he E).trans hz)
  exact ⟨K,hK,hne,fun B => (he B).symm.trans (hid B)⟩

theorem hill_moving_dirichlet_general_derivative_ne {q : ℝ → ℝ} {L E : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) (t : ℝ)
    (hz : hillMovingDirichlet (hillEnergyFrame q L hL hq hp E) L t=0) :
    ∃ v : ℝ, v≠0 ∧ HasDerivAt
      (fun B => hillMovingDirichlet (hillEnergyFrame q L hL hq hp B) L t) v E := by
  obtain ⟨K,hK,hne,hid⟩ := hill_moving_dirichlet_general_factor hL hq hp t hz
  refine ⟨K E,hne,?_⟩
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply (hK.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with B hB
  have hne' : B≠E := hB
  rw [slope_fun_def_field]
  change K B=(hillMovingDirichlet (hillEnergyFrame q L hL hq hp B) L t-
    hillMovingDirichlet (hillEnergyFrame q L hL hq hp E) L t)/(B-E)
  rw [hid B,hz,sub_zero]
  field_simp [sub_ne_zero.mpr hne']

theorem hill_moving_dirichlet_energy_continuous {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) (t : ℝ) :
    Continuous (fun B => hillMovingDirichlet (hillEnergyFrame q L hL hq hp B) L t) := by
  obtain ⟨hy,_,hz,_⟩ := hill_periodic_family_joint q L hL.ne' hq hp
  have hY (x : ℝ) : Continuous (fun B => (hillEnergyFrame q L hL hq hp B).y x) :=
    hy.comp (continuous_id.prodMk continuous_const)
  have hZ (x : ℝ) : Continuous (fun B => (hillEnergyFrame q L hL hq hp B).z x) :=
    hz.comp (continuous_id.prodMk continuous_const)
  exact ((hY t).mul (hZ (t+L))).sub ((hZ t).mul (hY (t+L)))

theorem hill_moving_dirichlet_zero_isolated {q : ℝ → ℝ} {L E : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) (t : ℝ)
    (hz : hillMovingDirichlet (hillEnergyFrame q L hL hq hp E) L t=0) :
    ∀ᶠ B in 𝓝[≠] E, hillMovingDirichlet (hillEnergyFrame q L hL hq hp B) L t≠0 := by
  obtain ⟨K,hK,hne,hid⟩ := hill_moving_dirichlet_general_factor hL hq hp t hz
  have hn : ∀ᶠ B in 𝓝 E, K B≠0 := hK.continuousAt (isOpen_ne.mem_nhds hne)
  filter_upwards [hn.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with B hB he
  have he' : B≠E := he
  rw [hid B]
  exact mul_ne_zero (sub_ne_zero.mpr he') hB

theorem hill_moving_dirichlet_zeros_finite {q : ℝ → ℝ} {L A B : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) (t : ℝ) :
    {E∈Icc A B | hillMovingDirichlet (hillEnergyFrame q L hL hq hp E) L t=0}.Finite := by
  let D := fun E => hillMovingDirichlet (hillEnergyFrame q L hL hq hp E) L t
  let K := Icc A B
  let S := {E : ℝ | D E≠0}
  have hs : S∈Filter.codiscreteWithin K := by
    apply codiscreteWithin_iff_locallyFiniteComplementWithin.mpr
    intro z _
    by_cases hz : D z=0
    · have hi : S∈𝓝[≠] z := hill_moving_dirichlet_zero_isolated hL hq hp t hz
      obtain ⟨U,hU,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hi
      refine ⟨U,hU,(Set.finite_singleton z).subset ?_⟩
      intro x hx
      by_contra hne
      exact hx.2.2 (hsub ⟨hx.1,hne⟩)
    · have hcont : Continuous D := hill_moving_dirichlet_energy_continuous hL hq hp t
      have hS : S∈𝓝 z := hcont.continuousAt (isOpen_ne.mem_nhds hz)
      refine ⟨S,hS,Set.finite_empty.subset ?_⟩
      intro x hx
      exact (hx.2.2 hx.1).elim
  have hf := (isCompact_Icc : IsCompact K).finite_sdiff_of_mem_codiscreteWithin hs
  convert hf using 1
  ext x
  simp [S,D]

/-! S055: a common uniform lower bound on every translated Dirichlet
spectrum and an actual finite movable divisor. -/
theorem hill_dirichlet_endpoint_lower {q : ℝ → ℝ} {E L Q : ℝ}
    (F : HillFrame q E) (hL : 0<L) (hq : Continuous q)
    (hQ : ∀ x, q x≤Q) (hz : F.z L=0) : -Q≤E := by
  have hj : HillJet2 F.z F.r (fun x => -(E+q x)*F.z x) :=
    ⟨F.second.1,F.second.2,((continuous_const.add hq).neg).mul (hill_frame_positions_continuous F).2⟩
  have h := hill_energy_form_lower hj hq hL.le F.z0 hz hQ
  have he : (fun x => F.z x*hillDifferential q F.z x)=(fun x => E*(F.z x)^2) := by
    funext x
    rw [hill_differential_eigen F.second x]
    ring
  rw [he,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
  have hpos : 0<hillGramZ F L := by
    simpa using hill_gram_quadratic_pos F hL 0 1 (Or.inr (by norm_num))
  change -Q*hillGramZ F L≤E*hillGramZ F L at h
  exact le_of_mul_le_mul_right h hpos

theorem hill_moving_dirichlet_lower {q : ℝ → ℝ} {E L Q : ℝ}
    (F : HillFrame q E) (hL : 0<L) (hq : Continuous q)
    (hQ : ∀ x, q x≤Q) (t : ℝ) (hz : hillMovingDirichlet F L t=0) : -Q≤E :=
  hill_dirichlet_endpoint_lower (hillRebasedFrame F t) hL
    (hq.comp (continuous_id.add continuous_const)) (fun x => hQ (x+t))
    ((hill_rebased_dirichlet F L t).trans hz)

theorem hill_movable_dirichlet_divisor_finite {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hb : Ici (0:ℝ) ⊆ hillRealSpectrum hq) :
    ∃ Q : ℝ, 0≤Q ∧ ∀ t : ℝ,
      {E | hillMovingDirichlet (hillEnergyFrame q L hL hq hp E) L t=0 ∧
          ¬ HillClosedResonance hL hq hp E} ⊆ Icc (-Q) 0 ∧
      {E | hillMovingDirichlet (hillEnergyFrame q L hL hq hp E) L t=0 ∧
          ¬ HillClosedResonance hL hq hp E}.Finite := by
  obtain ⟨Q,hQ,hbound⟩ := hill_periodic_potential_bound q L hL.ne' hq hp
  refine ⟨Q,hQ,?_⟩
  intro t
  have hsub : {E | hillMovingDirichlet (hillEnergyFrame q L hL hq hp E) L t=0 ∧
      ¬ HillClosedResonance hL hq hp E} ⊆ Icc (-Q) 0 := by
    intro E hE
    refine ⟨hill_moving_dirichlet_lower _ hL hq (fun x => (le_abs_self _).trans (hbound x)) t hE.1,?_⟩
    by_contra h
    exact hE.2 ((hill_positive_dirichlet_zero_iff hL hq hp hb (lt_of_not_ge h) t).1 hE.1)
  refine ⟨hsub,(hill_moving_dirichlet_zeros_finite (A:= -Q) (B:=0) hL hq hp t).subset ?_⟩
  intro E hE
  exact ⟨hsub hE,hE.1⟩

open Polynomial in
theorem hill_movable_dirichlet_polynomial_exists {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hb : Ici (0:ℝ) ⊆ hillRealSpectrum hq) (t : ℝ) :
    ∃ A : Finset ℝ, (∀ E, E∈A ↔
        hillMovingDirichlet (hillEnergyFrame q L hL hq hp E) L t=0 ∧
        ¬ HillClosedResonance hL hq hp E) ∧
      (hillEndpointPolynomial A).Monic ∧
      (∀ E, (hillEndpointPolynomial A).eval E=0 ↔
        hillMovingDirichlet (hillEnergyFrame q L hL hq hp E) L t=0 ∧
        ¬ HillClosedResonance hL hq hp E) := by
  classical
  obtain ⟨_,_,hQ⟩ := hill_movable_dirichlet_divisor_finite hL hq hp hb
  let hf := (hQ t).2
  let A := hf.toFinset
  have hA (E : ℝ) : E∈A ↔
      hillMovingDirichlet (hillEnergyFrame q L hL hq hp E) L t=0 ∧
      ¬ HillClosedResonance hL hq hp E := Set.Finite.mem_toFinset hf
  refine ⟨A,hA,hill_endpoint_polynomial_monic A,?_⟩
  intro E
  exact (hill_endpoint_polynomial_root_iff A E).trans (hA E)

/-! S056: the complex-energy fundamental system on the actual real time
axis. We reuse the previously proved bounded linear continuation theorem
in the complex matrix algebra, without postulating complex eigenfunctions. -/
open scoped Matrix.Norms.L2Operator

abbrev HillComplexMatrix := Matrix (Fin 2) (Fin 2) ℂ

def HillComplexODESolution (q : ℝ → ℝ) (E : ℂ) (y p : ℝ → ℂ) : Prop :=
  (∀ t, HasDerivAt y (p t) t) ∧
  (∀ t, HasDerivAt p (-(E+(q t : ℂ))*y t) t)

structure HillComplexEnergyFrame (q : ℝ → ℝ) (E : ℂ) where
  y : ℝ → ℂ
  p : ℝ → ℂ
  z : ℝ → ℂ
  r : ℝ → ℂ
  first : HillComplexODESolution q E y p
  second : HillComplexODESolution q E z r
  y0 : y 0=1
  p0 : p 0=0
  z0 : z 0=0
  r0 : r 0=1

noncomputable def hillComplexGenerator (q : ℝ → ℝ) (E : ℂ) (t : ℝ) : HillComplexMatrix :=
  fun i j => if i=0 then (if j=1 then 1 else 0)
    else (if j=0 then -(E+(q t : ℂ)) else 0)

theorem hill_complex_generator_continuous (q : ℝ → ℝ) (E : ℂ) (hq : Continuous q) :
    Continuous (hillComplexGenerator q E) := by
  let A : HillComplexMatrix := fun i j => if i=0 ∧ j=1 then 1 else 0
  let B : HillComplexMatrix := fun i j => if i=1 ∧ j=0 then 1 else 0
  have he : hillComplexGenerator q E=(fun t => A+(-(E+(q t : ℂ))) • B) := by
    funext t
    apply Matrix.ext
    intro i j
    change hillComplexGenerator q E t i j=A i j+(-(E+(q t : ℂ)))*B i j
    fin_cases i <;> fin_cases j <;> simp [hillComplexGenerator,A,B]
  rw [he]
  exact continuous_const.add ((continuous_const.add (Complex.continuous_ofReal.comp hq)).neg.smul continuous_const)

theorem hill_complex_generator_bound (q : ℝ → ℝ) (E : ℂ) (L : ℝ) (hL : L≠0)
    (hq : Continuous q) (hp : Function.Periodic q L) :
    ∃ K : ℝ≥0, ∀ t, ‖hillComplexGenerator q E t‖≤K := by
  have hp' : Function.Periodic (hillComplexGenerator q E) L := by
    intro t
    unfold hillComplexGenerator
    rw [hp t]
  have hb := hp'.isBounded_of_continuous hL (hill_complex_generator_continuous q E hq)
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : HillComplexMatrix)).mp hb
  refine ⟨⟨max R 0,le_max_right _ _⟩,?_⟩
  intro t
  have he := hR (Set.mem_range_self t)
  exact le_trans (by simpa [Metric.mem_closedBall,dist_zero_right] using he) (le_max_left _ _)

noncomputable def hillComplexEntry (i j : Fin 2) : HillComplexMatrix →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A i j
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

theorem hill_complex_matrix_entry_derivative (q : ℝ → ℝ) (E : ℂ)
    (U : ℝ → HillComplexMatrix)
    (hU : ∀ t, HasDerivAt U (hillComplexGenerator q E t*U t) t)
    (t : ℝ) (i j : Fin 2) :
    HasDerivAt (fun u => U u i j) ((hillComplexGenerator q E t*U t) i j) t :=
  (hillComplexEntry i j).hasFDerivAt.comp_hasDerivAt t (hU t)

theorem hill_complex_matrix_column (q : ℝ → ℝ) (E : ℂ) (U : ℝ → HillComplexMatrix)
    (hU : ∀ t, HasDerivAt U (hillComplexGenerator q E t*U t) t) (j : Fin 2) :
    HillComplexODESolution q E (fun t => U t 0 j) (fun t => U t 1 j) := by
  constructor
  · intro t
    have h := hill_complex_matrix_entry_derivative q E U hU t 0 j
    simpa [hillComplexGenerator,Matrix.mul_apply,Fin.sum_univ_two] using h
  · intro t
    have h := hill_complex_matrix_entry_derivative q E U hU t 1 j
    simpa [hillComplexGenerator,Matrix.mul_apply,Fin.sum_univ_two] using h

theorem hill_complex_energy_frame_exists (q : ℝ → ℝ) (E : ℂ) (L : ℝ) (hL : L≠0)
    (hq : Continuous q) (hp : Function.Periodic q L) : Nonempty (HillComplexEnergyFrame q E) := by
  obtain ⟨K,hK⟩ := hill_complex_generator_bound q E L hL hq hp
  obtain ⟨U,h0,hU⟩ := hill_linear_global (hillComplexGenerator q E) K
    (hill_complex_generator_continuous q E hq) hK 0 (1 : HillComplexMatrix)
  refine ⟨⟨fun t => U t 0 0,fun t => U t 1 0,fun t => U t 0 1,fun t => U t 1 1,
    hill_complex_matrix_column q E U hU 0,hill_complex_matrix_column q E U hU 1,?_,?_,?_,?_⟩⟩
  all_goals simp [h0]

noncomputable def hillComplexEnergyFrame (q : ℝ → ℝ) (L : ℝ) (hL : 0<L)
    (hq : Continuous q) (hp : Function.Periodic q L) (E : ℂ) : HillComplexEnergyFrame q E :=
  Classical.choice (hill_complex_energy_frame_exists q E L hL.ne' hq hp)

theorem hill_complex_ode_wronskian {q : ℝ → ℝ} {E : ℂ} {y p z r : ℝ → ℂ}
    (h : HillComplexODESolution q E y p) (g : HillComplexODESolution q E z r) (s t : ℝ) :
    y s*r s-p s*z s=y t*r t-p t*z t := by
  have hd (x : ℝ) : HasDerivAt (fun x => y x*r x-p x*z x) 0 x :=
    (((h.1 x).mul (g.2 x)).sub ((h.2 x).mul (g.1 x))).congr_deriv (by ring)
  exact is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) s t

theorem hill_complex_ode_frame_det {q : ℝ → ℝ} {E : ℂ} (F : HillComplexEnergyFrame q E) (t : ℝ) :
    F.y t*F.r t-F.z t*F.p t=1 := by
  have h := hill_complex_ode_wronskian F.first F.second 0 t
  rw [F.y0,F.p0,F.z0,F.r0] at h
  linear_combination -h

theorem hill_complex_ode_coordinates {q : ℝ → ℝ} {E : ℂ} (F : HillComplexEnergyFrame q E)
    {y p : ℝ → ℂ} (h : HillComplexODESolution q E y p) (t : ℝ) :
    y t=y 0*F.y t+p 0*F.z t ∧ p t=y 0*F.p t+p 0*F.r t := by
  have ha := hill_complex_ode_wronskian h F.second 0 t
  have hb := hill_complex_ode_wronskian F.first h 0 t
  rw [F.z0,F.r0] at ha
  rw [F.y0,F.p0] at hb
  have ha' : y 0=y t*F.r t-p t*F.z t := by linear_combination ha
  have hb' : p 0=F.y t*p t-F.p t*y t := by linear_combination hb
  rw [ha',hb']
  exact ⟨by linear_combination -y t*(hill_complex_ode_frame_det F t),
    by linear_combination -p t*(hill_complex_ode_frame_det F t)⟩

theorem hill_complex_ode_linear_solution {q : ℝ → ℝ} {E : ℂ} {y p z r : ℝ → ℂ}
    (h : HillComplexODESolution q E y p) (g : HillComplexODESolution q E z r) (A B : ℂ) :
    HillComplexODESolution q E (fun t => A*y t+B*z t) (fun t => A*p t+B*r t) := by
  constructor
  · intro t
    exact ((h.1 t).const_mul A).add ((g.1 t).const_mul B)
  · intro t
    exact (((h.2 t).const_mul A).add ((g.2 t).const_mul B)).congr_deriv (by ring)

theorem hill_real_solution_complex_lift {q : ℝ → ℝ} {E : ℝ} {y p : ℝ → ℝ}
    (h : HillSolution q E y p) : HillComplexODESolution q (E : ℂ)
      (fun t => (y t : ℂ)) (fun t => (p t : ℂ)) := by
  constructor
  · intro t
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (h.1 t)
  · intro t
    have hd := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (h.2 t)
    exact hd.congr_deriv (by
      change ((-(E + q t) * y t : ℝ) : ℂ) =
        -((E : ℂ) + (q t : ℂ)) * (y t : ℂ)
      push_cast
      rfl)

theorem hill_complex_energy_frame_real_restriction {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) (E t : ℝ) :
    let F := hillEnergyFrame q L hL hq hp E
    let G := hillComplexEnergyFrame q L hL hq hp (E : ℂ)
    G.y t=(F.y t : ℂ) ∧ G.p t=(F.p t : ℂ) ∧
      G.z t=(F.z t : ℂ) ∧ G.r t=(F.r t : ℂ) := by
  let F := hillEnergyFrame q L hL hq hp E
  let G := hillComplexEnergyFrame q L hL hq hp (E : ℂ)
  have h1 := hill_complex_ode_coordinates G (hill_real_solution_complex_lift F.first) t
  have h2 := hill_complex_ode_coordinates G (hill_real_solution_complex_lift F.second) t
  have h1' : (F.y t : ℂ)=G.y t ∧ (F.p t : ℂ)=G.p t := by
    simpa [F.y0,F.p0] using h1
  have h2' : (F.z t : ℂ)=G.z t ∧ (F.r t : ℂ)=G.r t := by
    simpa [F.z0,F.r0] using h2
  exact ⟨h1'.1.symm,h1'.2.symm,h2'.1.symm,h2'.2.symm⟩

/-! S057: no nonreal zeros of either spectral entire-function candidate.
The flux argument is on actual complex solutions with real potentials. -/
theorem hill_complex_solution_components {q : ℝ → ℝ} {E : ℂ} {y p : ℝ → ℂ}
    (h : HillComplexODESolution q E y p) (t : ℝ) :
    HasDerivAt (fun x => (y x).re) (p t).re t ∧
    HasDerivAt (fun x => (y x).im) (p t).im t ∧
    HasDerivAt (fun x => (p x).re) (-(E.re+q t)*(y t).re+E.im*(y t).im) t ∧
    HasDerivAt (fun x => (p x).im) (-(E.re+q t)*(y t).im-E.im*(y t).re) t := by
  refine ⟨Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (h.1 t),
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (h.1 t),?_,?_⟩
  · have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (h.2 t)
    apply hd.congr_deriv
    change (-(E+(q t : ℂ))*y t).re=_
    simp [Complex.mul_re,Complex.add_re,Complex.add_im,Complex.neg_re,Complex.neg_im]
  · have hd := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (h.2 t)
    apply hd.congr_deriv
    change (-(E+(q t : ℂ))*y t).im=_
    simp [Complex.mul_im,Complex.add_re,Complex.add_im,Complex.neg_re,Complex.neg_im]
    ring

noncomputable def hillComplexFlux (y p : ℝ → ℂ) (t : ℝ) : ℝ :=
  (y t).re*(p t).im-(y t).im*(p t).re

noncomputable def hillComplexMass (y : ℝ → ℂ) (t : ℝ) : ℝ := (y t).re^2+(y t).im^2

theorem hill_complex_flux_derivative {q : ℝ → ℝ} {E : ℂ} {y p : ℝ → ℂ}
    (h : HillComplexODESolution q E y p) (t : ℝ) :
    HasDerivAt (hillComplexFlux y p) (-E.im*hillComplexMass y t) t := by
  obtain ⟨ha,hb,hc,hd⟩ := hill_complex_solution_components h t
  apply ((ha.mul hd).sub (hb.mul hc)).congr_deriv
  unfold hillComplexMass
  ring

theorem hill_complex_mass_integral_positive {q : ℝ → ℝ} {E : ℂ} {y p : ℝ → ℂ} {L : ℝ}
    (h : HillComplexODESolution q E y p) (hL : 0<L) (hn : y 0≠0 ∨ p 0≠0) :
    0<(∫ t in 0..L,hillComplexMass y t) := by
  have ha : Continuous (fun x => (y x).re) := continuous_iff_continuousAt.mpr
    (fun x => (hill_complex_solution_components h x).1.continuousAt)
  have hb : Continuous (fun x => (y x).im) := continuous_iff_continuousAt.mpr
    (fun x => (hill_complex_solution_components h x).2.1.continuousAt)
  have hc : Continuous (hillComplexMass y) := (ha.pow 2).add (hb.pow 2)
  apply intervalIntegral.integral_pos hL hc.continuousOn
  · intro t _
    unfold hillComplexMass
    positivity
  · by_contra! hz
    have hzr (t : ℝ) (ht : t∈Icc (0:ℝ) L) : (y t).re=0 := by
      have he := hz t ht
      unfold hillComplexMass at he
      nlinarith [sq_nonneg (y t).im]
    have hzi (t : ℝ) (ht : t∈Icc (0:ℝ) L) : (y t).im=0 := by
      have he := hz t ht
      unfold hillComplexMass at he
      nlinarith [sq_nonneg (y t).re]
    have hmem : (0:ℝ)∈Icc (0:ℝ) L := ⟨le_rfl,hL.le⟩
    have hy0 : y 0=0 := Complex.ext (by simpa using hzr 0 hmem) (by simpa using hzi 0 hmem)
    have hu : UniqueDiffWithinAt ℝ (Icc (0:ℝ) L) 0 := uniqueDiffOn_Icc hL 0 hmem
    have hdr : HasDerivWithinAt (fun x => (y x).re) 0 (Icc (0:ℝ) L) 0 := by
      apply (hasDerivAt_const (x:=(0:ℝ)) (c:=(0:ℝ))).hasDerivWithinAt.congr
      · exact hzr
      · exact hzr 0 hmem
    have hdi : HasDerivWithinAt (fun x => (y x).im) 0 (Icc (0:ℝ) L) 0 := by
      apply (hasDerivAt_const (x:=(0:ℝ)) (c:=(0:ℝ))).hasDerivWithinAt.congr
      · exact hzi
      · exact hzi 0 hmem
    have hpr : (p 0).re=0 := (((hill_complex_solution_components h 0).1.hasDerivWithinAt).derivWithin hu).symm.trans (hdr.derivWithin hu)
    have hpi : (p 0).im=0 := (((hill_complex_solution_components h 0).2.1.hasDerivWithinAt).derivWithin hu).symm.trans (hdi.derivWithin hu)
    have hp0 : p 0=0 := Complex.ext (by simpa using hpr) (by simpa using hpi)
    exact hn.elim (fun hh => hh hy0) (fun hh => hh hp0)

theorem hill_complex_boundary_energy_real {q : ℝ → ℝ} {E : ℂ} {y p : ℝ → ℂ} {L : ℝ}
    (h : HillComplexODESolution q E y p) (hL : 0<L) (hn : y 0≠0 ∨ p 0≠0)
    (hb : hillComplexFlux y p L=hillComplexFlux y p 0) : E.im=0 := by
  have ha : Continuous (fun x => (y x).re) := continuous_iff_continuousAt.mpr
    (fun x => (hill_complex_solution_components h x).1.continuousAt)
  have hi : Continuous (fun x => (y x).im) := continuous_iff_continuousAt.mpr
    (fun x => (hill_complex_solution_components h x).2.1.continuousAt)
  have hc : Continuous (hillComplexMass y) := (ha.pow 2).add (hi.pow 2)
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=L)
    (fun t _ => hill_complex_flux_derivative h t)
    ((continuous_const.mul hc).intervalIntegrable 0 L)
  rw [intervalIntegral.integral_const_mul,hb,sub_self] at hInt
  have hpos := hill_complex_mass_integral_positive h hL hn
  have hn' : -E.im=0 := (mul_eq_zero.mp hInt).resolve_right hpos.ne'
  exact neg_eq_zero.mp hn'

theorem hill_complex_dirichlet_zero_real {q : ℝ → ℝ} {E : ℂ} {L : ℝ}
    (F : HillComplexEnergyFrame q E) (hL : 0<L) (hz : F.z L=0) : E.im=0 := by
  apply hill_complex_boundary_energy_real F.second hL (Or.inr ?_) ?_
  · rw [F.r0]
    exact one_ne_zero
  · simp [hillComplexFlux,hz,F.z0]

theorem hill_complex_boundary_multiplier_real {q : ℝ → ℝ} {E m : ℂ} {y p : ℝ → ℂ} {L : ℝ}
    (h : HillComplexODESolution q E y p) (hL : 0<L) (hn : y 0≠0 ∨ p 0≠0)
    (hm : m.re^2+m.im^2=1) (hy : y L=m*y 0) (hp : p L=m*p 0) : E.im=0 := by
  apply hill_complex_boundary_energy_real h hL hn
  unfold hillComplexFlux
  rw [hy,hp]
  simp only [Complex.mul_re,Complex.mul_im]
  linear_combination ((y 0).re*(p 0).im-(y 0).im*(p 0).re)*hm

theorem hill_complex_trace_edge_real {q : ℝ → ℝ} {E : ℂ} {L : ℝ}
    (F : HillComplexEnergyFrame q E) (hL : 0<L) (he : (F.y L+F.r L)^2=4) : E.im=0 := by
  have hh : (F.y L+F.r L-2)*(F.y L+F.r L+2)=0 := by linear_combination he
  have hm : ∃ m : ℂ, m.re^2+m.im^2=1 ∧
      m^2-(F.y L+F.r L)*m+(F.y L*F.r L-F.z L*F.p L)=0 := by
    rcases mul_eq_zero.mp hh with h | h
    · refine ⟨1,by norm_num,?_⟩
      linear_combination -h+hill_complex_ode_frame_det F L
    · refine ⟨-1,by norm_num,?_⟩
      linear_combination h+hill_complex_ode_frame_det F L
  obtain ⟨m,hu,hchar⟩ := hm
  obtain ⟨x,y,hv⟩ := hill_characteristic_eigenvector hchar
  let u := fun t => x*F.y t+y*F.z t
  let p := fun t => x*F.p t+y*F.r t
  have hs : HillComplexODESolution q E u p := hill_complex_ode_linear_solution F.first F.second x y
  have h0 : u 0=x := by simp [u,F.y0,F.z0]
  have h1 : p 0=y := by simp [p,F.p0,F.r0]
  apply hill_complex_boundary_multiplier_real hs hL ?_ hu ?_ ?_
  · rw [h0,h1]
    exact hv.1
  · rw [h0]
    change x*F.y L+y*F.z L=m*x
    linear_combination hv.2.1
  · rw [h1]
    change x*F.p L+y*F.r L=m*y
    linear_combination hv.2.2

/-! S058: complex mixed-energy Wronskians and base-point transport.
These identities provide the analytic difference quotient directly from
solutions of the differential equation. -/
theorem hill_complex_mixed_wronskian_integral {q : ℝ → ℝ} {E B : ℂ}
    {y p z r : ℝ → ℂ} (hy : HillComplexODESolution q E y p)
    (hz : HillComplexODESolution q B z r) (a b : ℝ) :
    y b*r b-p b*z b-(y a*r a-p a*z a)=(E-B)*(∫ t in a..b,y t*z t) := by
  have hd (t : ℝ) : HasDerivAt (fun x => y x*r x-p x*z x) ((E-B)*(y t*z t)) t :=
    (((hy.1 t).mul (hz.2 t)).sub ((hy.2 t).mul (hz.1 t))).congr_deriv (by ring)
  have hc : Continuous (fun t => y t*z t) :=
    (continuous_iff_continuousAt.mpr (fun t => (hy.1 t).continuousAt)).mul
      (continuous_iff_continuousAt.mpr (fun t => (hz.1 t).continuousAt))
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=b)
    (fun t _ => hd t) ((continuous_const.mul hc).intervalIntegrable a b)
  rw [intervalIntegral.integral_const_mul] at hh
  exact hh.symm

theorem hill_complex_mixed_frame_transfer {q : ℝ → ℝ} {E B : ℂ}
    (F : HillComplexEnergyFrame q E) (G : HillComplexEnergyFrame q B) (L : ℝ) :
    F.r L*G.y L-F.z L*G.p L=1+(B-E)*(∫ t in 0..L,F.z t*G.y t) ∧
    F.y L*G.p L-F.p L*G.y L=-(B-E)*(∫ t in 0..L,F.y t*G.y t) ∧
    F.r L*G.z L-F.z L*G.r L=(B-E)*(∫ t in 0..L,F.z t*G.z t) ∧
    F.y L*G.r L-F.p L*G.z L=1-(B-E)*(∫ t in 0..L,F.y t*G.z t) := by
  have h1 := hill_complex_mixed_wronskian_integral F.second G.first 0 L
  have h2 := hill_complex_mixed_wronskian_integral F.first G.first 0 L
  have h3 := hill_complex_mixed_wronskian_integral F.second G.second 0 L
  have h4 := hill_complex_mixed_wronskian_integral F.first G.second 0 L
  rw [F.z0,F.r0,G.y0,G.p0] at h1
  rw [F.y0,F.p0,G.y0,G.p0] at h2
  rw [F.z0,F.r0,G.z0,G.r0] at h3
  rw [F.y0,F.p0,G.z0,G.r0] at h4
  exact ⟨by linear_combination -h1,by linear_combination h2,
    by linear_combination -h3,by linear_combination h4⟩

theorem hill_complex_mixed_trace_difference {q : ℝ → ℝ} {E B : ℂ}
    (F : HillComplexEnergyFrame q E) (G : HillComplexEnergyFrame q B) (L : ℝ) :
    G.y L+G.r L-(F.y L+F.r L)=(B-E)*
      (F.y L*(∫ t in 0..L,F.z t*G.y t)-F.z L*(∫ t in 0..L,F.y t*G.y t)+
       F.p L*(∫ t in 0..L,F.z t*G.z t)-F.r L*(∫ t in 0..L,F.y t*G.z t)) := by
  obtain ⟨h1,h2,h3,h4⟩ := hill_complex_mixed_frame_transfer F G L
  linear_combination F.y L*h1+F.z L*h2+F.p L*h3+F.r L*h4-
    (G.y L+G.r L)*(hill_complex_ode_frame_det F L)

noncomputable def hillComplexRebasedFrame {q : ℝ → ℝ} {E : ℂ}
    (F : HillComplexEnergyFrame q E) (t : ℝ) : HillComplexEnergyFrame (fun x => q (x+t)) E := by
  have hy : HillComplexODESolution (fun x => q (x+t)) E (fun x => F.y (x+t)) (fun x => F.p (x+t)) := by
    constructor
    · intro x
      have hs : HasDerivAt (fun u : ℝ => u+t) 1 x := by
        simpa only [id_eq] using (hasDerivAt_id x).add_const t
      simpa only [Function.comp_def,one_smul] using (F.first.1 (x+t)).scomp x hs
    · intro x
      have hs : HasDerivAt (fun u : ℝ => u+t) 1 x := by
        simpa only [id_eq] using (hasDerivAt_id x).add_const t
      simpa only [Function.comp_def,one_smul] using (F.first.2 (x+t)).scomp x hs
  have hz : HillComplexODESolution (fun x => q (x+t)) E (fun x => F.z (x+t)) (fun x => F.r (x+t)) := by
    constructor
    · intro x
      have hs : HasDerivAt (fun u : ℝ => u+t) 1 x := by
        simpa only [id_eq] using (hasDerivAt_id x).add_const t
      simpa only [Function.comp_def,one_smul] using (F.second.1 (x+t)).scomp x hs
    · intro x
      have hs : HasDerivAt (fun u : ℝ => u+t) 1 x := by
        simpa only [id_eq] using (hasDerivAt_id x).add_const t
      simpa only [Function.comp_def,one_smul] using (F.second.2 (x+t)).scomp x hs
  refine ⟨_,_,_,_,hill_complex_ode_linear_solution hy hz (F.r t) (-F.p t),
    hill_complex_ode_linear_solution hy hz (-F.z t) (F.y t),?_,?_,?_,?_⟩
  · simp only [zero_add]
    linear_combination hill_complex_ode_frame_det F t
  · simp only [zero_add]
    ring
  · simp only [zero_add]
    ring
  · simp only [zero_add]
    linear_combination hill_complex_ode_frame_det F t

noncomputable def hillComplexMovingDirichlet {q : ℝ → ℝ} {E : ℂ}
    (F : HillComplexEnergyFrame q E) (L t : ℝ) : ℂ :=
  F.y t*F.z (t+L)-F.z t*F.y (t+L)

theorem hill_complex_rebased_dirichlet {q : ℝ → ℝ} {E : ℂ}
    (F : HillComplexEnergyFrame q E) (L t : ℝ) :
    (hillComplexRebasedFrame F t).z L=hillComplexMovingDirichlet F L t := by
  change -F.z t*F.y (L+t)+F.y t*F.z (L+t)=_
  unfold hillComplexMovingDirichlet
  rw [add_comm L t]
  ring

theorem hill_complex_moving_dirichlet_zero_real {q : ℝ → ℝ} {E : ℂ} {L : ℝ}
    (F : HillComplexEnergyFrame q E) (hL : 0<L) (t : ℝ)
    (hz : hillComplexMovingDirichlet F L t=0) : E.im=0 :=
  hill_complex_dirichlet_zero_real (hillComplexRebasedFrame F t) hL
    ((hill_complex_rebased_dirichlet F L t).trans hz)

/-! S059: a weighted energy bound of exponential square-root type.
The weight rho is chosen proportional to sqrt(1+|E|+Q); no assumption
about spectral factorization is used. -/
noncomputable def hillComplexWeightedEnergy (rho : ℝ) (y p : ℝ → ℂ) (t : ℝ) : ℝ :=
  rho^2*((y t).re^2+(y t).im^2)+(p t).re^2+(p t).im^2

theorem hill_complex_weighted_energy_derivative {q : ℝ → ℝ} {E : ℂ} {y p : ℝ → ℂ}
    (h : HillComplexODESolution q E y p) (rho t : ℝ) :
    HasDerivAt (hillComplexWeightedEnergy rho y p)
      ((rho^2-(E.re+q t))*(2*(y t).re*(p t).re+2*(y t).im*(p t).im)+
        E.im*(2*(y t).im*(p t).re-2*(y t).re*(p t).im)) t := by
  obtain ⟨hy,hi,hp,hj⟩ := hill_complex_solution_components h t
  exact (((((hy.pow 2).add (hi.pow 2)).const_mul (rho^2)).add (hp.pow 2)).add (hj.pow 2)).congr_deriv (by ring)

theorem hill_complex_weighted_cross_bound (rho x y v w : ℝ) :
    |rho*(2*x*v+2*y*w)|≤rho^2*(x^2+y^2)+v^2+w^2 ∧
    |rho*(2*y*v-2*x*w)|≤rho^2*(x^2+y^2)+v^2+w^2 := by
  have h1 := hill_cross_bound (rho*x) v
  have h2 := hill_cross_bound (rho*y) w
  have h3 := hill_cross_bound (rho*y) v
  have h4 := hill_cross_bound (rho*x) w
  have he1 : rho*(2*x*v+2*y*w)=2*(rho*x)*v+2*(rho*y)*w := by ring
  have he2 : rho*(2*y*v-2*x*w)=2*(rho*y)*v+ -(2*(rho*x)*w) := by ring
  constructor
  · rw [he1]
    calc
      _ ≤ |2*(rho*x)*v|+|2*(rho*y)*w| := abs_add_le _ _
      _ ≤ (rho*x)^2+v^2+((rho*y)^2+w^2) := add_le_add h1 h2
      _ = _ := by ring
  · rw [he2]
    calc
      _ ≤ |2*(rho*y)*v|+|-(2*(rho*x)*w)| := abs_add_le _ _
      _ ≤ (rho*y)^2+v^2+((rho*x)^2+w^2) := by rw [abs_neg]; exact add_le_add h3 h4
      _ = _ := by ring

theorem hill_complex_weighted_energy_bound {q : ℝ → ℝ} {E : ℂ} {y p : ℝ → ℂ}
    (h : HillComplexODESolution q E y p) (rho : ℝ) (hr : 0<rho)
    (hA : ∀ t, |E.re+q t|≤rho^2) (hB : |E.im|≤rho^2) (t : ℝ) :
    hillComplexWeightedEnergy rho y p t≤Real.exp (3*rho*|t|)*hillComplexWeightedEnergy rho y p 0 := by
  let D := hillComplexWeightedEnergy rho y p
  let d := fun t => (rho^2-(E.re+q t))*(2*(y t).re*(p t).re+2*(y t).im*(p t).im)+
        E.im*(2*(y t).im*(p t).re-2*(y t).re*(p t).im)
  apply hill_energy_gronwall D d (3*rho) (hill_complex_weighted_energy_derivative h rho) ?_ t
  intro s
  obtain ⟨h1,h2⟩ := hill_complex_weighted_cross_bound rho (y s).re (y s).im (p s).re (p s).im
  change _≤D s at h1 h2
  have hcoef : |rho^2-(E.re+q s)|≤2*rho^2 := by
    have hq := abs_le.mp (hA s)
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  let u := 2*(y s).re*(p s).re+2*(y s).im*(p s).im
  let v := 2*(y s).im*(p s).re-2*(y s).re*(p s).im
  change |rho*u|≤D s at h1
  change |rho*v|≤D s at h2
  have ha : |(rho^2-(E.re+q s))*u|≤2*rho*D s := by
    rw [abs_mul]
    have hu : rho*|u|≤D s := by simpa only [abs_mul,abs_of_pos hr] using h1
    calc
      _ ≤ (2*rho^2)*|u| := mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
      _ = (2*rho)*(rho*|u|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hu (by positivity)
  have hb : |E.im*v|≤rho*D s := by
    rw [abs_mul]
    have hv : rho*|v|≤D s := by simpa only [abs_mul,abs_of_pos hr] using h2
    calc
      _ ≤ rho^2*|v| := mul_le_mul_of_nonneg_right hB (abs_nonneg _)
      _ = rho*(rho*|v|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hv hr.le
  change |(rho^2-(E.re+q s))*u+E.im*v|≤3*rho*D s
  calc
    _ ≤ |(rho^2-(E.re+q s))*u|+|E.im*v| := abs_add_le _ _
    _ ≤ 2*rho*D s+rho*D s := add_le_add ha hb
    _ = _ := by ring

theorem hill_complex_dirichlet_growth {q : ℝ → ℝ} {E : ℂ}
    (F : HillComplexEnergyFrame q E) (Q : ℝ) (hQ : 0≤Q) (hq : ∀ t, |q t|≤Q) (t : ℝ) :
    let rho := Real.sqrt (1+|E.re|+|E.im|+Q)
    rho^2*hillComplexMass F.z t≤Real.exp (3*rho*|t|) := by
  let rho := Real.sqrt (1+|E.re|+|E.im|+Q)
  have hs : rho^2=1+|E.re|+|E.im|+Q := Real.sq_sqrt (by linarith [abs_nonneg E.re,abs_nonneg E.im])
  have hr : 0<rho := Real.sqrt_pos.2 (by linarith [abs_nonneg E.re,abs_nonneg E.im])
  have ha (s : ℝ) : |E.re+q s|≤rho^2 := by
    rw [hs]
    exact (abs_add_le _ _).trans (by linarith [hq s,abs_nonneg E.im])
  have hb : |E.im|≤rho^2 := by rw [hs]; linarith [abs_nonneg E.re]
  have h := hill_complex_weighted_energy_bound F.second rho hr ha hb t
  have h0 : hillComplexWeightedEnergy rho F.z F.r 0=1 := by
    norm_num [hillComplexWeightedEnergy,F.z0,F.r0]
  rw [h0,mul_one] at h
  unfold hillComplexWeightedEnergy at h
  unfold hillComplexMass
  exact le_trans (by nlinarith [sq_nonneg (F.r t).re,sq_nonneg (F.r t).im]) h

theorem hill_complex_moving_dirichlet_growth {q : ℝ → ℝ} {E : ℂ}
    (F : HillComplexEnergyFrame q E) (Q : ℝ) (hQ : 0≤Q) (hq : ∀ t, |q t|≤Q) (L t : ℝ) :
    let rho := Real.sqrt (1+|E.re|+|E.im|+Q)
    rho^2*((hillComplexMovingDirichlet F L t).re^2+(hillComplexMovingDirichlet F L t).im^2)
      ≤Real.exp (3*rho*|L|) := by
  have h := hill_complex_dirichlet_growth (hillComplexRebasedFrame F t) Q hQ (fun x => hq (x+t)) L
  dsimp only at h ⊢
  unfold hillComplexMass at h
  rw [hill_complex_rebased_dirichlet] at h
  exact h

end SAP

#print axioms SAP.hill_rebased_dirichlet
#print axioms SAP.hill_rebased_trace
#print axioms SAP.hill_dirichlet_zero_trace_bound
#print axioms SAP.hill_closed_resonance_dirichlet_zero
#print axioms SAP.hill_positive_dirichlet_zero_iff
#print axioms SAP.hill_dirichlet_endpoint_factor
#print axioms SAP.hill_moving_dirichlet_general_factor
#print axioms SAP.hill_moving_dirichlet_general_derivative_ne
#print axioms SAP.hill_moving_dirichlet_energy_continuous
#print axioms SAP.hill_moving_dirichlet_zero_isolated
#print axioms SAP.hill_moving_dirichlet_zeros_finite
#print axioms SAP.hill_dirichlet_endpoint_lower
#print axioms SAP.hill_moving_dirichlet_lower
#print axioms SAP.hill_movable_dirichlet_divisor_finite
#print axioms SAP.hill_movable_dirichlet_polynomial_exists
#print axioms SAP.hill_complex_generator_continuous
#print axioms SAP.hill_complex_generator_bound
#print axioms SAP.hill_complex_matrix_entry_derivative
#print axioms SAP.hill_complex_matrix_column
#print axioms SAP.hill_complex_energy_frame_exists
#print axioms SAP.hill_complex_ode_wronskian
#print axioms SAP.hill_complex_ode_frame_det
#print axioms SAP.hill_complex_ode_coordinates
#print axioms SAP.hill_complex_ode_linear_solution
#print axioms SAP.hill_real_solution_complex_lift
#print axioms SAP.hill_complex_energy_frame_real_restriction
#print axioms SAP.hill_complex_solution_components
#print axioms SAP.hill_complex_flux_derivative
#print axioms SAP.hill_complex_mass_integral_positive
#print axioms SAP.hill_complex_boundary_energy_real
#print axioms SAP.hill_complex_dirichlet_zero_real
#print axioms SAP.hill_complex_boundary_multiplier_real
#print axioms SAP.hill_complex_trace_edge_real
#print axioms SAP.hill_complex_mixed_wronskian_integral
#print axioms SAP.hill_complex_mixed_frame_transfer
#print axioms SAP.hill_complex_mixed_trace_difference
#print axioms SAP.hill_complex_rebased_dirichlet
#print axioms SAP.hill_complex_moving_dirichlet_zero_real
#print axioms SAP.hill_complex_weighted_energy_derivative
#print axioms SAP.hill_complex_weighted_cross_bound
#print axioms SAP.hill_complex_weighted_energy_bound
#print axioms SAP.hill_complex_dirichlet_growth
#print axioms SAP.hill_complex_moving_dirichlet_growth


namespace SAP

/-! S060: Complex spectral-parameter regularity from the actual Hill ODE.
The mixed Wronskian identity provides difference quotients; the weighted
energy estimate supplies a locally uniform majorant. No analytic dependence
of the chosen frame is assumed. -/

theorem hill_complex_norm_square (z : ℂ) : ‖z‖^2=z.re^2+z.im^2 := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sq_sqrt (by positivity)]

theorem hill_complex_normalized_bound {q : ℝ → ℝ} {E : ℂ} {y p : ℝ → ℂ}
    (h : HillComplexODESolution q E y p) (rho : ℝ) (hr : 1≤rho)
    (hA : ∀ t, |E.re+q t|≤rho^2) (hB : |E.im|≤rho^2)
    (h0 : hillComplexWeightedEnergy rho y p 0≤rho^2) (t : ℝ) :
    ‖y t‖≤rho*Real.exp (3*rho*|t|) ∧ ‖p t‖≤rho*Real.exp (3*rho*|t|) := by
  have hG := hill_complex_weighted_energy_bound h rho (by linarith) hA hB t
  have hG' := hG.trans (mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le)
  let C := Real.exp (3*rho*|t|)
  have hC : 1≤C := by
    dsimp [C]
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by positivity)
  have hD : rho^2*‖y t‖^2+‖p t‖^2≤C*rho^2 := by
    rw [hill_complex_norm_square (y t),hill_complex_norm_square (p t)]
    unfold hillComplexWeightedEnergy at hG'
    dsimp [C]
    linarith only [hG']
  have hr2 : 1≤rho^2 := by nlinarith [sq_nonneg (rho-1)]
  have hy : ‖y t‖^2≤rho^2*‖y t‖^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr2) (sq_nonneg ‖y t‖)]
  have hy' : ‖y t‖^2≤C*rho^2 := by nlinarith [sq_nonneg ‖p t‖]
  have hp' : ‖p t‖^2≤C*rho^2 := by nlinarith [mul_nonneg (sq_nonneg rho) (sq_nonneg ‖y t‖)]
  have hcc : C*rho^2≤(rho*C)^2 := by
    have hh : 0≤C*(C-1) := mul_nonneg (by linarith) (by linarith)
    nlinarith [mul_nonneg (sq_nonneg rho) hh]
  change ‖y t‖≤rho*C ∧ ‖p t‖≤rho*C
  exact ⟨le_of_sq_le_sq (hy'.trans hcc) (mul_nonneg (by linarith) (by linarith)),
    le_of_sq_le_sq (hp'.trans hcc) (mul_nonneg (by linarith) (by linarith))⟩

theorem hill_complex_frame_uniform_bound {q : ℝ → ℝ} {E : ℂ}
    (F : HillComplexEnergyFrame q E) (rho : ℝ) (hr : 1≤rho)
    (hA : ∀ t, |E.re+q t|≤rho^2) (hB : |E.im|≤rho^2) (t : ℝ) :
    ‖F.y t‖≤rho*Real.exp (3*rho*|t|) ∧ ‖F.p t‖≤rho*Real.exp (3*rho*|t|) ∧
    ‖F.z t‖≤rho*Real.exp (3*rho*|t|) ∧ ‖F.r t‖≤rho*Real.exp (3*rho*|t|) := by
  obtain ⟨hy,hp⟩ := hill_complex_normalized_bound F.first rho hr hA hB (by
    simp [hillComplexWeightedEnergy,F.y0,F.p0]) t
  obtain ⟨hz,hh⟩ := hill_complex_normalized_bound F.second rho hr hA hB (by
    simp [hillComplexWeightedEnergy,F.z0,F.r0]
    rw [abs_of_nonneg (show 0≤rho by linarith)]
    exact hr) t
  exact ⟨hy,hp,hz,hh⟩

noncomputable def hillComplexPairWeight (E B : ℂ) (Q : ℝ) : ℝ :=
  1+|E.re|+|E.im|+|B.re|+|B.im|+Q

noncomputable def hillComplexPairBound (E B : ℂ) (Q t : ℝ) : ℝ :=
  let rho := hillComplexPairWeight E B Q
  rho*Real.exp (3*rho*|t|)

theorem hill_complex_pair_bound_continuous (E : ℂ) (Q : ℝ) :
    Continuous (fun x : ℂ × ℝ => hillComplexPairBound E x.1 Q x.2) := by
  unfold hillComplexPairBound hillComplexPairWeight
  dsimp only
  fun_prop

theorem hill_complex_pair_weight_ge_one (E B : ℂ) {Q : ℝ} (hQ : 0≤Q) :
    1≤hillComplexPairWeight E B Q := by
  unfold hillComplexPairWeight
  linarith [abs_nonneg E.re,abs_nonneg E.im,abs_nonneg B.re,abs_nonneg B.im]

theorem hill_complex_pair_frame_bound {q : ℝ → ℝ} {E B : ℂ}
    (F : HillComplexEnergyFrame q E) (G : HillComplexEnergyFrame q B)
    (Q : ℝ) (hQ : 0≤Q) (hq : ∀ t, |q t|≤Q) {s t : ℝ} (hst : |s|≤|t|) :
    let C := hillComplexPairBound E B Q t
    (‖F.y s‖≤C ∧ ‖F.p s‖≤C ∧ ‖F.z s‖≤C ∧ ‖F.r s‖≤C) ∧
    (‖G.y s‖≤C ∧ ‖G.p s‖≤C ∧ ‖G.z s‖≤C ∧ ‖G.r s‖≤C) := by
  let rho := hillComplexPairWeight E B Q
  have hr : 1≤rho := hill_complex_pair_weight_ge_one E B hQ
  have hr2 : rho≤rho^2 := by nlinarith [sq_nonneg (rho-1)]
  have hE (x : ℝ) : |E.re+q x|≤rho^2 := by
    apply (abs_add_le _ _).trans
    refine le_trans ?_ hr2
    dsimp [rho,hillComplexPairWeight]
    linarith [hq x,abs_nonneg E.im,abs_nonneg B.re,abs_nonneg B.im]
  have hB (x : ℝ) : |B.re+q x|≤rho^2 := by
    apply (abs_add_le _ _).trans
    refine le_trans ?_ hr2
    dsimp [rho,hillComplexPairWeight]
    linarith [hq x,abs_nonneg E.re,abs_nonneg E.im,abs_nonneg B.im]
  have hEi : |E.im|≤rho^2 := by
    refine le_trans ?_ hr2
    dsimp [rho,hillComplexPairWeight]
    linarith [abs_nonneg E.re,abs_nonneg B.re,abs_nonneg B.im]
  have hBi : |B.im|≤rho^2 := by
    refine le_trans ?_ hr2
    dsimp [rho,hillComplexPairWeight]
    linarith [abs_nonneg E.re,abs_nonneg E.im,abs_nonneg B.re]
  have hh : rho*Real.exp (3*rho*|s|)≤rho*Real.exp (3*rho*|t|) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hst (by positivity))) (by linarith)
  obtain ⟨a,b,c,d⟩ := hill_complex_frame_uniform_bound F rho hr hE hEi s
  obtain ⟨e,f,g,h⟩ := hill_complex_frame_uniform_bound G rho hr hB hBi s
  exact ⟨⟨a.trans hh,b.trans hh,c.trans hh,d.trans hh⟩,
    ⟨e.trans hh,f.trans hh,g.trans hh,h.trans hh⟩⟩

theorem hill_complex_interval_abs_le {s t : ℝ} (h : s∈Set.uIoc 0 t) : |s|≤|t| := by
  rcases le_total 0 t with ht | ht
  · rw [Set.uIoc_of_le ht] at h
    rw [abs_of_nonneg h.1.le,abs_of_nonneg ht]
    exact h.2
  · rw [Set.uIoc_of_ge ht] at h
    rw [abs_of_nonpos h.2,abs_of_nonpos ht]
    exact neg_le_neg h.1.le

theorem hill_complex_mixed_integral_bound {f g : ℝ → ℂ} (C t : ℝ) (hC : 0≤C)
    (hf : ∀ s, |s|≤|t| → ‖f s‖≤C) (hg : ∀ s, |s|≤|t| → ‖g s‖≤C) :
    ‖∫ s in 0..t,f s*g s‖≤C^2*|t| := by
  have hh (s : ℝ) (hs : s∈Set.uIoc 0 t) : ‖f s*g s‖≤C^2 := by
    rw [norm_mul,pow_two]
    exact mul_le_mul (hf s (hill_complex_interval_abs_le hs))
      (hg s (hill_complex_interval_abs_le hs)) (norm_nonneg _) hC
  simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const hh

/-! S061: exact mixed-energy difference formula, including complex derivatives. -/
theorem hill_complex_frame_difference {q : ℝ → ℝ} {E B : ℂ}
    (F : HillComplexEnergyFrame q E) (G : HillComplexEnergyFrame q B) (t : ℝ) :
    G.y t-F.y t=(B-E)*(F.y t*(∫ s in 0..t,F.z s*G.y s)-F.z t*(∫ s in 0..t,F.y s*G.y s)) ∧
    G.p t-F.p t=(B-E)*(F.p t*(∫ s in 0..t,F.z s*G.y s)-F.r t*(∫ s in 0..t,F.y s*G.y s)) ∧
    G.z t-F.z t=(B-E)*(F.y t*(∫ s in 0..t,F.z s*G.z s)-F.z t*(∫ s in 0..t,F.y s*G.z s)) ∧
    G.r t-F.r t=(B-E)*(F.p t*(∫ s in 0..t,F.z s*G.z s)-F.r t*(∫ s in 0..t,F.y s*G.z s)) := by
  obtain ⟨h1,h2,h3,h4⟩ := hill_complex_mixed_frame_transfer F G t
  have hd := hill_complex_ode_frame_det F t
  exact ⟨by linear_combination F.y t*h1+F.z t*h2-G.y t*hd,
    by linear_combination F.p t*h1+F.r t*h2-G.p t*hd,
    by linear_combination F.y t*h3+F.z t*h4-G.z t*hd,
    by linear_combination F.p t*h3+F.r t*h4-G.r t*hd⟩

theorem hill_complex_difference_majorant {q : ℝ → ℝ} {E B : ℂ}
    (F : HillComplexEnergyFrame q E) (G : HillComplexEnergyFrame q B)
    (Q : ℝ) (hQ : 0≤Q) (hq : ∀ t, |q t|≤Q) (t : ℝ) :
    let C := hillComplexPairBound E B Q t
    let A := ‖B-E‖*(2*C^3*|t|)
    ‖G.y t-F.y t‖≤A ∧ ‖G.p t-F.p t‖≤A ∧
      ‖G.z t-F.z t‖≤A ∧ ‖G.r t-F.r t‖≤A := by
  let C := hillComplexPairBound E B Q t
  have hb (s : ℝ) (hs : |s|≤|t|) := hill_complex_pair_frame_bound F G Q hQ hq hs
  have hC : 0≤C := (norm_nonneg _).trans (hb t le_rfl).1.1
  obtain ⟨hy,hp,hz,hr⟩ := (hb t le_rfl).1
  have ha (f g : ℂ) (I J : ℂ) (hf : ‖f‖≤C) (hg : ‖g‖≤C)
      (hI : ‖I‖≤C^2*|t|) (hJ : ‖J‖≤C^2*|t|) :
      ‖(B-E)*(f*I-g*J)‖≤‖B-E‖*(2*C^3*|t|) := by
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    calc
      _ ≤ ‖f*I‖+‖g*J‖ := norm_sub_le _ _
      _ ≤ C*(C^2*|t|)+C*(C^2*|t|) := by
        rw [norm_mul,norm_mul]
        exact add_le_add (mul_le_mul hf hI (norm_nonneg _) hC)
          (mul_le_mul hg hJ (norm_nonneg _) hC)
      _ = _ := by ring
  have Izy := hill_complex_mixed_integral_bound (f:=F.z) (g:=G.y) C t hC
    (fun s hs => (hb s hs).1.2.2.1) (fun s hs => (hb s hs).2.1)
  have Iyy := hill_complex_mixed_integral_bound (f:=F.y) (g:=G.y) C t hC
    (fun s hs => (hb s hs).1.1) (fun s hs => (hb s hs).2.1)
  have Izz := hill_complex_mixed_integral_bound (f:=F.z) (g:=G.z) C t hC
    (fun s hs => (hb s hs).1.2.2.1) (fun s hs => (hb s hs).2.2.2.1)
  have Iyz := hill_complex_mixed_integral_bound (f:=F.y) (g:=G.z) C t hC
    (fun s hs => (hb s hs).1.1) (fun s hs => (hb s hs).2.2.2.1)
  obtain ⟨a,b,c,d⟩ := hill_complex_frame_difference F G t
  exact ⟨by rw [a]; exact ha _ _ _ _ hy hz Izy Iyy,
    by rw [b]; exact ha _ _ _ _ hp hr Izy Iyy,
    by rw [c]; exact ha _ _ _ _ hy hz Izz Iyz,
    by rw [d]; exact ha _ _ _ _ hp hr Izz Iyz⟩

/-! S062: joint continuity follows from the actual ODE estimate, then
complex differentiability follows from the exact difference quotient. -/
theorem hill_complex_joint_of_majorant (f : ℂ → ℝ → ℂ) (Q : ℝ)
    (ht : ∀ E, Continuous (f E))
    (hd : ∀ E B t, ‖f B t-f E t‖≤‖B-E‖*(2*(hillComplexPairBound E B Q t)^3*|t|)) :
    Continuous (fun x : ℂ × ℝ => f x.1 x.2) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hC : ContinuousAt (fun u : ℂ × ℝ => hillComplexPairBound x.1 u.1 Q u.2) x :=
    (hill_complex_pair_bound_continuous x.1 Q).continuousAt
  have hD : ContinuousAt (fun u : ℂ × ℝ => ‖u.1-x.1‖*(2*(hillComplexPairBound x.1 u.1 Q u.2)^3*|u.2|)) x := by
    exact ((continuous_fst.sub continuous_const).norm.continuousAt).mul
      ((continuousAt_const.mul (hC.pow 3)).mul continuous_snd.abs.continuousAt)
  have hD0 : Tendsto (fun u : ℂ × ℝ => ‖u.1-x.1‖*(2*(hillComplexPairBound x.1 u.1 Q u.2)^3*|u.2|))
      (𝓝 x) (𝓝 0) := by
    simpa only [sub_self,norm_zero,zero_mul] using hD.tendsto
  have hT : Tendsto (fun u : ℂ × ℝ => f x.1 u.2) (𝓝 x) (𝓝 (f x.1 x.2)) :=
    ((ht x.1).comp continuous_snd).continuousAt.tendsto
  have hZ : Tendsto (fun u : ℂ × ℝ => f u.1 u.2-f x.1 u.2) (𝓝 x) (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Filter.Eventually.of_forall (fun u => dist_nonneg)) _ hD0
    exact Filter.Eventually.of_forall (fun u => by rw [dist_zero_right]; exact hd x.1 u.1 u.2)
  have hh := hZ.add hT
  rw [ContinuousAt]
  simpa only [sub_add_cancel,zero_add] using hh

theorem hill_complex_frame_joint {q : ℝ → ℝ} (F : ∀ E : ℂ, HillComplexEnergyFrame q E)
    (Q : ℝ) (hQ : 0≤Q) (hq : ∀ t, |q t|≤Q) :
    Continuous (fun x : ℂ × ℝ => (F x.1).y x.2) ∧
    Continuous (fun x : ℂ × ℝ => (F x.1).p x.2) ∧
    Continuous (fun x : ℂ × ℝ => (F x.1).z x.2) ∧
    Continuous (fun x : ℂ × ℝ => (F x.1).r x.2) := by
  have hy := hill_complex_joint_of_majorant (fun E t => (F E).y t) Q
    (fun E => continuous_iff_continuousAt.mpr (fun t => ((F E).first.1 t).continuousAt))
    (fun E B t => (hill_complex_difference_majorant (F E) (F B) Q hQ hq t).1)
  have hp := hill_complex_joint_of_majorant (fun E t => (F E).p t) Q
    (fun E => continuous_iff_continuousAt.mpr (fun t => ((F E).first.2 t).continuousAt))
    (fun E B t => (hill_complex_difference_majorant (F E) (F B) Q hQ hq t).2.1)
  have hz := hill_complex_joint_of_majorant (fun E t => (F E).z t) Q
    (fun E => continuous_iff_continuousAt.mpr (fun t => ((F E).second.1 t).continuousAt))
    (fun E B t => (hill_complex_difference_majorant (F E) (F B) Q hQ hq t).2.2.1)
  have hr := hill_complex_joint_of_majorant (fun E t => (F E).r t) Q
    (fun E => continuous_iff_continuousAt.mpr (fun t => ((F E).second.2 t).continuousAt))
    (fun E B t => (hill_complex_difference_majorant (F E) (F B) Q hQ hq t).2.2.2)
  exact ⟨hy,hp,hz,hr⟩

theorem hill_complex_actual_frame_joint {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) :
    Continuous (fun x : ℂ × ℝ => (hillComplexEnergyFrame q L hL hq hp x.1).y x.2) ∧
    Continuous (fun x : ℂ × ℝ => (hillComplexEnergyFrame q L hL hq hp x.1).p x.2) ∧
    Continuous (fun x : ℂ × ℝ => (hillComplexEnergyFrame q L hL hq hp x.1).z x.2) ∧
    Continuous (fun x : ℂ × ℝ => (hillComplexEnergyFrame q L hL hq hp x.1).r x.2) := by
  obtain ⟨Q,hQ,hb⟩ := hill_periodic_potential_bound q L hL.ne' hq hp
  exact hill_complex_frame_joint (hillComplexEnergyFrame q L hL hq hp) Q hQ hb

theorem hill_complex_mixed_integral_continuous {f : ℝ → ℂ} {g : ℂ → ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous (Function.uncurry g)) (t : ℝ) :
    Continuous (fun E => ∫ s in 0..t,f s*g E s) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) _ 0 t
  exact (hf.comp continuous_snd).mul hg

theorem hill_complex_derivative_from_factor (f C : ℂ → ℂ) (E : ℂ)
    (hc : ContinuousAt C E) (he : ∀ B, f B-f E=(B-E)*C B) :
    HasDerivAt f (C E) E := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  have ht : Tendsto C (𝓝[≠] E) (𝓝 (C E)) := hc.tendsto.mono_left nhdsWithin_le_nhds
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with B hB
  have hn : B≠E := hB
  change C B=slope f E B
  rw [slope_fun_def_field]
  change C B=(f B-f E)/(B-E)
  rw [he B]
  field_simp [sub_ne_zero.mpr hn]

theorem hill_complex_frame_y_energy_derivative {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) (E : ℂ) (t : ℝ) :
    let F := hillComplexEnergyFrame q L hL hq hp E
    HasDerivAt (fun B => (hillComplexEnergyFrame q L hL hq hp B).y t)
      (F.y t*(∫ s in 0..t,F.z s*F.y s)-F.z t*(∫ s in 0..t,F.y s*F.y s)) E := by
  let F := hillComplexEnergyFrame q L hL hq hp E
  let G := hillComplexEnergyFrame q L hL hq hp
  let C := fun B => F.y t*(∫ s in 0..t,F.z s*(G B).y s)-F.z t*(∫ s in 0..t,F.y s*(G B).y s)
  change HasDerivAt (fun B => (G B).y t) (C E) E
  apply hill_complex_derivative_from_factor
  · have hz : Continuous F.z := continuous_iff_continuousAt.mpr (fun s => (F.second.1 s).continuousAt)
    have hy : Continuous F.y := continuous_iff_continuousAt.mpr (fun s => (F.first.1 s).continuousAt)
    have hg : Continuous (Function.uncurry (fun B s => (G B).y s)) :=
      (hill_complex_actual_frame_joint hL hq hp).1
    exact ((continuous_const.mul (hill_complex_mixed_integral_continuous hz hg t)).sub
      (continuous_const.mul (hill_complex_mixed_integral_continuous hy hg t))).continuousAt
  · intro B
    exact (hill_complex_frame_difference F (G B) t).1

theorem hill_complex_frame_p_energy_derivative {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) (E : ℂ) (t : ℝ) :
    let F := hillComplexEnergyFrame q L hL hq hp E
    HasDerivAt (fun B => (hillComplexEnergyFrame q L hL hq hp B).p t)
      (F.p t*(∫ s in 0..t,F.z s*F.y s)-F.r t*(∫ s in 0..t,F.y s*F.y s)) E := by
  let F := hillComplexEnergyFrame q L hL hq hp E
  let G := hillComplexEnergyFrame q L hL hq hp
  let C := fun B => F.p t*(∫ s in 0..t,F.z s*(G B).y s)-F.r t*(∫ s in 0..t,F.y s*(G B).y s)
  change HasDerivAt (fun B => (G B).p t) (C E) E
  apply hill_complex_derivative_from_factor
  · have hz : Continuous F.z := continuous_iff_continuousAt.mpr (fun s => (F.second.1 s).continuousAt)
    have hy : Continuous F.y := continuous_iff_continuousAt.mpr (fun s => (F.first.1 s).continuousAt)
    have hg : Continuous (Function.uncurry (fun B s => (G B).y s)) :=
      (hill_complex_actual_frame_joint hL hq hp).1
    exact ((continuous_const.mul (hill_complex_mixed_integral_continuous hz hg t)).sub
      (continuous_const.mul (hill_complex_mixed_integral_continuous hy hg t))).continuousAt
  · intro B
    exact (hill_complex_frame_difference F (G B) t).2.1

theorem hill_complex_frame_z_energy_derivative {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) (E : ℂ) (t : ℝ) :
    let F := hillComplexEnergyFrame q L hL hq hp E
    HasDerivAt (fun B => (hillComplexEnergyFrame q L hL hq hp B).z t)
      (F.y t*(∫ s in 0..t,F.z s*F.z s)-F.z t*(∫ s in 0..t,F.y s*F.z s)) E := by
  let F := hillComplexEnergyFrame q L hL hq hp E
  let G := hillComplexEnergyFrame q L hL hq hp
  let C := fun B => F.y t*(∫ s in 0..t,F.z s*(G B).z s)-F.z t*(∫ s in 0..t,F.y s*(G B).z s)
  change HasDerivAt (fun B => (G B).z t) (C E) E
  apply hill_complex_derivative_from_factor
  · have hz : Continuous F.z := continuous_iff_continuousAt.mpr (fun s => (F.second.1 s).continuousAt)
    have hy : Continuous F.y := continuous_iff_continuousAt.mpr (fun s => (F.first.1 s).continuousAt)
    have hg : Continuous (Function.uncurry (fun B s => (G B).z s)) :=
      (hill_complex_actual_frame_joint hL hq hp).2.2.1
    exact ((continuous_const.mul (hill_complex_mixed_integral_continuous hz hg t)).sub
      (continuous_const.mul (hill_complex_mixed_integral_continuous hy hg t))).continuousAt
  · intro B
    exact (hill_complex_frame_difference F (G B) t).2.2.1

theorem hill_complex_frame_r_energy_derivative {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) (E : ℂ) (t : ℝ) :
    let F := hillComplexEnergyFrame q L hL hq hp E
    HasDerivAt (fun B => (hillComplexEnergyFrame q L hL hq hp B).r t)
      (F.p t*(∫ s in 0..t,F.z s*F.z s)-F.r t*(∫ s in 0..t,F.y s*F.z s)) E := by
  let F := hillComplexEnergyFrame q L hL hq hp E
  let G := hillComplexEnergyFrame q L hL hq hp
  let C := fun B => F.p t*(∫ s in 0..t,F.z s*(G B).z s)-F.r t*(∫ s in 0..t,F.y s*(G B).z s)
  change HasDerivAt (fun B => (G B).r t) (C E) E
  apply hill_complex_derivative_from_factor
  · have hz : Continuous F.z := continuous_iff_continuousAt.mpr (fun s => (F.second.1 s).continuousAt)
    have hy : Continuous F.y := continuous_iff_continuousAt.mpr (fun s => (F.first.1 s).continuousAt)
    have hg : Continuous (Function.uncurry (fun B s => (G B).z s)) :=
      (hill_complex_actual_frame_joint hL hq hp).2.2.1
    exact ((continuous_const.mul (hill_complex_mixed_integral_continuous hz hg t)).sub
      (continuous_const.mul (hill_complex_mixed_integral_continuous hy hg t))).continuousAt
  · intro B
    exact (hill_complex_frame_difference F (G B) t).2.2.2

theorem hill_complex_frame_entire {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) (t : ℝ) :
    let F := hillComplexEnergyFrame q L hL hq hp
    (∀ E, AnalyticAt ℂ (fun B => (F B).y t) E) ∧
    (∀ E, AnalyticAt ℂ (fun B => (F B).p t) E) ∧
    (∀ E, AnalyticAt ℂ (fun B => (F B).z t) E) ∧
    (∀ E, AnalyticAt ℂ (fun B => (F B).r t) E) := by
  let F := hillComplexEnergyFrame q L hL hq hp
  have hy : Differentiable ℂ (fun B => (F B).y t) :=
    fun E => (hill_complex_frame_y_energy_derivative hL hq hp E t).differentiableAt
  have hpD : Differentiable ℂ (fun B => (F B).p t) :=
    fun E => (hill_complex_frame_p_energy_derivative hL hq hp E t).differentiableAt
  have hz : Differentiable ℂ (fun B => (F B).z t) :=
    fun E => (hill_complex_frame_z_energy_derivative hL hq hp E t).differentiableAt
  have hr : Differentiable ℂ (fun B => (F B).r t) :=
    fun E => (hill_complex_frame_r_energy_derivative hL hq hp E t).differentiableAt
  exact ⟨hy.analyticAt,hpD.analyticAt,hz.analyticAt,hr.analyticAt⟩

noncomputable def hillComplexEnergyTrace {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) (E : ℂ) : ℂ :=
  (hillComplexEnergyFrame q L hL hq hp E).y L+(hillComplexEnergyFrame q L hL hq hp E).r L

theorem hill_complex_trace_entire {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) (E : ℂ) :
    AnalyticAt ℂ (hillComplexEnergyTrace hL hq hp) E := by
  obtain ⟨hy,_,_,hr⟩ := hill_complex_frame_entire hL hq hp L
  exact (hy E).add (hr E)

theorem hill_complex_discriminant_entire {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) (E : ℂ) :
    AnalyticAt ℂ (fun B => 1-(hillComplexEnergyTrace hL hq hp B/2)^2) E := by
  simp only [div_eq_mul_inv]
  exact analyticAt_const.sub (((hill_complex_trace_entire hL hq hp E).mul (show AnalyticAt ℂ (fun _ : ℂ => (2:ℂ)⁻¹) E from analyticAt_const)).pow 2)

theorem hill_complex_moving_dirichlet_entire {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) (E : ℂ) (t : ℝ) :
    AnalyticAt ℂ (fun B => hillComplexMovingDirichlet (hillComplexEnergyFrame q L hL hq hp B) L t) E := by
  obtain ⟨hy,_,hz,_⟩ := hill_complex_frame_entire hL hq hp t
  obtain ⟨hy',_,hz',_⟩ := hill_complex_frame_entire hL hq hp (t+L)
  exact ((hy E).mul (hz' E)).sub ((hz E).mul (hy' E))

end SAP

#print axioms SAP.hill_complex_norm_square
#print axioms SAP.hill_complex_normalized_bound
#print axioms SAP.hill_complex_frame_uniform_bound
#print axioms SAP.hill_complex_pair_bound_continuous
#print axioms SAP.hill_complex_pair_weight_ge_one
#print axioms SAP.hill_complex_pair_frame_bound
#print axioms SAP.hill_complex_interval_abs_le
#print axioms SAP.hill_complex_mixed_integral_bound
#print axioms SAP.hill_complex_frame_difference
#print axioms SAP.hill_complex_difference_majorant
#print axioms SAP.hill_complex_joint_of_majorant
#print axioms SAP.hill_complex_frame_joint
#print axioms SAP.hill_complex_actual_frame_joint
#print axioms SAP.hill_complex_mixed_integral_continuous
#print axioms SAP.hill_complex_derivative_from_factor
#print axioms SAP.hill_complex_frame_y_energy_derivative
#print axioms SAP.hill_complex_frame_p_energy_derivative
#print axioms SAP.hill_complex_frame_z_energy_derivative
#print axioms SAP.hill_complex_frame_r_energy_derivative
#print axioms SAP.hill_complex_frame_entire
#print axioms SAP.hill_complex_trace_entire
#print axioms SAP.hill_complex_discriminant_entire
#print axioms SAP.hill_complex_moving_dirichlet_entire


namespace SAP

/-! S063: all zeros of the actual entire moving Dirichlet function are
simple and real. The real restriction is identified before differentiating. -/
theorem hill_complex_moving_dirichlet_real_restriction {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) (E t : ℝ) :
    hillComplexMovingDirichlet (hillComplexEnergyFrame q L hL hq hp (E:ℂ)) L t=
      (hillMovingDirichlet (hillEnergyFrame q L hL hq hp E) L t : ℂ) := by
  obtain ⟨hy,_,hz,_⟩ := hill_complex_energy_frame_real_restriction hL hq hp E t
  obtain ⟨hy',_,hz',_⟩ := hill_complex_energy_frame_real_restriction hL hq hp E (t+L)
  unfold hillComplexMovingDirichlet hillMovingDirichlet
  rw [hy,hz,hy',hz']
  push_cast
  rfl

theorem hill_complex_moving_dirichlet_simple_zero {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) (E : ℂ) (t : ℝ)
    (hz : hillComplexMovingDirichlet (hillComplexEnergyFrame q L hL hq hp E) L t=0) :
    ∃ v : ℂ, v≠0 ∧ HasDerivAt
      (fun B => hillComplexMovingDirichlet (hillComplexEnergyFrame q L hL hq hp B) L t) v E := by
  have hi := hill_complex_moving_dirichlet_zero_real (hillComplexEnergyFrame q L hL hq hp E) hL t hz
  have he : (E.re:ℂ)=E := by
    apply Complex.ext
    · simp
    · simpa only [Complex.ofReal_im] using hi.symm
  let D := fun B => hillComplexMovingDirichlet (hillComplexEnergyFrame q L hL hq hp B) L t
  have hD : DifferentiableAt ℂ D E := (hill_complex_moving_dirichlet_entire hL hq hp E t).differentiableAt
  refine ⟨deriv D E,?_,hD.hasDerivAt⟩
  intro hn
  have hd : HasDerivAt D 0 (E.re:ℂ) := by rw [he]; simpa only [hn] using hD.hasDerivAt
  have hreal := hd.real_of_complex
  have hEq : (fun B : ℝ => (D (B:ℂ)).re) =
      (fun B => hillMovingDirichlet (hillEnergyFrame q L hL hq hp B) L t) := by
    funext B
    change (hillComplexMovingDirichlet (hillComplexEnergyFrame q L hL hq hp (B:ℂ)) L t).re=_
    rw [hill_complex_moving_dirichlet_real_restriction hL hq hp B t,Complex.ofReal_re]
  rw [hEq,Complex.zero_re] at hreal
  have hz' : hillMovingDirichlet (hillEnergyFrame q L hL hq hp E.re) L t=0 := by
    have hh := hill_complex_moving_dirichlet_real_restriction hL hq hp E.re t
    rw [he,hz] at hh
    have hhr := congrArg Complex.re hh
    simpa only [Complex.zero_re,Complex.ofReal_re] using hhr.symm
  obtain ⟨v,hv,hder⟩ := hill_moving_dirichlet_general_derivative_ne hL hq hp t hz'
  exact hv (hder.unique hreal)

theorem hill_complex_positive_dirichlet_zero_iff {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hb : Ici (0:ℝ) ⊆ hillRealSpectrum hq) {E : ℝ} (hE : 0<E) (t : ℝ) :
    hillComplexMovingDirichlet (hillComplexEnergyFrame q L hL hq hp (E:ℂ)) L t=0 ↔
      HillClosedResonance hL hq hp E := by
  rw [hill_complex_moving_dirichlet_real_restriction hL hq hp E t]
  constructor
  · intro h
    have hh := congrArg Complex.re h
    exact (hill_positive_dirichlet_zero_iff hL hq hp hb hE t).1
      (by simpa only [Complex.ofReal_re,Complex.zero_re] using hh)
  · intro h
    rw [(hill_positive_dirichlet_zero_iff hL hq hp hb hE t).2 h,Complex.ofReal_zero]

end SAP

#print axioms SAP.hill_complex_moving_dirichlet_real_restriction
#print axioms SAP.hill_complex_moving_dirichlet_simple_zero
#print axioms SAP.hill_complex_positive_dirichlet_zero_iff

namespace SAP

/-! S064: exact discriminant factors at actual spectral edges. -/
noncomputable def hillComplexDiscriminant {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) (E : ℂ) : ℂ :=
  1-(hillComplexEnergyTrace hL hq hp E/2)^2

theorem hill_complex_trace_real_restriction {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) (E : ℝ) :
    hillComplexEnergyTrace hL hq hp (E:ℂ)=(hillEnergyTrace q L hL hq hp E:ℂ) := by
  obtain ⟨hy,_,_,hr⟩ := hill_complex_energy_frame_real_restriction hL hq hp E L
  unfold hillComplexEnergyTrace hillEnergyTrace
  rw [hy,hr]
  push_cast
  rfl

theorem hill_complex_discriminant_zero_real {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) (E : ℂ)
    (hz : hillComplexDiscriminant hL hq hp E=0) : E.im=0 := by
  apply hill_complex_trace_edge_real (hillComplexEnergyFrame q L hL hq hp E) hL
  unfold hillComplexDiscriminant hillComplexEnergyTrace at hz
  linear_combination -4*hz

theorem hill_real_edge_dichotomy {q : ℝ → ℝ} {L E : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (he : (hillEnergyTrace q L hL hq hp E)^2=4) :
    HillSimpleEdge hL hq hp E ∨ HillClosedResonance hL hq hp E := by
  let F := hillEnergyFrame q L hL hq hp E
  by_cases hj : F.z L≠0 ∨ F.p L≠0
  · exact Or.inl ⟨he,hj⟩
  · push Not at hj
    have hd := hill_frame_det F L
    rw [hj.1,hj.2] at hd
    change (F.y L+F.r L)^2=4 at he
    have heq : F.y L=F.r L := by
      have hh : (F.y L-F.r L)^2=0 := by nlinarith
      nlinarith
    refine Or.inr ⟨F.y L,?_,rfl,hj.1,hj.2,heq.symm⟩
    rw [← heq] at hd
    nlinarith

theorem hill_closed_resonance_not_simple {q : ℝ → ℝ} {L E : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hr : HillClosedResonance hL hq hp E) : ¬ HillSimpleEdge hL hq hp E := by
  obtain ⟨_,_,_,hb,hc,_⟩ := hr
  intro hs
  exact hs.2.elim (fun h => h hb) (fun h => h hc)

theorem hill_complex_trace_simple_edge_derivative {q : ℝ → ℝ} {L E : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (he : HillSimpleEdge hL hq hp E) :
    deriv (hillComplexEnergyTrace hL hq hp) (E:ℂ)≠0 := by
  let D := hillComplexEnergyTrace hL hq hp
  have hd : DifferentiableAt ℂ D (E:ℂ) := (hill_complex_trace_entire hL hq hp (E:ℂ)).differentiableAt
  intro hn
  change deriv D (E:ℂ) = 0 at hn
  have hzero : HasDerivAt D 0 (E:ℂ) := hn ▸ hd.hasDerivAt
  have hr := hzero.real_of_complex
  have hEq : (fun B : ℝ => (D (B:ℂ)).re)=hillEnergyTrace q L hL hq hp := by
    funext B
    change (hillComplexEnergyTrace hL hq hp (B:ℂ)).re=_
    rw [hill_complex_trace_real_restriction hL hq hp B,Complex.ofReal_re]
  rw [hEq,Complex.zero_re] at hr
  exact (hill_energy_jordan_derivative_ne hL hq hp he.1 he.2) hr.deriv

theorem hill_complex_discriminant_simple_edge_derivative {q : ℝ → ℝ} {L E : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (he : HillSimpleEdge hL hq hp E) :
    deriv (hillComplexDiscriminant hL hq hp) (E:ℂ)≠0 := by
  let D := hillComplexEnergyTrace hL hq hp
  have hd : DifferentiableAt ℂ D (E:ℂ) := (hill_complex_trace_entire hL hq hp (E:ℂ)).differentiableAt
  have hD : D (E:ℂ)≠0 := by
    dsimp [D]
    rw [hill_complex_trace_real_restriction hL hq hp E]
    intro hn
    have hh := congrArg Complex.re hn
    simp only [Complex.ofReal_re,Complex.zero_re] at hh
    have ht := he.1
    rw [hh] at ht
    norm_num at ht
  have hder : HasDerivAt (hillComplexDiscriminant hL hq hp)
      (-(D (E:ℂ)*deriv D (E:ℂ))/2) (E:ℂ) := by
    unfold hillComplexDiscriminant
    exact ((hasDerivAt_const (E:ℂ) (1:ℂ)).sub ((hd.hasDerivAt.div_const 2).pow 2)).congr_deriv (by ring)
  rw [hder.deriv]
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hD
    (hill_complex_trace_simple_edge_derivative hL hq hp he))) (by norm_num)

noncomputable def hillComplexMixedGram {q : ℝ → ℝ} {E B : ℂ}
    (F : HillComplexEnergyFrame q E) (G : HillComplexEnergyFrame q B) (L : ℝ) : ℂ :=
  (∫ t in 0..L,F.y t*G.y t)*(∫ t in 0..L,F.z t*G.z t)-
  (∫ t in 0..L,F.z t*G.y t)*(∫ t in 0..L,F.y t*G.z t)

theorem hill_complex_scalar_edge_trace_exact {q : ℝ → ℝ} {E B : ℂ} {L : ℝ} {s : ℂ}
    (F : HillComplexEnergyFrame q E) (G : HillComplexEnergyFrame q B)
    (hs : s^2=1) (ha : F.y L=s) (hb : F.z L=0) (hc : F.p L=0) (hd : F.r L=s) :
    2-s*(G.y L+G.r L)=(B-E)^2*hillComplexMixedGram F G L := by
  obtain ⟨h1,h2,h3,h4⟩ := hill_complex_mixed_frame_transfer F G L
  simp only [ha,hb,hc,hd,zero_mul,sub_zero] at h1 h2 h3 h4
  have hx : s*G.y L-1=(B-E)*(∫ t in 0..L,F.z t*G.y t) := by linear_combination h1
  have hy : s*G.r L-1=-(B-E)*(∫ t in 0..L,F.y t*G.z t) := by linear_combination h4
  have hz : s*G.z L=(B-E)*(∫ t in 0..L,F.z t*G.z t) := by linear_combination h3
  have hw : s*G.p L=-(B-E)*(∫ t in 0..L,F.y t*G.y t) := by linear_combination h2
  have hh : (s*G.y L-1)*(s*G.r L-1)-(s*G.z L)*(s*G.p L)=
      (B-E)^2*hillComplexMixedGram F G L := by
    rw [hx,hy,hz,hw]
    unfold hillComplexMixedGram
    ring
  linear_combination hh-s^2*hill_complex_ode_frame_det G L-hs

theorem hill_complex_mixed_gram_continuous {q : ℝ → ℝ} {L : ℝ} {E : ℂ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (F : HillComplexEnergyFrame q E) :
    Continuous (fun B => hillComplexMixedGram F (hillComplexEnergyFrame q L hL hq hp B) L) := by
  have hy : Continuous F.y := continuous_iff_continuousAt.mpr (fun t => (F.first.1 t).continuousAt)
  have hz : Continuous F.z := continuous_iff_continuousAt.mpr (fun t => (F.second.1 t).continuousAt)
  obtain ⟨hY,_,hZ,_⟩ := hill_complex_actual_frame_joint hL hq hp
  exact ((hill_complex_mixed_integral_continuous (g := fun B t => (hillComplexEnergyFrame q L hL hq hp B).y t) hy hY L).mul
    (hill_complex_mixed_integral_continuous (g := fun B t => (hillComplexEnergyFrame q L hL hq hp B).z t) hz hZ L)).sub
    ((hill_complex_mixed_integral_continuous (g := fun B t => (hillComplexEnergyFrame q L hL hq hp B).y t) hz hY L).mul
      (hill_complex_mixed_integral_continuous (g := fun B t => (hillComplexEnergyFrame q L hL hq hp B).z t) hy hZ L))

theorem hill_complex_closed_resonance_factor {q : ℝ → ℝ} {L E : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hr : HillClosedResonance hL hq hp E) :
    ∃ K : ℂ → ℂ, Continuous K ∧ ∀ B,
      hillComplexDiscriminant hL hq hp B=(B-(E:ℂ))^2*K B := by
  obtain ⟨s,hs,ha,hb,hc,hd⟩ := hr
  let F := hillComplexEnergyFrame q L hL hq hp (E:ℂ)
  let G := hillComplexEnergyFrame q L hL hq hp
  let D := hillComplexEnergyTrace hL hq hp
  obtain ⟨hya,hpa,hza,hra⟩ := hill_complex_energy_frame_real_restriction hL hq hp E L
  have ha' : F.y L=(s:ℂ) := by rw [hya,ha]
  have hb' : F.z L=0 := by rw [hza,hb,Complex.ofReal_zero]
  have hc' : F.p L=0 := by rw [hpa,hc,Complex.ofReal_zero]
  have hd' : F.r L=(s:ℂ) := by rw [hra,hd]
  have hs' : (s:ℂ)^2=1 := by exact_mod_cast hs
  let K := fun B => hillComplexMixedGram F (G B) L*(2+(s:ℂ)*D B)/4
  refine ⟨K,?_,?_⟩
  · have hD : Continuous D := continuous_iff_continuousAt.mpr
      (fun B => (hill_complex_trace_entire hL hq hp B).continuousAt)
    exact ((hill_complex_mixed_gram_continuous hL hq hp F).mul
      (continuous_const.add (continuous_const.mul hD))).div_const 4
  · intro B
    have hh := hill_complex_scalar_edge_trace_exact F (G B) hs' ha' hb' hc' hd'
    change 2-(s:ℂ)*D B=(B-(E:ℂ))^2*hillComplexMixedGram F (G B) L at hh
    change 1-(D B/2)^2=(B-(E:ℂ))^2*K B
    dsimp [K]
    linear_combination (2+(s:ℂ)*D B)/4*hh+(D B)^2/4*hs'

end SAP

#print axioms SAP.hill_complex_trace_real_restriction
#print axioms SAP.hill_complex_discriminant_zero_real
#print axioms SAP.hill_real_edge_dichotomy
#print axioms SAP.hill_closed_resonance_not_simple
#print axioms SAP.hill_complex_trace_simple_edge_derivative
#print axioms SAP.hill_complex_discriminant_simple_edge_derivative
#print axioms SAP.hill_complex_scalar_edge_trace_exact
#print axioms SAP.hill_complex_mixed_gram_continuous
#print axioms SAP.hill_complex_closed_resonance_factor


namespace SAP

/-! S065: nondegenerate resonance factors and entire cancellation. -/
theorem hill_complex_interval_real_lift (f : ℝ → ℝ) (_hf : Continuous f) (L : ℝ) :
    (∫ t in 0..L, (f t : ℂ)) = Complex.ofReal (∫ t in 0..L, f t) := by
  rw [intervalIntegral.integral_ofReal]

theorem hill_complex_gram_diagonal_real {q : ℝ → ℝ} {L E : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) :
    hillComplexMixedGram (hillComplexEnergyFrame q L hL hq hp (E:ℂ))
      (hillComplexEnergyFrame q L hL hq hp (E:ℂ)) L =
    (hillMixedGram (hillEnergyFrame q L hL hq hp E) (hillEnergyFrame q L hL hq hp E) L : ℂ) := by
  let F := hillEnergyFrame q L hL hq hp E
  let G := hillComplexEnergyFrame q L hL hq hp (E:ℂ)
  have hy : G.y = fun t => (F.y t:ℂ) := funext fun t => (hill_complex_energy_frame_real_restriction hL hq hp E t).1
  have hz : G.z = fun t => (F.z t:ℂ) := funext fun t => (hill_complex_energy_frame_real_restriction hL hq hp E t).2.2.1
  obtain ⟨hY,hZ⟩ := hill_frame_positions_continuous F
  change hillComplexMixedGram G G L = (hillMixedGram F F L:ℂ)
  have hyy : (∫ t in 0..L, (F.y t:ℂ)*(F.y t:ℂ)) =
      Complex.ofReal (∫ t in 0..L, F.y t*F.y t) := by
    have he : (fun t : ℝ => (F.y t : ℂ) * (F.y t : ℂ)) =
        (fun t : ℝ => Complex.ofReal (F.y t * F.y t)) :=
      funext fun t => (Complex.ofReal_mul (F.y t) (F.y t)).symm
    exact (congrArg (fun g : ℝ → ℂ => ∫ t in 0..L, g t) he).trans
      (hill_complex_interval_real_lift (fun t => F.y t * F.y t) (hY.mul hY) L)
  have hzz : (∫ t in 0..L, (F.z t:ℂ)*(F.z t:ℂ)) =
      Complex.ofReal (∫ t in 0..L, F.z t*F.z t) := by
    have he : (fun t : ℝ => (F.z t : ℂ) * (F.z t : ℂ)) =
        (fun t : ℝ => Complex.ofReal (F.z t * F.z t)) :=
      funext fun t => (Complex.ofReal_mul (F.z t) (F.z t)).symm
    exact (congrArg (fun g : ℝ → ℂ => ∫ t in 0..L, g t) he).trans
      (hill_complex_interval_real_lift (fun t => F.z t * F.z t) (hZ.mul hZ) L)
  have hzy : (∫ t in 0..L, (F.z t:ℂ)*(F.y t:ℂ)) =
      Complex.ofReal (∫ t in 0..L, F.z t*F.y t) := by
    have he : (fun t : ℝ => (F.z t : ℂ) * (F.y t : ℂ)) =
        (fun t : ℝ => Complex.ofReal (F.z t * F.y t)) :=
      funext fun t => (Complex.ofReal_mul (F.z t) (F.y t)).symm
    exact (congrArg (fun g : ℝ → ℂ => ∫ t in 0..L, g t) he).trans
      (hill_complex_interval_real_lift (fun t => F.z t * F.y t) (hZ.mul hY) L)
  have hyz : (∫ t in 0..L, (F.y t:ℂ)*(F.z t:ℂ)) =
      Complex.ofReal (∫ t in 0..L, F.y t*F.z t) := by
    have he : (fun t : ℝ => (F.y t : ℂ) * (F.z t : ℂ)) =
        (fun t : ℝ => Complex.ofReal (F.y t * F.z t)) :=
      funext fun t => (Complex.ofReal_mul (F.y t) (F.z t)).symm
    exact (congrArg (fun g : ℝ → ℂ => ∫ t in 0..L, g t) he).trans
      (hill_complex_interval_real_lift (fun t => F.y t * F.z t) (hY.mul hZ) L)
  unfold hillComplexMixedGram hillMixedGram
  rw [hy,hz]
  change ((∫ t in 0..L, (F.y t:ℂ)*(F.y t:ℂ)) *
      (∫ t in 0..L, (F.z t:ℂ)*(F.z t:ℂ))) -
      ((∫ t in 0..L, (F.z t:ℂ)*(F.y t:ℂ)) *
      (∫ t in 0..L, (F.y t:ℂ)*(F.z t:ℂ))) = _
  rw [hyy,hzz,hzy,hyz]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul]

theorem hill_complex_gram_diagonal_ne {q : ℝ → ℝ} {L E : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) :
    hillComplexMixedGram (hillComplexEnergyFrame q L hL hq hp (E:ℂ))
      (hillComplexEnergyFrame q L hL hq hp (E:ℂ)) L ≠ 0 := by
  rw [hill_complex_gram_diagonal_real hL hq hp, hill_mixed_gram_diagonal]
  exact_mod_cast (hill_gram_positive (hillEnergyFrame q L hL hq hp E) hL).2.ne'

theorem hill_complex_closed_resonance_exact_factor {q : ℝ → ℝ} {L E : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hr : HillClosedResonance hL hq hp E) :
    ∃ K : ℂ → ℂ, Continuous K ∧ K (E:ℂ) ≠ 0 ∧ ∀ B,
      hillComplexDiscriminant hL hq hp B=(B-(E:ℂ))^2*K B := by
  obtain ⟨s,hs,ha,hb,hc,hd⟩ := hr
  let F := hillComplexEnergyFrame q L hL hq hp (E:ℂ)
  let G := hillComplexEnergyFrame q L hL hq hp
  let D := hillComplexEnergyTrace hL hq hp
  obtain ⟨hya,hpa,hza,hra⟩ := hill_complex_energy_frame_real_restriction hL hq hp E L
  have ha' : F.y L=(s:ℂ) := by rw [hya,ha]
  have hb' : F.z L=0 := by rw [hza,hb,Complex.ofReal_zero]
  have hc' : F.p L=0 := by rw [hpa,hc,Complex.ofReal_zero]
  have hd' : F.r L=(s:ℂ) := by rw [hra,hd]
  have hs' : (s:ℂ)^2=1 := by exact_mod_cast hs
  let K := fun B => hillComplexMixedGram F (G B) L*(2+(s:ℂ)*D B)/4
  refine ⟨K,?_,?_,?_⟩
  · have hD : Continuous D := continuous_iff_continuousAt.mpr
      (fun B => (hill_complex_trace_entire hL hq hp B).continuousAt)
    exact ((hill_complex_mixed_gram_continuous hL hq hp F).mul
      (continuous_const.add (continuous_const.mul hD))).div_const 4
  · have hDE : D (E:ℂ) = 2*(s:ℂ) := by
      change F.y L+F.r L = _
      rw [ha',hd']
      ring
    have hunit : (2+(s:ℂ)*D (E:ℂ))/4=1 := by
      rw [hDE]
      linear_combination hs'/2
    change hillComplexMixedGram F F L*(2+(s:ℂ)*D (E:ℂ))/4 ≠ 0
    rw [mul_div_assoc,hunit,mul_one]
    exact hill_complex_gram_diagonal_ne hL hq hp
  · intro B
    have hh := hill_complex_scalar_edge_trace_exact F (G B) hs' ha' hb' hc' hd'
    change 2-(s:ℂ)*D B=(B-(E:ℂ))^2*hillComplexMixedGram F (G B) L at hh
    change 1-(D B/2)^2=(B-(E:ℂ))^2*K B
    dsimp [K]
    linear_combination (2+(s:ℂ)*D B)/4*hh+(D B)^2/4*hs'


/-- Entire division by a single zero, including the value at the centre. -/
theorem hill_entire_dslope (f : ℂ → ℂ) (hf : ∀ z, AnalyticAt ℂ f z) (a : ℂ) :
    ∀ z, AnalyticAt ℂ (dslope f a) z := by
  have hd : DifferentiableOn ℂ f (Set.univ : Set ℂ) := fun z _ => (hf z).differentiableAt.differentiableWithinAt
  have hb := (Complex.differentiableOn_dslope (show (Set.univ : Set ℂ) ∈ 𝓝 a from univ_mem)).2 hd
  have hc : Differentiable ℂ (dslope f a) := fun z =>
    (hb z (Set.mem_univ z)).differentiableAt univ_mem
  exact hc.analyticAt

theorem hill_entire_linear_factor (f : ℂ → ℂ) (hf : ∀ z, AnalyticAt ℂ f z)
    (a : ℂ) (ha : f a = 0) :
    ∃ g : ℂ → ℂ, (∀ z, AnalyticAt ℂ g z) ∧ g a = deriv f a ∧
      ∀ z, f z=(z-a)*g z := by
  refine ⟨dslope f a,hill_entire_dslope f hf a,dslope_same f a,?_⟩
  intro z
  simpa only [ha,sub_zero,smul_eq_mul] using (sub_smul_dslope f a z).symm

/-- A continuous factor is unique also at the cancelled zero. -/
theorem hill_cancel_power_centre (f g : ℂ → ℂ) (a : ℂ) (n : ℕ)
    (hf : ContinuousAt f a) (hg : ContinuousAt g a)
    (he : ∀ z, (z-a)^n*f z=(z-a)^n*g z) : f a=g a := by
  have heq : f =ᶠ[𝓝[≠] a] g := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hn : z≠a := by simpa using hz
    exact mul_left_cancel₀ (pow_ne_zero n (sub_ne_zero.mpr hn)) (he z)
  have ht : Tendsto f (𝓝[≠] a) (𝓝 (f a)) := hf.mono_left nhdsWithin_le_nhds
  have ht' : Tendsto g (𝓝[≠] a) (𝓝 (g a)) := hg.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique ht (ht'.congr' heq.symm)

/-- The continuous quadratic factor of an entire function is itself entire. -/
theorem hill_entire_quadratic_factor (f K : ℂ → ℂ) (a : ℂ)
    (hf : ∀ z, AnalyticAt ℂ f z) (hK : Continuous K)
    (he : ∀ z, f z=(z-a)^2*K z) :
    ∀ z, AnalyticAt ℂ K z := by
  have h0 : f a=0 := by rw [he]; simp
  obtain ⟨g,hg,_,hfg⟩ := hill_entire_linear_factor f hf a h0
  have hprod : ∀ z, (z-a)*g z=(z-a)*((z-a)*K z) := by
    intro z
    rw [← hfg,he]
    ring
  have hprod' : ∀ z, (z-a)^1*g z=(z-a)^1*((z-a)*K z) := by
    simpa only [pow_one] using hprod
  have hg0 : g a=0 := by
    have hc := hill_cancel_power_centre g (fun z => (z-a)*K z) a 1 (hg a).continuousAt
      ((continuous_id.sub continuous_const).mul hK).continuousAt hprod'
    simpa using hc
  obtain ⟨j,hj,_,hgj⟩ := hill_entire_linear_factor g hg a hg0
  have hh : ∀ z, (z-a)^2*j z=(z-a)^2*K z := by
    intro z
    calc
      (z-a)^2*j z=(z-a)*g z := by rw [hgj]; ring
      _=f z := (hfg z).symm
      _=_ := he z
  have heq : j=K := by
    funext z
    by_cases hz : z=a
    · subst z
      exact hill_cancel_power_centre j K a 2 (hj a).continuousAt hK.continuousAt hh
    · exact mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr hz)) (hh z)
  rw [← heq]
  exact hj

theorem hill_complex_closed_resonance_entire_factor {q : ℝ → ℝ} {L E : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hr : HillClosedResonance hL hq hp E) :
    ∃ K : ℂ → ℂ, (∀ z, AnalyticAt ℂ K z) ∧ K (E:ℂ) ≠ 0 ∧
      ∀ B, hillComplexDiscriminant hL hq hp B=(B-(E:ℂ))^2*K B := by
  obtain ⟨K,hK,hn,he⟩ := hill_complex_closed_resonance_exact_factor hL hq hp hr
  exact ⟨K,hill_entire_quadratic_factor _ K _ (hill_complex_discriminant_entire hL hq hp) hK he,hn,he⟩

/-- The quotient after double-zero cancellation has an analytic extension locally. -/
theorem hill_resonance_quotient_local (D Q R K V : ℂ → ℂ) (a : ℂ)
    (hK : AnalyticAt ℂ K a) (hV : AnalyticAt ℂ V a) (hR : AnalyticAt ℂ R a)
    (hn : K a≠0) (hD : ∀ z, D z=(z-a)^2*K z)
    (hQ : ∀ z, Q z=(z-a)*V z) :
    ∃ U : ℂ → ℂ, AnalyticAt ℂ U a ∧ ∀ z, D z≠0 → U z=R z*(Q z)^2/D z := by
  refine ⟨fun z => R z*(V z)^2/K z, (hR.mul (hV.pow 2)).div hK hn, ?_⟩
  intro z hz
  have hd := hD z
  have hk : K z≠0 := by intro h; apply hz; rw [hd,h,mul_zero]
  have ha : z-a≠0 := by intro h; apply hz; rw [hd,h]; simp
  rw [hD,hQ]
  field_simp

end SAP

#print axioms SAP.hill_complex_interval_real_lift
#print axioms SAP.hill_complex_gram_diagonal_real
#print axioms SAP.hill_complex_gram_diagonal_ne
#print axioms SAP.hill_complex_closed_resonance_exact_factor
#print axioms SAP.hill_entire_dslope
#print axioms SAP.hill_entire_linear_factor
#print axioms SAP.hill_cancel_power_centre
#print axioms SAP.hill_entire_quadratic_factor
#print axioms SAP.hill_complex_closed_resonance_entire_factor
#print axioms SAP.hill_resonance_quotient_local

namespace SAP

/-! S066--S075: global cancellation and analytic finite-gap reduction.
The polynomial growth theorem is kept separate from its spectral application:
no high-energy asymptotic or polynomiality is assumed in the entire extension. -/

theorem hill_complex_real_energy_of_im_zero (z : ℂ) (hz : z.im=0) : (z.re:ℂ)=z := by
  apply Complex.ext
  · simp
  · simpa only [Complex.ofReal_im] using hz.symm

theorem hill_complex_discriminant_real_restriction {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) (E : ℝ) :
    hillComplexDiscriminant hL hq hp (E:ℂ)=
      ((1-(hillEnergyTrace q L hL hq hp E/2)^2 : ℝ):ℂ) := by
  unfold hillComplexDiscriminant
  rw [hill_complex_trace_real_restriction hL hq hp E]
  push_cast
  rfl

theorem hill_complex_discriminant_zero_iff {q : ℝ → ℝ} {L E : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) :
    hillComplexDiscriminant hL hq hp (E:ℂ)=0 ↔
      (hillEnergyTrace q L hL hq hp E)^2=4 := by
  rw [hill_complex_discriminant_real_restriction hL hq hp E]
  constructor
  · intro h
    have hr := congrArg Complex.re h
    simp only [Complex.ofReal_re,Complex.zero_re] at hr
    nlinarith
  · intro h
    have hr : 1-(hillEnergyTrace q L hL hq hp E/2)^2=0 := by nlinarith
    rw [hr,Complex.ofReal_zero]

theorem hill_complex_closed_resonance_dirichlet_zero {q : ℝ → ℝ} {L E : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hr : HillClosedResonance hL hq hp E) (t : ℝ) :
    hillComplexMovingDirichlet (hillComplexEnergyFrame q L hL hq hp (E:ℂ)) L t=0 := by
  rw [hill_complex_moving_dirichlet_real_restriction hL hq hp E t,
    hill_closed_resonance_dirichlet_zero hL hq hp hr t,Complex.ofReal_zero]

theorem hill_complex_closed_resonance_discriminant_zero {q : ℝ → ℝ} {L E : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hr : HillClosedResonance hL hq hp E) :
    hillComplexDiscriminant hL hq hp (E:ℂ)=0 := by
  obtain ⟨K,_,_,he⟩ := hill_complex_closed_resonance_exact_factor hL hq hp hr
  rw [he]
  simp

/-- Entire linear factor at every simple edge, with a nonzero centre. -/
theorem hill_complex_simple_edge_entire_factor {q : ℝ → ℝ} {L E : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (he : HillSimpleEdge hL hq hp E) :
    ∃ K : ℂ → ℂ, (∀ z, AnalyticAt ℂ K z) ∧ K (E:ℂ)≠0 ∧
      ∀ B, hillComplexDiscriminant hL hq hp B=(B-(E:ℂ))*K B := by
  obtain ⟨K,hK,hc,heq⟩ := hill_entire_linear_factor (hillComplexDiscriminant hL hq hp)
    (hill_complex_discriminant_entire hL hq hp) (E:ℂ)
    ((hill_complex_discriminant_zero_iff hL hq hp).2 he.1)
  exact ⟨K,hK,by rw [hc]; exact hill_complex_discriminant_simple_edge_derivative hL hq hp he,heq⟩

/-- Classification of all complex zeros by actual monodromy data. -/
theorem hill_complex_discriminant_zero_classification {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) (a : ℂ)
    (ha : hillComplexDiscriminant hL hq hp a=0) :
    ∃ E : ℝ, (E:ℂ)=a ∧ (HillSimpleEdge hL hq hp E ∨ HillClosedResonance hL hq hp E) := by
  have hE := hill_complex_real_energy_of_im_zero a (hill_complex_discriminant_zero_real hL hq hp a ha)
  refine ⟨a.re,hE,hill_real_edge_dichotomy hL hq hp ?_⟩
  apply (hill_complex_discriminant_zero_iff hL hq hp).1
  rwa [hE]

theorem hill_entire_factor_isolated (D K : ℂ → ℂ) (a : ℂ) (n : ℕ)
    (hK : ContinuousAt K a) (hn : K a≠0) (he : ∀ z, D z=(z-a)^n*K z) :
    ∀ᶠ z in 𝓝 a, z=a ∨ D z≠0 := by
  have hnear : ∀ᶠ z in 𝓝 a, K z≠0 :=
    hK (isOpen_ne.mem_nhds hn)
  filter_upwards [hnear] with z hz
  by_cases h : z=a
  · exact Or.inl h
  · exact Or.inr (by rw [he]; exact mul_ne_zero (pow_ne_zero n (sub_ne_zero.mpr h)) hz)

theorem hill_complex_discriminant_isolated {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) (a : ℂ) :
    ∀ᶠ z in 𝓝 a, z=a ∨ hillComplexDiscriminant hL hq hp z≠0 := by
  by_cases ha : hillComplexDiscriminant hL hq hp a=0
  · obtain ⟨E,hE,he|hr⟩ := hill_complex_discriminant_zero_classification hL hq hp a ha
    · obtain ⟨K,hK,hn,hf⟩ := hill_complex_simple_edge_entire_factor hL hq hp he
      rw [← hE]
      apply hill_entire_factor_isolated _ K _ 1 (hK _).continuousAt hn
      intro z
      simpa only [pow_one] using hf z
    · obtain ⟨K,hK,hn,hf⟩ := hill_complex_closed_resonance_entire_factor hL hq hp hr
      rw [← hE]
      exact hill_entire_factor_isolated _ K _ 2 (hK _).continuousAt hn hf
  · have hc : ContinuousAt (hillComplexDiscriminant hL hq hp) a :=
      (hill_complex_discriminant_entire hL hq hp a).continuousAt
    filter_upwards [hc (isOpen_ne.mem_nhds ha)] with z hz
    exact Or.inr hz

/-- A finite product of linear energy factors, with complex argument. -/
noncomputable def hillComplexEndpointProduct (A : Finset ℝ) (z : ℂ) : ℂ :=
  ∏ e ∈ A, (z-(e:ℂ))

theorem hill_complex_endpoint_product_entire (A : Finset ℝ) (a : ℂ) :
    AnalyticAt ℂ (hillComplexEndpointProduct A) a := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    have heq : hillComplexEndpointProduct ∅ = fun _ : ℂ => (1:ℂ) := by
      funext z
      simp [hillComplexEndpointProduct]
    rw [heq]
    exact analyticAt_const
  | @insert e A he ih =>
    have hlin : AnalyticAt ℂ (fun z : ℂ => z-(e:ℂ)) a := analyticAt_id.sub analyticAt_const
    have heq : hillComplexEndpointProduct (insert e A) =
        fun z => (z-(e:ℂ))*hillComplexEndpointProduct A z := by
      funext z
      simp only [hillComplexEndpointProduct,Finset.prod_insert he]
    rw [heq]
    exact hlin.mul ih

theorem hill_complex_endpoint_product_zero_iff (A : Finset ℝ) (z : ℂ) :
    hillComplexEndpointProduct A z=0 ↔ ∃ e ∈ A, z=(e:ℂ) := by
  classical
  unfold hillComplexEndpointProduct
  rw [Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨e,he,hz⟩
    exact ⟨e,he,sub_eq_zero.mp hz⟩
  · rintro ⟨e,he,hz⟩
    exact ⟨e,he,sub_eq_zero.mpr hz⟩

theorem hill_complex_endpoint_product_real (A : Finset ℝ) (E : ℝ) :
    hillComplexEndpointProduct A (E:ℂ)=Complex.ofReal ((hillEndpointPolynomial A).eval E) := by
  classical
  rw [hill_endpoint_polynomial_eval]
  induction A using Finset.induction_on with
  | empty => simp [hillComplexEndpointProduct]
  | @insert e A he ih =>
    unfold hillComplexEndpointProduct at ih ⊢
    rw [Finset.prod_insert he,Finset.prod_insert he,Complex.ofReal_mul,← ih,Complex.ofReal_sub]

theorem hill_complex_endpoint_product_simple_factor (A : Finset ℝ) (e : ℝ) (he : e∈A) :
    ∃ V : ℂ → ℂ, (∀ z, AnalyticAt ℂ V z) ∧ V (e:ℂ)≠0 ∧
      ∀ z, hillComplexEndpointProduct A z=(z-(e:ℂ))*V z := by
  classical
  refine ⟨hillComplexEndpointProduct (A.erase e),hill_complex_endpoint_product_entire _,?_,?_⟩
  · intro h
    obtain ⟨f,hf,hfe⟩ := (hill_complex_endpoint_product_zero_iff _ _).1 h
    have h : e=f := by exact_mod_cast hfe
    subst f
    exact (Finset.notMem_erase e A) hf
  · intro z
    have hA : insert e (A.erase e)=A := Finset.insert_erase he
    conv_lhs => rw [← hA]
    simp only [hillComplexEndpointProduct,Finset.prod_insert (Finset.notMem_erase e A)]

/-- General simple-edge cancellation, including a possible simultaneous
Dirichlet zero. -/
theorem hill_simple_edge_quotient_local (D Q R K V : ℂ → ℂ) (a : ℂ)
    (hK : AnalyticAt ℂ K a) (hQ : AnalyticAt ℂ Q a) (hV : AnalyticAt ℂ V a)
    (hn : K a≠0) (hD : ∀ z, D z=(z-a)*K z)
    (hR : ∀ z, R z=(z-a)*V z) :
    ∃ U : ℂ → ℂ, AnalyticAt ℂ U a ∧ ∀ z, D z≠0 → U z=R z*(Q z)^2/D z := by
  refine ⟨fun z => V z*(Q z)^2/K z,(hV.mul (hQ.pow 2)).div hK hn,?_⟩
  intro z hz
  have hk : K z≠0 := by intro h; apply hz; rw [hD,h,mul_zero]
  have ha : z-a≠0 := by intro h; apply hz; rw [hD,h,zero_mul]
  rw [hD,hR]
  field_simp

/-- Glue analytic germs without assigning totalized zero-division values at
removed singularities. The local witnesses agree off the discrete zero set. -/
theorem hill_glue_analytic_quotient (D N : ℂ → ℂ)
    (hi : ∀ a, ∀ᶠ z in 𝓝 a, z=a ∨ D z≠0)
    (hl : ∀ a, ∃ V : ℂ → ℂ, AnalyticAt ℂ V a ∧ ∀ z, D z≠0 → V z=N z/D z) :
    ∃ U : ℂ → ℂ, (∀ a, AnalyticAt ℂ U a) ∧ ∀ z, D z≠0 → U z=N z/D z := by
  classical
  choose V hV he using hl
  refine ⟨fun z => V z z,?_,fun z hz => he z z hz⟩
  intro a
  apply (hV a).congr
  filter_upwards [hi a] with z hz
  rcases hz with h|h
  · subst z
    rfl
  · exact (he a z h).trans (he z z h).symm

/-- Uniqueness of a continuous extension at all centres. -/
theorem hill_analytic_quotient_unique (D N U V : ℂ → ℂ)
    (hi : ∀ a, ∀ᶠ z in 𝓝 a, z=a ∨ D z≠0)
    (hU : Continuous U) (hV : Continuous V)
    (hu : ∀ z, D z≠0 → U z=N z/D z)
    (hv : ∀ z, D z≠0 → V z=N z/D z) : U=V := by
  funext a
  have he : U =ᶠ[𝓝[≠] a] V := by
    filter_upwards [(hi a).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hn
    have hne : z≠a := hn
    exact (hu z (hz.resolve_left hne)).trans (hv z (hz.resolve_left hne)).symm
  exact tendsto_nhds_unique (hU.continuousAt.mono_left nhdsWithin_le_nhds)
    ((hV.continuousAt.mono_left nhdsWithin_le_nhds).congr' he.symm)

/-- Global identity also at a cancelled point, by continuity. -/
theorem hill_analytic_quotient_identity (D N U : ℂ → ℂ)
    (hi : ∀ a, ∀ᶠ z in 𝓝 a, z=a ∨ D z≠0)
    (hD : Continuous D) (hN : Continuous N) (hU : Continuous U)
    (hu : ∀ z, D z≠0 → U z=N z/D z) : ∀ z, D z*U z=N z := by
  intro a
  have he : (fun z => D z*U z) =ᶠ[𝓝[≠] a] N := by
    filter_upwards [(hi a).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hn
    have hne : z≠a := hn
    have hd := hz.resolve_left hne
    change D z*U z=N z
    rw [hu z hd]
    field_simp
  exact tendsto_nhds_unique ((hD.mul hU).continuousAt.mono_left nhdsWithin_le_nhds)
    ((hN.continuousAt.mono_left nhdsWithin_le_nhds).congr' he.symm)

/-- The actual global quotient exists for every time slice and the finite set
of genuine edges. This is a global statement, not just local divisibility. -/
theorem hill_complex_reduced_square_entire {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (A : Finset ℝ) (hA : ∀ E, E∈A ↔ HillSimpleEdge hL hq hp E) (t : ℝ) :
    let D := hillComplexDiscriminant hL hq hp
    let Q := fun z => hillComplexMovingDirichlet (hillComplexEnergyFrame q L hL hq hp z) L t
    let R := hillComplexEndpointProduct A
    ∃ U : ℂ → ℂ, (∀ z, AnalyticAt ℂ U z) ∧
      (∀ z, D z≠0 → U z=R z*(Q z)^2/D z) ∧
      ∀ z, D z*U z=R z*(Q z)^2 := by
  let D := hillComplexDiscriminant hL hq hp
  let Q := fun z => hillComplexMovingDirichlet (hillComplexEnergyFrame q L hL hq hp z) L t
  let R := hillComplexEndpointProduct A
  have hD (z : ℂ) : AnalyticAt ℂ D z := hill_complex_discriminant_entire hL hq hp z
  have hQ (z : ℂ) : AnalyticAt ℂ Q z := hill_complex_moving_dirichlet_entire hL hq hp z t
  have hR (z : ℂ) : AnalyticAt ℂ R z := hill_complex_endpoint_product_entire A z
  have hloc (a : ℂ) : ∃ V : ℂ → ℂ, AnalyticAt ℂ V a ∧
      ∀ z, D z≠0 → V z=R z*(Q z)^2/D z := by
    by_cases ha : D a=0
    · obtain ⟨E,hE,he|hr⟩ := hill_complex_discriminant_zero_classification hL hq hp a ha
      · obtain ⟨K,hK,hn,hf⟩ := hill_complex_simple_edge_entire_factor hL hq hp he
        obtain ⟨V,hV,_,hv⟩ := hill_complex_endpoint_product_simple_factor A E ((hA E).2 he)
        rw [← hE]
        exact hill_simple_edge_quotient_local D Q R K V (E:ℂ) (hK _) (hQ _) (hV _) hn hf hv
      · obtain ⟨K,hK,hn,hf⟩ := hill_complex_closed_resonance_entire_factor hL hq hp hr
        have hz : Q (E:ℂ)=0 := hill_complex_closed_resonance_dirichlet_zero hL hq hp hr t
        obtain ⟨V,hV,_,hv⟩ := hill_entire_linear_factor Q hQ (E:ℂ) hz
        rw [← hE]
        exact hill_resonance_quotient_local D Q R K V (E:ℂ) (hK _) (hV _) (hR _) hn hf hv
    · exact ⟨fun z => R z*(Q z)^2/D z,((hR a).mul ((hQ a).pow 2)).div (hD a) ha,fun _ _ => rfl⟩
  have hi := hill_complex_discriminant_isolated hL hq hp
  obtain ⟨U,hU,hu⟩ := hill_glue_analytic_quotient D (fun z => R z*(Q z)^2) hi hloc
  have hcD : Continuous D := continuous_iff_continuousAt.mpr (fun z => (hD z).continuousAt)
  have hcQ : Continuous Q := continuous_iff_continuousAt.mpr (fun z => (hQ z).continuousAt)
  have hcR : Continuous R := continuous_iff_continuousAt.mpr (fun z => (hR z).continuousAt)
  have hcU : Continuous U := continuous_iff_continuousAt.mpr (fun z => (hU z).continuousAt)
  exact ⟨U,hU,hu,hill_analytic_quotient_identity D _ U hi hcD (hcR.mul (hcQ.pow 2)) hcU hu⟩

/-- A common finite set of genuine edges works for all time slices. -/
theorem hill_gapless_global_reduced_square {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hb : Ici (0:ℝ) ⊆ hillRealSpectrum hq) :
    ∃ A : Finset ℝ, (∀ E, E∈A ↔ HillSimpleEdge hL hq hp E) ∧
      ∃ U : ℝ → ℂ → ℂ, (∀ t z, AnalyticAt ℂ (U t) z) ∧
        ∀ t z, hillComplexDiscriminant hL hq hp z*U t z=
          hillComplexEndpointProduct A z*
            (hillComplexMovingDirichlet (hillComplexEnergyFrame q L hL hq hp z) L t)^2 := by
  classical
  obtain ⟨A,hA,_,_,_⟩ := hill_simple_edge_polynomial_exists hL hq hp hb
  have h (t : ℝ) := hill_complex_reduced_square_entire hL hq hp A hA t
  choose U hU _ he using h
  exact ⟨A,hA,U,hU,he⟩

/-! High-energy normalization: a sharp estimate in the square-root energy
variable. The coefficient is 2 |Im w| + Q/|w| rather than a multiple of |w|.
This is needed to cancel the large exponential in the discriminant quotient. -/

theorem hill_complex_square_energy_defect (w : ℂ) :
    ‖((‖w‖^2:ℝ):ℂ)-w^2‖=2*‖w‖*|w.im| := by
  have h := hill_complex_norm_square w
  have hs : ‖((‖w‖^2:ℝ):ℂ)-w^2‖^2=(2*‖w‖*|w.im|)^2 := by
    rw [hill_complex_norm_square]
    simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,pow_two,Complex.mul_re,Complex.mul_im,zero_sub]
    have ha : |w.im| * |w.im| = w.im * w.im := by
      simpa only [pow_two] using sq_abs w.im
    have hb : ‖w‖*‖w‖=w.re*w.re+w.im*w.im := by simpa only [pow_two] using h
    calc
      _ = 4 * (w.re*w.re+w.im*w.im) * (w.im*w.im) := by rw [hb]; ring
      _ = 4 * (‖w‖*‖w‖) * (|w.im| * |w.im|) := by rw [hb,ha]
      _ = _ := by ring
  have hn : 0≤2*‖w‖*|w.im| := by positivity
  nlinarith [norm_nonneg (((‖w‖^2:ℝ):ℂ)-w^2)]

theorem hill_complex_perturbed_energy_defect (w : ℂ) (q Q : ℝ) (hq : |q|≤Q) :
    ‖((‖w‖^2:ℝ):ℂ)-(w^2+(q:ℂ))‖≤2*‖w‖*|w.im|+Q := by
  calc
    _ = ‖(((‖w‖^2:ℝ):ℂ)-w^2)-(q:ℂ)‖ := by congr 1; ring
    _ ≤ ‖((‖w‖^2:ℝ):ℂ)-w^2‖+‖(q:ℂ)‖ := norm_sub_le _ _
    _ ≤ _ := by rw [hill_complex_square_energy_defect,Complex.norm_real,Real.norm_eq_abs]; linarith

/-- Algebraic cross term bound, keeping real and imaginary components together. -/
theorem hill_complex_weighted_cross_norm (rho : ℝ) (_hr : 0<rho) (y p : ℂ) :
    rho*(2*‖y‖*‖p‖)≤rho^2*‖y‖^2+‖p‖^2 := by
  nlinarith [sq_nonneg (rho*‖y‖-‖p‖)]

theorem hill_complex_weighted_energy_norm (rho : ℝ) (y p : ℝ → ℂ) (t : ℝ) :
    hillComplexWeightedEnergy rho y p t=rho^2*‖y t‖^2+‖p t‖^2 := by
  unfold hillComplexWeightedEnergy
  rw [hill_complex_norm_square,hill_complex_norm_square]
  ring

/-- The exact derivative is the real part of one complex product. -/
theorem hill_complex_weighted_energy_derivative_product {q : ℝ → ℝ} {E : ℂ} {y p : ℝ → ℂ}
    (h : HillComplexODESolution q E y p) (rho t : ℝ) :
    HasDerivAt (hillComplexWeightedEnergy rho y p)
      (2*((((rho^2:ℝ):ℂ)-(E+(q t:ℂ)))*y t*star (p t)).re) t := by
  apply (hill_complex_weighted_energy_derivative h rho t).congr_deriv
  simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.star_def,
    Complex.conj_re,Complex.conj_im,add_zero,zero_sub]
  ring

theorem hill_complex_weighted_energy_sharp_derivative {q : ℝ → ℝ} {w : ℂ} {y p : ℝ → ℂ}
    (hw : w≠0) (Q : ℝ) (hQ : 0≤Q) (hq : ∀ t, |q t|≤Q) (t : ℝ) :
    |2*((((‖w‖^2:ℝ):ℂ)-(w^2+(q t:ℂ)))*y t*star (p t)).re| ≤
      (2*|w.im|+Q/‖w‖)*hillComplexWeightedEnergy ‖w‖ y p t := by
  let C := (((‖w‖^2:ℝ):ℂ)-(w^2+(q t:ℂ)))
  have hr : 0<‖w‖ := norm_pos_iff.mpr hw
  have hC := hill_complex_perturbed_energy_defect w (q t) Q (hq t)
  have hx := hill_complex_weighted_cross_norm ‖w‖ hr (y t) (p t)
  have hk : 0≤2*|w.im|+Q/‖w‖ := by positivity
  change |2*(C*y t*star (p t)).re|≤_
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),hill_complex_weighted_energy_norm]
  calc
    _ ≤ 2*‖C*y t*star (p t)‖ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
    _ = ‖C‖*(2*‖y t‖*‖p t‖) := by rw [norm_mul,norm_mul,norm_star]; ring
    _ ≤ (2*‖w‖*|w.im|+Q)*(2*‖y t‖*‖p t‖) := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = (2*|w.im|+Q/‖w‖)*(‖w‖*(2*‖y t‖*‖p t‖)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hx hk

theorem hill_complex_weighted_energy_sharp_bound {q : ℝ → ℝ} {w : ℂ} {y p : ℝ → ℂ}
    (h : HillComplexODESolution q (w^2) y p) (hw : w≠0)
    (Q : ℝ) (hQ : 0≤Q) (hq : ∀ t, |q t|≤Q) (t : ℝ) :
    hillComplexWeightedEnergy ‖w‖ y p t≤
      Real.exp ((2*|w.im|+Q/‖w‖)*|t|)*hillComplexWeightedEnergy ‖w‖ y p 0 := by
  exact hill_energy_gronwall _ _ _ (fun s => hill_complex_weighted_energy_derivative_product h ‖w‖ s)
    (fun s => hill_complex_weighted_energy_sharp_derivative hw Q hQ hq s) t

/-- Squared bounds for each normalized fundamental solution. -/
theorem hill_complex_frame_sharp_bound {q : ℝ → ℝ} {w : ℂ}
    (F : HillComplexEnergyFrame q (w^2)) (hw : w≠0)
    (Q : ℝ) (hQ : 0≤Q) (hq : ∀ t, |q t|≤Q) (t : ℝ) :
    let M := Real.exp ((2*|w.im|+Q/‖w‖)*|t|)
    ‖w‖^2*‖F.y t‖^2+‖F.p t‖^2≤M*‖w‖^2 ∧
      ‖w‖^2*‖F.z t‖^2+‖F.r t‖^2≤M := by
  have hy := hill_complex_weighted_energy_sharp_bound F.first hw Q hQ hq t
  have hz := hill_complex_weighted_energy_sharp_bound F.second hw Q hQ hq t
  rw [hill_complex_weighted_energy_norm,hill_complex_weighted_energy_norm,F.y0,F.p0] at hy
  rw [hill_complex_weighted_energy_norm,hill_complex_weighted_energy_norm,F.z0,F.r0] at hz
  constructor
  · simpa using hy
  · simpa using hz

theorem hill_complex_moving_dirichlet_sharp_bound {q : ℝ → ℝ} {w : ℂ}
    (F : HillComplexEnergyFrame q (w^2)) (hw : w≠0)
    (Q : ℝ) (hQ : 0≤Q) (hq : ∀ t, |q t|≤Q) (L t : ℝ) :
    ‖w‖^2*‖hillComplexMovingDirichlet F L t‖^2≤
      Real.exp ((2*|w.im|+Q/‖w‖)*|L|) := by
  have h := (hill_complex_frame_sharp_bound (hillComplexRebasedFrame F t) hw Q hQ
    (fun x => hq (x+t)) L).2
  rw [hill_complex_rebased_dirichlet] at h
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) h

/-! Exact variation of constants against the free oscillatory frame. -/

theorem hill_complex_cos_real_derivative (w : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.cos (w*(s:ℂ))) (-w*Complex.sin (w*(t:ℂ))) t := by
  have ha : HasDerivAt (fun s : ℝ => w*(s:ℂ)) w t := by
    simpa using ((Complex.ofRealCLM.hasFDerivAt).hasDerivAt.const_mul w :
      HasDerivAt (fun s : ℝ => w*(s:ℂ)) (w*Complex.ofRealCLM 1) t)
  have hc := ((Complex.hasDerivAt_cos (w*(t:ℂ))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t ha
  apply hc.congr_deriv
  change w * (-Complex.sin (w*(t:ℂ))) = _
  ring

theorem hill_complex_sin_real_derivative (w : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.sin (w*(s:ℂ))) (w*Complex.cos (w*(t:ℂ))) t := by
  have ha : HasDerivAt (fun s : ℝ => w*(s:ℂ)) w t := by
    simpa using ((Complex.ofRealCLM.hasFDerivAt).hasDerivAt.const_mul w :
      HasDerivAt (fun s : ℝ => w*(s:ℂ)) (w*Complex.ofRealCLM 1) t)
  have hc := ((Complex.hasDerivAt_sin (w*(t:ℂ))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t ha
  apply hc.congr_deriv
  change w * Complex.cos (w*(t:ℂ)) = _
  rfl

noncomputable def hillFreeComplexFrame (w : ℂ) (hw : w≠0) : HillComplexEnergyFrame (fun _ => 0) (w^2) where
  y t := Complex.cos (w*(t:ℂ))
  p t := -w*Complex.sin (w*(t:ℂ))
  z t := Complex.sin (w*(t:ℂ))/w
  r t := Complex.cos (w*(t:ℂ))
  first := by
    constructor
    · exact hill_complex_cos_real_derivative w
    · intro t
      apply ((hill_complex_sin_real_derivative w t).const_mul (-w)).congr_deriv
      simp only [Complex.ofReal_zero,add_zero]
      ring
  second := by
    constructor
    · intro t
      apply ((hill_complex_sin_real_derivative w t).div_const w).congr_deriv
      field_simp
    · intro t
      apply (hill_complex_cos_real_derivative w t).congr_deriv
      simp only [Complex.ofReal_zero,add_zero]
      field_simp
  y0 := by simp
  p0 := by simp
  z0 := by simp
  r0 := by simp

/-- Mixed Wronskian between different potentials at the same complex energy. -/
theorem hill_complex_mixed_potential_wronskian {q v : ℝ → ℝ} {E : ℂ}
    {y p z r : ℝ → ℂ} (hy : HillComplexODESolution q E y p)
    (hz : HillComplexODESolution v E z r) (hq : Continuous q) (hv : Continuous v) (a b : ℝ) :
    y b*r b-p b*z b-(y a*r a-p a*z a)=
      ∫ t in a..b, ((q t:ℂ)-(v t:ℂ))*y t*z t := by
  have hd (t : ℝ) : HasDerivAt (fun x => y x*r x-p x*z x)
      (((q t:ℂ)-(v t:ℂ))*y t*z t) t :=
    (((hy.1 t).mul (hz.2 t)).sub ((hy.2 t).mul (hz.1 t))).congr_deriv (by ring)
  have hcq : Continuous (fun t => (q t:ℂ)) := Complex.continuous_ofReal.comp hq
  have hcv : Continuous (fun t => (v t:ℂ)) := Complex.continuous_ofReal.comp hv
  have hcy : Continuous y := continuous_iff_continuousAt.mpr (fun t => (hy.1 t).continuousAt)
  have hcz : Continuous z := continuous_iff_continuousAt.mpr (fun t => (hz.1 t).continuousAt)
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=b)
    (fun t _ => hd t) (((hcq.sub hcv).mul hcy).mul hcz |>.intervalIntegrable a b)).symm

/-- Exact transfer relations to the free frame, before asymptotic estimation. -/
theorem hill_complex_free_transfer {q : ℝ → ℝ} {w : ℂ}
    (F : HillComplexEnergyFrame q (w^2)) (hw : w≠0) (hq : Continuous q) (t : ℝ) :
    let G := hillFreeComplexFrame w hw
    G.r t*F.y t-G.z t*F.p t=1+ (∫ s in 0..t,(q s:ℂ)*G.z s*F.y s) ∧
    G.y t*F.p t-G.p t*F.y t= -(∫ s in 0..t,(q s:ℂ)*G.y s*F.y s) ∧
    G.r t*F.z t-G.z t*F.r t= (∫ s in 0..t,(q s:ℂ)*G.z s*F.z s) ∧
    G.y t*F.r t-G.p t*F.z t=1-(∫ s in 0..t,(q s:ℂ)*G.y s*F.z s) := by
  let G := hillFreeComplexFrame w hw
  have h1 := hill_complex_mixed_potential_wronskian G.second F.first continuous_const hq 0 t
  have h2 := hill_complex_mixed_potential_wronskian G.first F.first continuous_const hq 0 t
  have h3 := hill_complex_mixed_potential_wronskian G.second F.second continuous_const hq 0 t
  have h4 := hill_complex_mixed_potential_wronskian G.first F.second continuous_const hq 0 t
  simp only [Complex.ofReal_zero,zero_sub,neg_mul,intervalIntegral.integral_neg,
    G.y0,G.p0,G.z0,G.r0,F.y0,F.p0,F.z0,F.r0,mul_zero,mul_one] at h1 h2 h3 h4
  exact ⟨by linear_combination -h1,by linear_combination h2,
    by linear_combination -h3,by linear_combination h4⟩

theorem hill_complex_free_frame_difference {q : ℝ → ℝ} {w : ℂ}
    (F : HillComplexEnergyFrame q (w^2)) (hw : w≠0) (hq : Continuous q) (t : ℝ) :
    let G := hillFreeComplexFrame w hw
    F.y t-G.y t=G.y t*(∫ s in 0..t,(q s:ℂ)*G.z s*F.y s)-G.z t*(∫ s in 0..t,(q s:ℂ)*G.y s*F.y s) ∧
    F.p t-G.p t=G.p t*(∫ s in 0..t,(q s:ℂ)*G.z s*F.y s)-G.r t*(∫ s in 0..t,(q s:ℂ)*G.y s*F.y s) ∧
    F.z t-G.z t=G.y t*(∫ s in 0..t,(q s:ℂ)*G.z s*F.z s)-G.z t*(∫ s in 0..t,(q s:ℂ)*G.y s*F.z s) ∧
    F.r t-G.r t=G.p t*(∫ s in 0..t,(q s:ℂ)*G.z s*F.z s)-G.r t*(∫ s in 0..t,(q s:ℂ)*G.y s*F.z s) := by
  let G := hillFreeComplexFrame w hw
  obtain ⟨h1,h2,h3,h4⟩ := hill_complex_free_transfer F hw hq t
  have hd := hill_complex_ode_frame_det G t
  exact ⟨by linear_combination G.y t*h1+G.z t*h2-F.y t*hd,
    by linear_combination G.p t*h1+G.r t*h2-F.p t*hd,
    by linear_combination G.y t*h3+G.z t*h4-F.z t*hd,
    by linear_combination G.p t*h3+G.r t*h4-F.r t*hd⟩

end SAP

#print axioms SAP.hill_complex_real_energy_of_im_zero
#print axioms SAP.hill_complex_discriminant_real_restriction
#print axioms SAP.hill_complex_discriminant_zero_iff
#print axioms SAP.hill_complex_closed_resonance_dirichlet_zero
#print axioms SAP.hill_complex_closed_resonance_discriminant_zero
#print axioms SAP.hill_complex_simple_edge_entire_factor
#print axioms SAP.hill_complex_discriminant_zero_classification
#print axioms SAP.hill_entire_factor_isolated
#print axioms SAP.hill_complex_discriminant_isolated
#print axioms SAP.hill_complex_endpoint_product_entire
#print axioms SAP.hill_complex_endpoint_product_zero_iff
#print axioms SAP.hill_complex_endpoint_product_real
#print axioms SAP.hill_complex_endpoint_product_simple_factor
#print axioms SAP.hill_simple_edge_quotient_local
#print axioms SAP.hill_glue_analytic_quotient
#print axioms SAP.hill_analytic_quotient_unique
#print axioms SAP.hill_analytic_quotient_identity
#print axioms SAP.hill_complex_reduced_square_entire
#print axioms SAP.hill_gapless_global_reduced_square
#print axioms SAP.hill_complex_square_energy_defect
#print axioms SAP.hill_complex_perturbed_energy_defect
#print axioms SAP.hill_complex_weighted_cross_norm
#print axioms SAP.hill_complex_weighted_energy_norm
#print axioms SAP.hill_complex_weighted_energy_derivative_product
#print axioms SAP.hill_complex_weighted_energy_sharp_derivative
#print axioms SAP.hill_complex_weighted_energy_sharp_bound
#print axioms SAP.hill_complex_frame_sharp_bound
#print axioms SAP.hill_complex_moving_dirichlet_sharp_bound
#print axioms SAP.hill_complex_cos_real_derivative
#print axioms SAP.hill_complex_sin_real_derivative
#print axioms SAP.hill_complex_mixed_potential_wronskian
#print axioms SAP.hill_complex_free_transfer
#print axioms SAP.hill_complex_free_frame_difference

namespace SAP

/-! S076–S085: Volterra identities with the elapsed-time kernel, quantitative
high-energy comparison, and the zero divisor of the global reduced square.
All estimates concern the actual normalized Hill solutions. -/

noncomputable def hillHighEnvelope (w : ℂ) (Q t : ℝ) : ℝ :=
  Real.exp ((|w.im|+Q/(2*‖w‖))*t)

theorem hill_high_envelope_square (w : ℂ) (Q t : ℝ) (hw : w ≠ 0) :
    (hillHighEnvelope w Q t)^2 = Real.exp ((2*|w.im|+Q/‖w‖)*t) := by
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  unfold hillHighEnvelope
  rw [pow_two, ← Real.exp_add]
  congr 1
  field_simp; ring

theorem hill_high_envelope_pos (w : ℂ) (Q t : ℝ) : 0 < hillHighEnvelope w Q t :=
  Real.exp_pos _

theorem hill_high_frame_norms {q : ℝ → ℝ} {w : ℂ}
    (F : HillComplexEnergyFrame q (w^2)) (hw : w ≠ 0)
    (Q : ℝ) (hQ : 0 ≤ Q) (hq : ∀ s, |q s| ≤ Q) (t : ℝ) :
    ‖F.y t‖ ≤ hillHighEnvelope w Q |t| ∧
    ‖F.p t‖ ≤ ‖w‖*hillHighEnvelope w Q |t| ∧
    ‖w‖*‖F.z t‖ ≤ hillHighEnvelope w Q |t| ∧
    ‖F.r t‖ ≤ hillHighEnvelope w Q |t| := by
  obtain ⟨hy,hz⟩ := hill_complex_frame_sharp_bound F hw Q hQ hq t
  rw [← hill_high_envelope_square w Q |t| hw] at hy hz
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hm := hill_high_envelope_pos w Q |t|
  have hy' : ‖w‖^2*‖F.y t‖^2 ≤ (hillHighEnvelope w Q |t|)^2*‖w‖^2 :=
    le_trans (le_add_of_nonneg_right (sq_nonneg _)) hy
  have hy'' : ‖F.y t‖^2 ≤ (hillHighEnvelope w Q |t|)^2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < ‖w‖^2)
    calc
      ‖w‖^2*‖F.y t‖^2 ≤ (hillHighEnvelope w Q |t|)^2*‖w‖^2 := hy'
      _ = _ := mul_comm _ _
  have hp' : ‖F.p t‖^2 ≤ (‖w‖*hillHighEnvelope w Q |t|)^2 := by
    calc
      _ ≤ ‖w‖^2*‖F.y t‖^2+‖F.p t‖^2 := le_add_of_nonneg_left (by positivity)
      _ ≤ _ := hy.trans_eq (by ring)
  have hz' : (‖w‖*‖F.z t‖)^2 ≤ (hillHighEnvelope w Q |t|)^2 := by
    rw [mul_pow]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans hz
  have hr' : ‖F.r t‖^2 ≤ (hillHighEnvelope w Q |t|)^2 :=
    (le_add_of_nonneg_left (by positivity)).trans hz
  exact ⟨by nlinarith [norm_nonneg (F.y t)],by nlinarith [norm_nonneg (F.p t),mul_nonneg hn.le hm.le],
    by nlinarith [mul_nonneg hn.le (norm_nonneg (F.z t))],by nlinarith [norm_nonneg (F.r t)]⟩

theorem hill_high_free_trig (w : ℂ) (hw : w ≠ 0) (t : ℝ) :
    ‖Complex.sin (w*(t:ℂ))‖ ≤ Real.exp (|w.im| * |t|) ∧
    ‖Complex.cos (w*(t:ℂ))‖ ≤ Real.exp (|w.im| * |t|) := by
  have h := hill_high_frame_norms (hillFreeComplexFrame w hw) hw 0 (le_refl 0)
    (fun _ => by simp) t
  have hz := h.2.2.1
  have hy := h.1
  change ‖w‖*‖Complex.sin (w*(t:ℂ))/w‖ ≤ _ at hz
  rw [norm_div, mul_comm ‖w‖,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw)] at hz
  exact ⟨by simpa [hillHighEnvelope] using hz,by simpa [hillFreeComplexFrame,hillHighEnvelope] using hy⟩

/-- Free backward sine solution at a fixed terminal time. -/
theorem hill_high_backward_sine (w : ℂ) (hw : w ≠ 0) (T : ℝ) :
    HillComplexODESolution (fun _ => 0) (w^2)
      (fun s : ℝ => Complex.sin (w*((s-T:ℝ):ℂ))/w)
      (fun s : ℝ => Complex.cos (w*((s-T:ℝ):ℂ))) := by
  constructor
  · intro s
    have hs := (hasDerivAt_id s).sub_const T
    have hd := ((hill_complex_sin_real_derivative w (s-T)).div_const w).scomp s hs
    have he : w * Complex.cos (w*((s-T:ℝ):ℂ)) / w = Complex.cos (w*((s-T:ℝ):ℂ)) :=
      (div_eq_iff hw).2 (mul_comm _ _)
    simpa only [Function.comp_def,id_eq,one_smul,he] using hd
  · intro s
    have hs := (hasDerivAt_id s).sub_const T
    have hd := (hill_complex_cos_real_derivative w (s-T)).scomp s hs
    have he : -(w^2 + ((0:ℝ):ℂ)) * (Complex.sin (w*((s-T:ℝ):ℂ))/w) =
        -w * Complex.sin (w*((s-T:ℝ):ℂ)) := by
      rw [← mul_div_assoc]
      apply (div_eq_iff hw).2
      simp only [Complex.ofReal_zero,add_zero]
      ring
    simpa only [Function.comp_def,id_eq,one_smul,he] using hd

/-- Free backward cosine solution at a fixed terminal time. -/
theorem hill_high_backward_cosine (w : ℂ) (T : ℝ) :
    HillComplexODESolution (fun _ => 0) (w^2)
      (fun s : ℝ => Complex.cos (w*((s-T:ℝ):ℂ)))
      (fun s : ℝ => -w*Complex.sin (w*((s-T:ℝ):ℂ))) := by
  constructor
  · intro s
    simpa [Function.comp_def] using (hill_complex_cos_real_derivative w (s-T)).scomp s ((hasDerivAt_id s).sub_const T)
  · intro s
    have hd := ((hill_complex_sin_real_derivative w (s-T)).const_mul (-w)).scomp s ((hasDerivAt_id s).sub_const T)
    have he : -(w^2 + ((0:ℝ):ℂ)) * Complex.cos (w*((s-T:ℝ):ℂ)) =
        -w * (w * Complex.cos (w*((s-T:ℝ):ℂ))) := by
      simp only [Complex.ofReal_zero,add_zero]
      ring
    simpa only [Function.comp_def,id_eq,one_smul,he] using hd

/-- Duhamel formula for the actual solution, with a kernel depending on T-s,
not on the two times separately. -/
theorem hill_high_volterra_position {q : ℝ → ℝ} {w : ℂ} {y p : ℝ → ℂ}
    (h : HillComplexODESolution q (w^2) y p) (hw : w ≠ 0) (hq : Continuous q) (T : ℝ) :
    y T = y 0*Complex.cos (w*(T:ℂ)) + p 0*(Complex.sin (w*(T:ℂ))/w) -
      ∫ s in 0..T, (q s:ℂ)*(Complex.sin (w*((T-s:ℝ):ℂ))/w)*y s := by
  -- Normalize the integral pointwise before using the endpoint equality.
  have hi : (∫ s in 0..T, (-(q s:ℂ))*(Complex.sin (w*((s-T:ℝ):ℂ))/w)*y s) =
      ∫ s in 0..T, (q s:ℂ)*(Complex.sin (w*((T-s:ℝ):ℂ))/w)*y s := by
    congr 1
    funext s
    rw [show s-T=-(T-s) by ring,Complex.ofReal_neg,mul_neg,Complex.sin_neg,neg_div]
    ring
  -- The simplifier may normalize the negative signs on either side of the integral.
  have hm' : -(y T) - (-(Complex.sin (w*(T:ℂ))/w)*p 0-Complex.cos (w*(T:ℂ))*y 0) =
      ∫ s in 0..T, (q s:ℂ)*(Complex.sin (w*((T-s:ℝ):ℂ))/w)*y s := by
    have hh := hill_complex_mixed_potential_wronskian (hill_high_backward_sine w hw T) h continuous_const hq 0 T
    change (Complex.sin (w*((T-T:ℝ):ℂ))/w)*p T-Complex.cos (w*((T-T:ℝ):ℂ))*y T-
      ((Complex.sin (w*((0-T:ℝ):ℂ))/w)*p 0-Complex.cos (w*((0-T:ℝ):ℂ))*y 0) =
      (∫ s in 0..T, (((0:ℝ):ℂ)-(q s:ℂ))*(Complex.sin (w*((s-T:ℝ):ℂ))/w)*y s) at hh
    simp only [Complex.ofReal_zero,zero_sub] at hh
    rw [hi] at hh
    simpa only [sub_self,Complex.ofReal_zero,mul_zero,Complex.sin_zero,Complex.cos_zero,
      zero_div,zero_mul,one_mul,zero_sub,Complex.ofReal_neg,mul_neg,Complex.sin_neg,Complex.cos_neg,neg_div] using hh
  linear_combination -hm'

/-- Duhamel formula for the derivative. -/
theorem hill_high_volterra_velocity {q : ℝ → ℝ} {w : ℂ} {y p : ℝ → ℂ}
    (h : HillComplexODESolution q (w^2) y p) (hq : Continuous q) (T : ℝ) :
    p T = -w*Complex.sin (w*(T:ℂ))*y 0 + Complex.cos (w*(T:ℂ))*p 0 -
      ∫ s in 0..T, (q s:ℂ)*Complex.cos (w*((T-s:ℝ):ℂ))*y s := by
  have hh := hill_complex_mixed_potential_wronskian (hill_high_backward_cosine w T) h continuous_const hq 0 T
  change Complex.cos (w*((T-T:ℝ):ℂ))*p T-(-w*Complex.sin (w*((T-T:ℝ):ℂ)))*y T-
    (Complex.cos (w*((0-T:ℝ):ℂ))*p 0-(-w*Complex.sin (w*((0-T:ℝ):ℂ)))*y 0) =
    (∫ s in 0..T, (((0:ℝ):ℂ)-(q s:ℂ))*Complex.cos (w*((s-T:ℝ):ℂ))*y s) at hh
  have hi : (∫ s in 0..T, (((0:ℝ):ℂ)-(q s:ℂ))*Complex.cos (w*((s-T:ℝ):ℂ))*y s) =
      -(∫ s in 0..T, (q s:ℂ)*Complex.cos (w*((T-s:ℝ):ℂ))*y s) := by
    rw [← intervalIntegral.integral_neg]
    congr 1
    funext s
    rw [show s-T=-(T-s) by ring,Complex.ofReal_neg,mul_neg,Complex.cos_neg,Complex.ofReal_zero,zero_sub]
    ring
  rw [hi] at hh
  simp only [sub_self,Complex.ofReal_zero,mul_zero,Complex.sin_zero,Complex.cos_zero,
    mul_zero,zero_mul,one_mul,sub_zero,zero_sub,Complex.ofReal_neg,mul_neg,Complex.sin_neg,Complex.cos_neg] at hh
  linear_combination hh

/-- The exponential factors of the Volterra integrand combine to one
period-length envelope, uniformly over all intermediate times. -/
theorem hill_high_envelope_split (w : ℂ) (Q T s : ℝ) (hQ : 0 ≤ Q) (hs : 0 ≤ s) (hst : s ≤ T) :
    Real.exp (|w.im| * |T-s|)*hillHighEnvelope w Q |s| ≤ hillHighEnvelope w Q T := by
  unfold hillHighEnvelope
  rw [← Real.exp_add,abs_of_nonneg (sub_nonneg.mpr hst),abs_of_nonneg hs]
  apply Real.exp_le_exp.mpr
  have h : 0 ≤ Q/(2*‖w‖) := by positivity
  nlinarith [mul_nonneg h (sub_nonneg.mpr hst)]

/-- Quantitative integral comparison, also applicable to rebased frames. -/
theorem hill_high_volterra_integral {q : ℝ → ℝ} {w : ℂ} {y : ℝ → ℂ}
    (hw : w ≠ 0) (Q B T : ℝ) (hQ : 0 ≤ Q) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hq : ∀ s, |q s| ≤ Q) (hy : ∀ s, 0 ≤ s → s ≤ T → ‖y s‖ ≤ B*hillHighEnvelope w Q s) :
    ‖∫ s in 0..T, (q s:ℂ)*(Complex.sin (w*((T-s:ℝ):ℂ))/w)*y s‖ ≤
      Q*B*T*hillHighEnvelope w Q T/‖w‖ ∧
    ‖∫ s in 0..T, (q s:ℂ)*Complex.cos (w*((T-s:ℝ):ℂ))*y s‖ ≤
      Q*B*T*hillHighEnvelope w Q T := by
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hb (s : ℝ) (hs : s ∈ Set.uIoc 0 T) :
      ‖(q s:ℂ)‖*‖Complex.sin (w*((T-s:ℝ):ℂ))‖*‖y s‖ ≤ Q*B*hillHighEnvelope w Q T ∧
      ‖(q s:ℂ)‖*‖Complex.cos (w*((T-s:ℝ):ℂ))‖*‖y s‖ ≤ Q*B*hillHighEnvelope w Q T := by
    rw [Set.uIoc_of_le hT] at hs
    obtain ⟨hsi,hco⟩ := hill_high_free_trig w hw (T-s)
    have hys := hy s hs.1.le hs.2
    have hqs : ‖(q s:ℂ)‖ ≤ Q := by simpa [Complex.norm_real,Real.norm_eq_abs] using hq s
    have hsplit := hill_high_envelope_split w Q T s hQ hs.1.le hs.2
    rw [abs_of_nonneg hs.1.le] at hsplit
    have haux (a : ℝ) (ha : 0 ≤ a) (hb' : a ≤ Real.exp (|w.im| * |T-s|)) :
        ‖(q s:ℂ)‖*a*‖y s‖ ≤ Q*B*hillHighEnvelope w Q T := by
      calc
        _ ≤ (Q*Real.exp (|w.im| * |T-s|))*(B*hillHighEnvelope w Q s) :=
          mul_le_mul (mul_le_mul hqs hb' ha hQ) hys (norm_nonneg _) (by positivity)
        _ = (Q*B)*(Real.exp (|w.im| * |T-s|)*hillHighEnvelope w Q s) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsplit (mul_nonneg hQ hB)
    exact ⟨haux _ (norm_nonneg _) hsi,haux _ (norm_nonneg _) hco⟩
  have hs (s : ℝ) (hs : s ∈ Set.uIoc 0 T) :
      ‖(q s:ℂ)*(Complex.sin (w*((T-s:ℝ):ℂ))/w)*y s‖ ≤ Q*B*hillHighEnvelope w Q T/‖w‖ := by
    rw [norm_mul,norm_mul,norm_div]
    calc
      _ = (‖(q s:ℂ)‖*‖Complex.sin (w*((T-s:ℝ):ℂ))‖*‖y s‖)/‖w‖ := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (hb s hs).1 hn.le
  have hc (s : ℝ) (hs : s ∈ Set.uIoc 0 T) :
      ‖(q s:ℂ)*Complex.cos (w*((T-s:ℝ):ℂ))*y s‖ ≤ Q*B*hillHighEnvelope w Q T := by
    simpa only [norm_mul] using (hb s hs).2
  constructor
  · calc
      _ ≤ (Q*B*hillHighEnvelope w Q T/‖w‖) * |T-0| := intervalIntegral.norm_integral_le_of_norm_le_const hs
      _ = _ := by rw [sub_zero,abs_of_nonneg hT]; ring
  · calc
      _ ≤ Q*B*hillHighEnvelope w Q T * |T-0| := intervalIntegral.norm_integral_le_of_norm_le_const hc
      _ = _ := by rw [sub_zero,abs_of_nonneg hT]; ring

/-- Quantitative free comparison of all four entries of the actual frame. -/
theorem hill_high_frame_comparison {q : ℝ → ℝ} {w : ℂ}
    (F : HillComplexEnergyFrame q (w^2)) (hw : w ≠ 0) (hq : Continuous q)
    (Q T : ℝ) (hQ : 0 ≤ Q) (hT : 0 ≤ T) (hb : ∀ s, |q s| ≤ Q) :
    let M := hillHighEnvelope w Q T
    ‖F.y T-Complex.cos (w*(T:ℂ))‖ ≤ Q*T*M/‖w‖ ∧
    ‖F.p T+w*Complex.sin (w*(T:ℂ))‖ ≤ Q*T*M ∧
    ‖F.z T-Complex.sin (w*(T:ℂ))/w‖ ≤ Q*T*M/‖w‖^2 ∧
    ‖F.r T-Complex.cos (w*(T:ℂ))‖ ≤ Q*T*M/‖w‖ := by
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hy (s : ℝ) (hs : 0 ≤ s) (_ : s ≤ T) : ‖F.y s‖ ≤ 1*hillHighEnvelope w Q s := by
    simpa [abs_of_nonneg hs] using (hill_high_frame_norms F hw Q hQ hb s).1
  have hz (s : ℝ) (hs : 0 ≤ s) (_ : s ≤ T) : ‖F.z s‖ ≤ (1/‖w‖)*hillHighEnvelope w Q s := by
    have hh := (hill_high_frame_norms F hw Q hQ hb s).2.2.1
    rw [abs_of_nonneg hs] at hh
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hn]
    simpa only [mul_comm ‖w‖] using hh
  obtain ⟨h1,h2⟩ := hill_high_volterra_integral hw Q 1 T hQ (by norm_num) hT hb hy
  obtain ⟨h3,h4⟩ := hill_high_volterra_integral hw Q (1/‖w‖) T hQ (by positivity) hT hb hz
  have e1 := hill_high_volterra_position F.first hw hq T
  have e2 := hill_high_volterra_velocity F.first hq T
  have e3 := hill_high_volterra_position F.second hw hq T
  have e4 := hill_high_volterra_velocity F.second hq T
  simp only [F.y0,F.p0,F.z0,F.r0,one_mul,mul_one,zero_mul,mul_zero,add_zero,zero_add] at e1 e2 e3 e4
  dsimp
  constructor
  · rw [e1,sub_sub_cancel_left,norm_neg]
    simpa only [mul_one] using h1
  constructor
  · rw [e2]
    rw [show -w*Complex.sin (w*(T:ℂ))-(∫ s in 0..T,(q s:ℂ)*Complex.cos (w*((T-s:ℝ):ℂ))*F.y s)+w*Complex.sin (w*(T:ℂ)) = -(∫ s in 0..T,(q s:ℂ)*Complex.cos (w*((T-s:ℝ):ℂ))*F.y s) by ring,norm_neg]
    simpa only [mul_one] using h2
  constructor
  · rw [e3,sub_sub_cancel_left,norm_neg]
    convert h3 using 1; field_simp
  · rw [e4,sub_sub_cancel_left,norm_neg]
    convert h4 using 1; field_simp

/-- Trace asymptotics with an explicit error, not an asymptotic hypothesis. -/
theorem hill_high_trace_comparison {q : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hq : Continuous q) (hp : Function.Periodic q L)
    (w : ℂ) (hw : w ≠ 0) (Q : ℝ) (hQ : 0 ≤ Q) (hb : ∀ s, |q s| ≤ Q) :
    ‖hillComplexEnergyTrace hL hq hp (w^2)-2*Complex.cos (w*(L:ℂ))‖ ≤
      2*Q*L*hillHighEnvelope w Q L/‖w‖ := by
  let F := hillComplexEnergyFrame q L hL hq hp (w^2)
  have h := hill_high_frame_comparison F hw hq Q L hQ hL.le hb
  change ‖F.y L+F.r L-2*Complex.cos (w*(L:ℂ))‖ ≤ _
  rw [show F.y L+F.r L-2*Complex.cos (w*(L:ℂ)) =
    (F.y L-Complex.cos (w*(L:ℂ)))+(F.r L-Complex.cos (w*(L:ℂ))) by ring]
  have hsum := add_le_add h.1 h.2.2.2
  exact (norm_add_le _ _).trans (hsum.trans_eq (by ring))

/-- Uniform in the base point, since the shifted potential has the same bound. -/
theorem hill_high_moving_dirichlet_comparison {q : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hq : Continuous q) (hp : Function.Periodic q L)
    (w : ℂ) (hw : w ≠ 0) (Q : ℝ) (hQ : 0 ≤ Q) (hb : ∀ s, |q s| ≤ Q) (t : ℝ) :
    ‖hillComplexMovingDirichlet (hillComplexEnergyFrame q L hL hq hp (w^2)) L t-
      Complex.sin (w*(L:ℂ))/w‖ ≤ Q*L*hillHighEnvelope w Q L/‖w‖^2 := by
  let F := hillComplexEnergyFrame q L hL hq hp (w^2)
  have hc : Continuous (fun s => q (s+t)) := hq.comp (continuous_id.add continuous_const)
  have h := hill_high_frame_comparison (hillComplexRebasedFrame F t) hw hc Q L hQ hL.le (fun s => hb (s+t))
  have hz := h.2.2.1
  rw [hill_complex_rebased_dirichlet] at hz
  exact hz

/-- The exact leading comparison after multiplying by the root energy. -/
theorem hill_high_scaled_dirichlet_comparison {q : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hq : Continuous q) (hp : Function.Periodic q L)
    (w : ℂ) (hw : w ≠ 0) (Q : ℝ) (hQ : 0 ≤ Q) (hb : ∀ s, |q s| ≤ Q) (t : ℝ) :
    ‖w*hillComplexMovingDirichlet (hillComplexEnergyFrame q L hL hq hp (w^2)) L t-
      Complex.sin (w*(L:ℂ))‖ ≤ Q*L*hillHighEnvelope w Q L/‖w‖ := by
  let D := hillComplexMovingDirichlet (hillComplexEnergyFrame q L hL hq hp (w^2)) L t
  have h := hill_high_moving_dirichlet_comparison hL hq hp w hw Q hQ hb t
  change ‖w*D-Complex.sin (w*(L:ℂ))‖ ≤ _
  rw [show w*D-Complex.sin (w*(L:ℂ)) = w*(D-Complex.sin (w*(L:ℂ))/w) by field_simp]
  rw [norm_mul]
  calc
    _ ≤ ‖w‖*(Q*L*hillHighEnvelope w Q L/‖w‖^2) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = _ := by field_simp

/-- Comparison of the discriminant with the free sine square. -/
theorem hill_high_discriminant_comparison {q : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hq : Continuous q) (hp : Function.Periodic q L)
    (w : ℂ) (hw : w ≠ 0) (Q : ℝ) (hQ : 0 ≤ Q) (hb : ∀ s, |q s| ≤ Q) :
    let M := hillHighEnvelope w Q L
    let B := Q*L*M/‖w‖
    ‖hillComplexDiscriminant hL hq hp (w^2)-(Complex.sin (w*(L:ℂ)))^2‖ ≤
      B*(2*Real.exp (|w.im| * L)+B) := by
  let c := Complex.cos (w*(L:ℂ))
  let s := Complex.sin (w*(L:ℂ))
  let d := hillComplexEnergyTrace hL hq hp (w^2)/2
  let B := Q*L*hillHighEnvelope w Q L/‖w‖
  have hd := hill_high_trace_comparison hL hq hp w hw Q hQ hb
  have he : ‖d-c‖ ≤ B := by
    have hh : ‖2*(d-c)‖ ≤ 2*B := by
      change ‖2*(hillComplexEnergyTrace hL hq hp (w^2)/2-c)‖ ≤ _
      rw [show 2*(hillComplexEnergyTrace hL hq hp (w^2)/2-c) = hillComplexEnergyTrace hL hq hp (w^2)-2*c by ring]
      convert hd using 1; ring
    rw [norm_mul,show ‖(2:ℂ)‖=2 by norm_num] at hh
    linarith
  have hc : ‖c‖ ≤ Real.exp (|w.im| * L) := by
    simpa [c,abs_of_nonneg hL.le] using (hill_high_free_trig w hw L).2
  have hsum : ‖d+c‖ ≤ 2*Real.exp (|w.im| * L)+B := by
    rw [show d+c=(d-c)+2*c by ring]
    have hh := norm_add_le (d-c) (2*c)
    rw [norm_mul,show ‖(2:ℂ)‖=2 by norm_num] at hh
    linarith
  have hid : hillComplexDiscriminant hL hq hp (w^2)-s^2 = -(d-c)*(d+c) := by
    have h := Complex.sin_sq_add_cos_sq (w*(L:ℂ))
    change s^2+c^2=1 at h
    change 1-d^2-s^2 = _
    linear_combination -h
  change ‖hillComplexDiscriminant hL hq hp (w^2)-s^2‖ ≤ _
  rw [hid,norm_mul,norm_neg]
  have hB : 0 ≤ B := div_nonneg (mul_nonneg (mul_nonneg hQ hL.le)
    (hill_high_envelope_pos w Q L).le) (norm_nonneg _)
  exact mul_le_mul he hsum (norm_nonneg _) hB

/-- A quantitative nonvanishing criterion on any complex high-energy contour.
No contour or spectral assumption is built into the discriminant estimate. -/
theorem hill_high_discriminant_lower {q : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hq : Continuous q) (hp : Function.Periodic q L)
    (w : ℂ) (hw : w ≠ 0) (Q : ℝ) (hQ : 0 ≤ Q) (hb : ∀ s, |q s| ≤ Q) :
    let B := Q*L*hillHighEnvelope w Q L/‖w‖
    ‖Complex.sin (w*(L:ℂ))‖^2-B*(2*Real.exp (|w.im| * L)+B) ≤
      ‖hillComplexDiscriminant hL hq hp (w^2)‖ := by
  have h := hill_high_discriminant_comparison hL hq hp w hw Q hQ hb
  let D := hillComplexDiscriminant hL hq hp (w^2)
  let s := Complex.sin (w*(L:ℂ))
  have ht := norm_add_le (s^2-D) D
  rw [sub_add_cancel,norm_pow, norm_sub_rev] at ht
  change ‖D-s^2‖ ≤ Q*L*hillHighEnvelope w Q L/‖w‖*(2*Real.exp (|w.im| * L)+Q*L*hillHighEnvelope w Q L/‖w‖) at h
  change ‖s‖^2-Q*L*hillHighEnvelope w Q L/‖w‖*(2*Real.exp (|w.im| * L)+Q*L*hillHighEnvelope w Q L/‖w‖) ≤ ‖D‖
  linarith

/-! The global reduced square has precisely the moving divisor, including
at a genuine edge where the naive quotient is undefined. -/

theorem hill_entire_simple_zero_factor (f : ℂ → ℂ) (hf : ∀ z, AnalyticAt ℂ f z)
    (a : ℂ) (ha : f a=0) (v : ℂ) (hv : v≠0) (hd : HasDerivAt f v a) :
    ∃ g : ℂ → ℂ, (∀ z, AnalyticAt ℂ g z) ∧ g a≠0 ∧ ∀ z, f z=(z-a)*g z := by
  obtain ⟨g,hg,he,hf'⟩ := hill_entire_linear_factor f hf a ha
  exact ⟨g,hg,by rwa [he,hd.deriv],hf'⟩

/-- Cancelling a common factor at its centre gives the actual value, not
Lean's totalized division value. -/
theorem hill_reduced_square_cancel_centre (D R Q U K V : ℂ → ℂ) (a : ℂ)
    (hK : ContinuousAt K a) (hV : ContinuousAt V a) (hR : ContinuousAt R a)
    (hU : ContinuousAt U a) (hD : ∀ z, D z=(z-a)^2*K z)
    (hQ : ∀ z, Q z=(z-a)*V z) (he : ∀ z, D z*U z=R z*(Q z)^2) :
    K a*U a=R a*(V a)^2 := by
  apply hill_cancel_power_centre (fun z => K z*U z) (fun z => R z*(V z)^2) a 2
    (hK.mul hU) (hR.mul (hV.pow 2))
  intro z
  have hh := he z
  rw [hD,hQ] at hh
  linear_combination hh

theorem hill_reduced_square_simple_edge_centre (D R Q U K V : ℂ → ℂ) (a : ℂ)
    (hK : ContinuousAt K a) (hV : ContinuousAt V a) (hQ : ContinuousAt Q a)
    (hU : ContinuousAt U a) (hD : ∀ z, D z=(z-a)*K z)
    (hR : ∀ z, R z=(z-a)*V z) (he : ∀ z, D z*U z=R z*(Q z)^2) :
    K a*U a=V a*(Q a)^2 := by
  apply hill_cancel_power_centre (fun z => K z*U z) (fun z => V z*(Q z)^2) a 1
    (hK.mul hU) (hV.mul (hQ.pow 2))
  intro z
  have hh := he z
  rw [hD,hR] at hh
  simpa only [pow_one,mul_assoc] using hh

/-- At a closed resonance the entire reduced square is nonzero. -/
theorem hill_reduced_square_closed_resonance_nonzero {q : ℝ → ℝ} {L E : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (A : Finset ℝ) (hA : ∀ e, e∈A ↔ HillSimpleEdge hL hq hp e)
    (hr : HillClosedResonance hL hq hp E) (t : ℝ) (U : ℂ → ℂ)
    (hU : ∀ z, AnalyticAt ℂ U z)
    (he : ∀ z, hillComplexDiscriminant hL hq hp z*U z=hillComplexEndpointProduct A z*
      (hillComplexMovingDirichlet (hillComplexEnergyFrame q L hL hq hp z) L t)^2) : U (E:ℂ)≠0 := by
  let D := hillComplexDiscriminant hL hq hp
  let R := hillComplexEndpointProduct A
  let Q := fun z => hillComplexMovingDirichlet (hillComplexEnergyFrame q L hL hq hp z) L t
  obtain ⟨K,hK,hkn,hD⟩ := hill_complex_closed_resonance_entire_factor hL hq hp hr
  have hz : Q (E:ℂ)=0 := hill_complex_closed_resonance_dirichlet_zero hL hq hp hr t
  obtain ⟨v,hv,hd⟩ := hill_complex_moving_dirichlet_simple_zero hL hq hp (E:ℂ) t hz
  obtain ⟨V,hV,hvn,hQ⟩ := hill_entire_simple_zero_factor Q
    (fun z => hill_complex_moving_dirichlet_entire hL hq hp z t) (E:ℂ) hz v hv hd
  have hRn : R (E:ℂ)≠0 := by
    intro hzero
    obtain ⟨e,hm,heq⟩ := (hill_complex_endpoint_product_zero_iff A (E:ℂ)).1 hzero
    have hreal : E=e := by exact_mod_cast heq
    subst e
    exact (hill_closed_resonance_not_simple hL hq hp hr) ((hA E).1 hm)
  have hc := hill_reduced_square_cancel_centre D R Q U K V (E:ℂ)
    ((hK _).continuousAt) ((hV _).continuousAt) ((hill_complex_endpoint_product_entire A _).continuousAt)
    ((hU _).continuousAt) hD hQ he
  intro hu
  rw [hu,mul_zero] at hc
  exact (mul_ne_zero hRn (pow_ne_zero 2 hvn)) hc.symm

/-- At a genuine edge, zeros of the reduced square are exactly the actual
Dirichlet zeros, including the possible common endpoint. -/
theorem hill_reduced_square_simple_edge_zero_iff {q : ℝ → ℝ} {L E : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (A : Finset ℝ) (hA : ∀ e, e∈A ↔ HillSimpleEdge hL hq hp e)
    (hs : HillSimpleEdge hL hq hp E) (t : ℝ) (U : ℂ → ℂ)
    (hU : ∀ z, AnalyticAt ℂ U z)
    (he : ∀ z, hillComplexDiscriminant hL hq hp z*U z=hillComplexEndpointProduct A z*
      (hillComplexMovingDirichlet (hillComplexEnergyFrame q L hL hq hp z) L t)^2) :
    U (E:ℂ)=0 ↔ hillComplexMovingDirichlet (hillComplexEnergyFrame q L hL hq hp (E:ℂ)) L t=0 := by
  let D := hillComplexDiscriminant hL hq hp
  let R := hillComplexEndpointProduct A
  let Q := fun z => hillComplexMovingDirichlet (hillComplexEnergyFrame q L hL hq hp z) L t
  obtain ⟨K,hK,hkn,hD⟩ := hill_complex_simple_edge_entire_factor hL hq hp hs
  obtain ⟨V,hV,hvn,hR⟩ := hill_complex_endpoint_product_simple_factor A E ((hA E).2 hs)
  have hc := hill_reduced_square_simple_edge_centre D R Q U K V (E:ℂ)
    ((hK _).continuousAt) ((hV _).continuousAt) ((hill_complex_moving_dirichlet_entire hL hq hp (E:ℂ) t).continuousAt)
    ((hU _).continuousAt) hD hR he
  change U (E:ℂ)=0 ↔ Q (E:ℂ)=0
  constructor
  · intro hu
    rw [hu,mul_zero] at hc
    rcases mul_eq_zero.mp hc.symm with h|h
    · exact (hvn h).elim
    · exact (mul_eq_zero.mp (by simpa only [pow_two] using h)).elim id id
  · intro hu
    rw [hu,zero_pow (by decide : 2≠0),mul_zero] at hc
    exact (mul_eq_zero.mp hc).resolve_left hkn


/-- Complete global zero classification of the reduced square. No closed
resonance survives, including those lying below the physical half-line. -/
theorem hill_reduced_square_zero_iff {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (A : Finset ℝ) (hA : ∀ e, e∈A ↔ HillSimpleEdge hL hq hp e)
    (t : ℝ) (U : ℂ → ℂ) (hU : ∀ z, AnalyticAt ℂ U z)
    (he : ∀ z, hillComplexDiscriminant hL hq hp z*U z=hillComplexEndpointProduct A z*
      (hillComplexMovingDirichlet (hillComplexEnergyFrame q L hL hq hp z) L t)^2) (z : ℂ) :
    U z=0 ↔ ∃ E : ℝ, (E:ℂ)=z ∧
      hillMovingDirichlet (hillEnergyFrame q L hL hq hp E) L t=0 ∧
      ¬ HillClosedResonance hL hq hp E := by
  let D := hillComplexDiscriminant hL hq hp
  let R := hillComplexEndpointProduct A
  let Q := fun a => hillComplexMovingDirichlet (hillComplexEnergyFrame q L hL hq hp a) L t
  have hreal (E : ℝ) : Q (E:ℂ)=0 ↔ hillMovingDirichlet (hillEnergyFrame q L hL hq hp E) L t=0 := by
    change hillComplexMovingDirichlet (hillComplexEnergyFrame q L hL hq hp (E:ℂ)) L t=0 ↔ _
    rw [hill_complex_moving_dirichlet_real_restriction hL hq hp E t]
    exact_mod_cast (Iff.rfl : hillMovingDirichlet (hillEnergyFrame q L hL hq hp E) L t=0 ↔ _)
  by_cases hz : D z=0
  · obtain ⟨E,hE,hs|hr⟩ := hill_complex_discriminant_zero_classification hL hq hp z hz
    · have hn : ¬ HillClosedResonance hL hq hp E := fun hr => hill_closed_resonance_not_simple hL hq hp hr hs
      rw [← hE,hill_reduced_square_simple_edge_zero_iff hL hq hp A hA hs t U hU he]
      change Q (E:ℂ)=0 ↔ _
      constructor
      · intro h; exact ⟨E,rfl,(hreal E).1 h,hn⟩
      · rintro ⟨B,hB,hb,_⟩
        have hBE : B=E := by exact_mod_cast hB
        subst B
        exact (hreal E).2 hb
    · rw [← hE]
      constructor
      · intro h; exact (hill_reduced_square_closed_resonance_nonzero hL hq hp A hA hr t U hU he h).elim
      · rintro ⟨B,hB,_,hn⟩
        have hBE : B=E := by exact_mod_cast hB
        subst B
        exact (hn hr).elim
  · have hRn : R z≠0 := by
      intro hr
      obtain ⟨E,hm,hE⟩ := (hill_complex_endpoint_product_zero_iff A z).1 hr
      apply hz
      rw [hE]
      exact (hill_complex_discriminant_zero_iff hL hq hp).2 ((hA E).1 hm).1
    constructor
    · intro hu
      have hh := he z
      change D z*U z=R z*(Q z)^2 at hh
      rw [hu,mul_zero] at hh
      have hs : (Q z)^2=0 := (mul_eq_zero.mp hh.symm).resolve_left hRn
      have hqz : Q z=0 := (mul_eq_zero.mp (by simpa only [pow_two] using hs)).elim id id
      have hE := hill_complex_real_energy_of_im_zero z
        (hill_complex_moving_dirichlet_zero_real (hillComplexEnergyFrame q L hL hq hp z) hL t hqz)
      refine ⟨z.re,hE,(hreal z.re).1 (by rwa [hE]),?_⟩
      intro hr
      apply hz
      rw [← hE]
      exact hill_complex_closed_resonance_discriminant_zero hL hq hp hr
    · rintro ⟨E,hE,hQ,_⟩
      have hqz : Q z=0 := by rw [← hE]; exact (hreal E).2 hQ
      have hh := he z
      change D z*U z=R z*(Q z)^2 at hh
      rw [hqz,zero_pow (by decide : 2≠0),mul_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_left hz

/-- Exact identification of the entire reduced square's finite zero set
with the roots of the actual monic moving divisor polynomial. -/
theorem hill_reduced_square_finite_divisor {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hb : Ici (0:ℝ) ⊆ hillRealSpectrum hq) (t : ℝ) :
    ∃ A B : Finset ℝ, ∃ U : ℂ → ℂ,
      (∀ E, E∈A ↔ HillSimpleEdge hL hq hp E) ∧
      (∀ z, AnalyticAt ℂ U z) ∧
      (∀ z, hillComplexDiscriminant hL hq hp z*U z=hillComplexEndpointProduct A z*
        (hillComplexMovingDirichlet (hillComplexEnergyFrame q L hL hq hp z) L t)^2) ∧
      (∀ z, U z=0 ↔ hillComplexEndpointProduct B z=0) := by
  obtain ⟨A,hA,_,_,_⟩ := hill_simple_edge_polynomial_exists hL hq hp hb
  obtain ⟨B,hB,_,_⟩ := hill_movable_dirichlet_polynomial_exists hL hq hp hb t
  obtain ⟨U,hU,_,he⟩ := hill_complex_reduced_square_entire hL hq hp A hA t
  refine ⟨A,B,U,hA,hU,he,?_⟩
  intro z
  rw [hill_reduced_square_zero_iff hL hq hp A hA t U hU he,
    hill_complex_endpoint_product_zero_iff]
  constructor
  · rintro ⟨E,hE,hD,hn⟩
    exact ⟨E,(hB E).2 ⟨hD,hn⟩,hE.symm⟩
  · rintro ⟨E,hm,hE⟩
    exact ⟨E,hE.symm,((hB E).1 hm).1,((hB E).1 hm).2⟩

end SAP

#print axioms SAP.hill_high_envelope_square
#print axioms SAP.hill_high_envelope_pos
#print axioms SAP.hill_high_frame_norms
#print axioms SAP.hill_high_free_trig
#print axioms SAP.hill_high_backward_sine
#print axioms SAP.hill_high_backward_cosine
#print axioms SAP.hill_high_volterra_position
#print axioms SAP.hill_high_volterra_velocity
#print axioms SAP.hill_high_envelope_split
#print axioms SAP.hill_high_volterra_integral
#print axioms SAP.hill_high_frame_comparison
#print axioms SAP.hill_high_trace_comparison
#print axioms SAP.hill_high_moving_dirichlet_comparison
#print axioms SAP.hill_high_scaled_dirichlet_comparison
#print axioms SAP.hill_high_discriminant_comparison
#print axioms SAP.hill_high_discriminant_lower
#print axioms SAP.hill_entire_simple_zero_factor
#print axioms SAP.hill_reduced_square_cancel_centre
#print axioms SAP.hill_reduced_square_simple_edge_centre
#print axioms SAP.hill_reduced_square_closed_resonance_nonzero
#print axioms SAP.hill_reduced_square_simple_edge_zero_iff
#print axioms SAP.hill_reduced_square_zero_iff
#print axioms SAP.hill_reduced_square_finite_divisor

namespace SAP

/-! S086–S095: contour separation and polynomial reconstruction.
The contour estimates use actual Hill discriminants, not assumed spectral polynomials. -/

theorem hill_contour_sine_square (z : ℂ) :
    ‖Complex.sin z‖^2 = Real.sin z.re^2 + Real.sinh z.im^2 := by
  have hr : (Complex.sin z).re = Real.sin z.re * Real.cosh z.im := by
    rw [Complex.sin_eq]
    simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh, Complex.mul_re, Complex.add_re]
  have hi : (Complex.sin z).im = Real.cos z.re * Real.sinh z.im := by
    rw [Complex.sin_eq]
    simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh, Complex.mul_re, Complex.mul_im, Complex.add_im]
  rw [hill_complex_norm_square,hr,hi]
  simp only [mul_pow, Real.cosh_sq]
  have h := Real.sin_sq_add_cos_sq z.re
  linear_combination (Real.sinh z.im)^2*h

theorem hill_contour_sinh_abs_square (y : ℝ) :
    Real.sinh y^2 = Real.sinh |y|^2 := by
  rcases le_total 0 y with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, Real.sinh_neg]; ring

theorem hill_contour_large_imag (z : ℂ) (h : 1 ≤ |z.im|) :
    Real.exp |z.im| / 4 ≤ ‖Complex.sin z‖ := by
  have he : 2 ≤ Real.exp |z.im| := by
    have hh := Real.add_one_le_exp |z.im|
    linarith
  have hn : Real.exp (-|z.im|) ≤ 1 := by
    calc
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  have hs : Real.exp |z.im| / 4 ≤ Real.sinh |z.im| := by
    rw [Real.sinh_eq]
    linarith
  have hsq := hill_contour_sine_square z
  rw [hill_contour_sinh_abs_square] at hsq
  have hh : Real.sinh |z.im| ≤ ‖Complex.sin z‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    nlinarith [sq_nonneg (Real.sin z.re)]
  exact hs.trans hh

noncomputable def hillContourRadius (n : ℕ) : ℝ :=
  Real.pi/2+(n:ℝ)*(2*Real.pi)

theorem hill_contour_radius_cofinal (M : ℝ) : ∃ n : ℕ, M ≤ hillContourRadius n := by
  obtain ⟨n,hn⟩ := exists_nat_gt (M/(2*Real.pi))
  refine ⟨n,?_⟩
  have h := (div_lt_iff₀ (show 0 < 2*Real.pi by positivity)).mp hn
  unfold hillContourRadius
  linarith [Real.pi_pos]

theorem hill_contour_radius_sine (n : ℕ) (d : ℝ) :
    Real.sin (hillContourRadius n-d) = Real.cos d := by
  unfold hillContourRadius
  rw [show Real.pi/2+(n:ℝ)*(2*Real.pi)-d = (Real.pi/2-d)+(n:ℝ)*(2*Real.pi) by ring,
    Real.sin_add_nat_mul_two_pi, Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]
  ring

theorem hill_contour_real_deficit (z : ℂ) (r : ℝ) (hr : ‖z‖=r)
    (hr1 : 1≤r) (hi : |z.im|≤1) :
    0 ≤ r-|z.re| ∧ r-|z.re| ≤ 1/r := by
  have hx := Complex.abs_re_le_norm z
  rw [hr] at hx
  have hs := hill_complex_norm_square z
  rw [hr,← sq_abs z.re,← sq_abs z.im] at hs
  have h1 : |z.im|^2≤1 := by nlinarith [abs_nonneg z.im]
  have h2 : (r-|z.re|)*r ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (abs_nonneg z.re)]
  exact ⟨sub_nonneg.mpr hx,(le_div_iff₀ (by linarith : 0<r)).2 h2⟩

theorem hill_contour_uniform_sine : ∃ c : ℝ, 0<c ∧ ∃ R : ℝ, 1≤R ∧
    ∀ n : ℕ, R≤hillContourRadius n → ∀ z : ℂ, ‖z‖=hillContourRadius n →
      c*Real.exp |z.im| ≤ ‖Complex.sin z‖ := by
  have hc : ContinuousAt Real.cos 0 := Real.continuous_cos.continuousAt
  have he : ∀ᶠ d : ℝ in 𝓝 0, (1/2:ℝ)<Real.cos d :=
    hc ((isOpen_lt continuous_const continuous_id).mem_nhds (by norm_num : (1/2:ℝ)<Real.cos 0))
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp he
  let c := min (1/4:ℝ) (1/(2*Real.exp 1))
  let R := max 1 (2/ε)
  refine ⟨c,lt_min (by norm_num) (by positivity),R,le_max_left _ _,?_⟩
  intro n hn z hz
  by_cases hi : 1≤|z.im|
  · calc
      _ ≤ (1/4:ℝ)*Real.exp |z.im| := mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le
      _ = Real.exp |z.im|/4 := by ring
      _ ≤ _ := hill_contour_large_imag z hi
  · let r := hillContourRadius n
    have hr1 : 1≤r := (le_max_left _ _).trans hn
    have hd := hill_contour_real_deficit z r hz hr1 (le_of_lt (lt_of_not_ge hi))
    have hr2 : 2/ε≤r := (le_max_right _ _).trans hn
    have hprod := (div_le_iff₀ hε).1 hr2
    have hsmall : r-|z.re|<ε := by
      have hh : 1/r<ε := (div_lt_iff₀ (by linarith : 0<r)).2 (by nlinarith)
      exact lt_of_le_of_lt hd.2 hh
    have hmem : r-|z.re| ∈ Metric.ball (0:ℝ) ε := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hd.1]
      exact hsmall
    have hcos : (1/2:ℝ)<Real.cos (r-|z.re|) := hball hmem
    have hsin : Real.sin |z.re| = Real.cos (r-|z.re|) := by
      have h := hill_contour_radius_sine n (r-|z.re|)
      change Real.sin (r-(r-|z.re|)) = _ at h
      simpa only [sub_sub_cancel] using h
    have habs : |Real.sin z.re| = Real.sin |z.re| := by
      rcases le_total 0 z.re with h|h
      · rw [abs_of_nonneg h] at hsin hcos
        have hpos : 0 < Real.sin z.re := by linarith only [hsin,hcos]
        rw [abs_of_nonneg h,abs_of_pos hpos]
      · rw [abs_of_nonpos h,Real.sin_neg] at hsin
        rw [abs_of_nonpos h] at hcos
        have hneg : Real.sin z.re < 0 := by linarith only [hsin,hcos]
        rw [abs_of_neg hneg,abs_of_nonpos h,Real.sin_neg]
    have hnorm : |Real.sin z.re|≤‖Complex.sin z‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [sq_abs,hill_contour_sine_square]
      nlinarith [sq_nonneg (Real.sinh z.im)]
    have hexp : Real.exp |z.im|≤Real.exp 1 := Real.exp_le_exp.mpr (le_of_lt (lt_of_not_ge hi))
    calc
      _ ≤ (1/(2*Real.exp 1))*Real.exp |z.im| := mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le
      _ ≤ (1/(2*Real.exp 1))*Real.exp 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 1/2 := by field_simp
      _ ≤ _ := by rw [habs,hsin] at hnorm; linarith

/-- A general entire-function polynomiality criterion on cofinal circles.
The proof recursively divides by the energy coordinate, with Liouville at degree zero. -/
theorem hill_entire_polynomial_of_circle_growth (n : ℕ) (f : ℂ → ℂ)
    (hf : ∀ z, AnalyticAt ℂ f z) (C : ℝ) (hC : 0≤C)
    (hg : ∀ M : ℝ, ∃ r : ℝ, max 1 M≤r ∧ ∀ z : ℂ, ‖z‖=r → ‖f z‖≤C*r^n) :
    ∃ P : Polynomial ℂ, ∀ z, f z=P.eval z := by
  induction n generalizing f C with
  | zero =>
    have hb (z : ℂ) : ‖f z‖≤C := by
      obtain ⟨r,hr,hs⟩ := hg (‖z‖+1)
      have hr0 : 0<r := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hr)
      have hd : DiffContOnCl ℂ f (Metric.ball (0:ℂ) r) :=
        (show DifferentiableOn ℂ f (closure (Metric.ball (0:ℂ) r)) from
          fun a _ => (hf a).differentiableAt.differentiableWithinAt).diffContOnCl
      apply Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hd
      · intro a ha
        change a ∈ closure (Metric.ball (0:ℂ) r) \ interior (Metric.ball (0:ℂ) r) at ha
        have hsub : closure (Metric.ball (0:ℂ) r) ⊆ Metric.closedBall (0:ℂ) r :=
          closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
        have hle : ‖a‖ ≤ r := by
          have h := hsub ha.1
          simpa only [Metric.mem_closedBall,dist_zero_right] using h
        have hge : r ≤ ‖a‖ := by
          apply le_of_not_gt
          intro h
          apply ha.2
          rw [Metric.isOpen_ball.interior_eq]
          simpa only [Metric.mem_ball,dist_zero_right] using h
        simpa using hs a (le_antisymm hle hge)
      · apply subset_closure
        rw [Metric.mem_ball,dist_zero_right]
        have h := (le_max_right 1 (‖z‖+1)).trans hr
        linarith
    have hbd : Bornology.IsBounded (Set.range f) := by
      have hball : Bornology.IsBounded (Metric.closedBall (0:ℂ) C) := Metric.isBounded_closedBall
      apply hball.subset
      rintro _ ⟨z,rfl⟩
      simpa only [Metric.mem_closedBall,dist_zero_right] using hb z
    have hd : Differentiable ℂ f := fun z => (hf z).differentiableAt
    exact ⟨Polynomial.C (f 0),fun z => by simpa using hd.apply_eq_apply_of_bounded hbd z 0⟩
  | succ n ih =>
    let g := dslope f 0
    have ha := hill_entire_dslope f hf 0
    have he (z : ℂ) : f z-f 0=z*g z := by
      simpa [g,smul_eq_mul] using (sub_smul_dslope f 0 z).symm
    have hg' : ∀ M : ℝ, ∃ r : ℝ, max 1 M≤r ∧ ∀ z : ℂ, ‖z‖=r →
        ‖g z‖≤(C+‖f 0‖)*r^n := by
      intro M
      obtain ⟨r,hr,hs⟩ := hg M
      refine ⟨r,hr,?_⟩
      intro z hz
      have hr1 : 1≤r := (le_max_left _ _).trans hr
      have hr0 : 0<r := by linarith
      have hh := norm_sub_le (f z) (f 0)
      rw [he,norm_mul,hz] at hh
      have hp : 1≤r^(n+1) := one_le_pow₀ hr1
      have hc := mul_le_mul_of_nonneg_left hp (norm_nonneg (f 0))
      apply (le_of_mul_le_mul_left _ hr0)
      calc
        r*‖g z‖ ≤ ‖f z‖+‖f 0‖ := hh
        _ ≤ C*r^(n+1)+‖f 0‖ := add_le_add_left (hs z hz) _
        _ ≤ C*r^(n+1)+‖f 0‖*r^(n+1) := by linarith only [hc]
        _ = r*((C+‖f 0‖)*r^n) := by rw [pow_succ]; ring
    obtain ⟨P,hP⟩ := ih g ha (C+‖f 0‖) (add_nonneg hC (norm_nonneg _)) hg'
    refine ⟨Polynomial.C (f 0)+Polynomial.X*P,?_⟩
    intro z
    simp only [Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X,← hP]
    linear_combination he z

end SAP

#print axioms SAP.hill_contour_sine_square
#print axioms SAP.hill_contour_sinh_abs_square
#print axioms SAP.hill_contour_large_imag
#print axioms SAP.hill_contour_radius_cofinal
#print axioms SAP.hill_contour_radius_sine
#print axioms SAP.hill_contour_real_deficit
#print axioms SAP.hill_contour_uniform_sine
#print axioms SAP.hill_entire_polynomial_of_circle_growth

namespace SAP

theorem hill_contour_error_envelope (w : ℂ) (Q L : ℝ) (hQ : 0≤Q) (hL : 0≤L)
    (hw : 1≤‖w‖) :
    Q*L*hillHighEnvelope w Q L/‖w‖ ≤
      (Q*L*Real.exp (Q*L/2)/‖w‖)*Real.exp (|w.im| * L) := by
  have hr : 0<‖w‖ := by linarith
  have hq : Q*L/(2*‖w‖)≤Q*L/2 := by
    apply (div_le_iff₀ (by positivity : 0<2*‖w‖)).2
    nlinarith [mul_nonneg (mul_nonneg hQ hL) (sub_nonneg.mpr hw)]
  have he : hillHighEnvelope w Q L ≤ Real.exp (|w.im| * L)*Real.exp (Q*L/2) := by
    unfold hillHighEnvelope
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hh : (|w.im| + Q/(2*‖w‖))*L=|w.im| * L+Q*L/(2*‖w‖) := by ring
    rw [hh]
    linarith
  calc
    _ ≤ Q*L*(Real.exp (|w.im| * L)*Real.exp (Q*L/2))/‖w‖ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (mul_nonneg hQ hL)) hr.le
    _ = _ := by ring

/-- Separation of the actual discriminant, with the scaled moving Dirichlet
numerator controlled by the same exponential. -/
theorem hill_contour_actual_separation {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (Q : ℝ) (hQ : 0≤Q) (hb : ∀ s, |q s|≤Q)
    (c : ℝ) (hc : 0<c) (a : ℝ) (ha : 0≤a) (ha1 : a≤1) (ha2 : 6*a≤c^2)
    (w : ℂ) (hw : 1≤‖w‖)
    (hsmall : Q*L*Real.exp (Q*L/2)/‖w‖≤a)
    (hs : c*Real.exp (|w.im| * L)≤‖Complex.sin (w*(L:ℂ))‖) (t : ℝ) :
    c^2/2*(Real.exp (|w.im| * L))^2 ≤ ‖hillComplexDiscriminant hL hq hp (w^2)‖ ∧
    ‖w*hillComplexMovingDirichlet (hillComplexEnergyFrame q L hL hq hp (w^2)) L t‖≤
      2*Real.exp (|w.im| * L) := by
  let e := Real.exp (|w.im| * L)
  let B := Q*L*hillHighEnvelope w Q L/‖w‖
  have he : 0<e := Real.exp_pos _
  have hw0 : w≠0 := by intro h; rw [h,norm_zero] at hw; norm_num at hw
  have hB : 0≤B := div_nonneg (mul_nonneg (mul_nonneg hQ hL.le)
    (hill_high_envelope_pos w Q L).le) (norm_nonneg _)
  have hBe : B≤a*e := (hill_contour_error_envelope w Q L hQ hL.le hw).trans
    (mul_le_mul_of_nonneg_right hsmall he.le)
  have hsin : c^2*e^2≤‖Complex.sin (w*(L:ℂ))‖^2 := by
    have h := mul_le_mul hs hs (mul_nonneg hc.le he.le) (norm_nonneg _)
    nlinarith
  have herr : B*(2*e+B)≤c^2/2*e^2 := by
    have h1 : 2*e+B≤3*e := by
      have hh := mul_le_mul_of_nonneg_right ha1 he.le
      linarith
    calc
      _ ≤ (a*e)*(3*e) := mul_le_mul hBe h1 (add_nonneg (by positivity) hB) (mul_nonneg ha he.le)
      _ = (3*a)*e^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg e)
  constructor
  · have hh := hill_high_discriminant_lower hL hq hp w hw0 Q hQ hb
    change ‖Complex.sin (w*(L:ℂ))‖^2-B*(2*e+B)≤_ at hh
    change c^2/2*e^2≤_
    nlinarith only [hh,hsin,herr]
  · let D := hillComplexMovingDirichlet (hillComplexEnergyFrame q L hL hq hp (w^2)) L t
    let s := Complex.sin (w*(L:ℂ))
    have hh := hill_high_scaled_dirichlet_comparison hL hq hp w hw0 Q hQ hb t
    change ‖w*D-s‖≤B at hh
    have ht : ‖s‖≤e := by
      simpa [s,e,abs_of_nonneg hL.le] using (hill_high_free_trig w hw0 L).1
    have h := norm_add_le (w*D-s) s
    rw [sub_add_cancel] at h
    have h1 := mul_le_mul_of_nonneg_right ha1 he.le
    change ‖w*D‖≤2*e
    nlinarith only [h,hh,ht,hBe,h1]

/-- A finite endpoint product admits a polynomial majorant on large circles. -/
theorem hill_contour_endpoint_growth (A : Finset ℝ) : ∃ C : ℝ, 0<C ∧
    ∀ z : ℂ, 1≤‖z‖ → ‖hillComplexEndpointProduct A z‖≤C*‖z‖^A.card := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    exact ⟨1,by norm_num,by intro z _; simp [hillComplexEndpointProduct]⟩
  | @insert a A ha ih =>
    obtain ⟨C,hC,hb⟩ := ih
    refine ⟨(1+|a|)*C,by positivity,?_⟩
    intro z hz
    have h1 : ‖z-(a:ℂ)‖≤(1+|a|)*‖z‖ := by
      have h := norm_sub_le z (a:ℂ)
      rw [Complex.norm_real,Real.norm_eq_abs] at h
      nlinarith [mul_nonneg (abs_nonneg a) (sub_nonneg.mpr hz)]
    rw [hillComplexEndpointProduct,Finset.prod_insert ha,norm_mul,Finset.card_insert_of_notMem ha]
    change ‖z-(a:ℂ)‖*‖hillComplexEndpointProduct A z‖≤_
    calc
      _ ≤ ((1+|a|)*‖z‖)*(C*‖z‖^A.card) :=
        mul_le_mul h1 (hb z hz) (norm_nonneg _) (by positivity)
      _ = _ := by rw [pow_succ]; ring

/-- The reduced quotient has no remaining exponential growth on the selected
contours. This is the bridge from actual Hill solutions to polynomiality. -/
theorem hill_contour_reduced_bound {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (A : Finset ℝ) (U : ℂ → ℂ) (t : ℝ)
    (hU : ∀ z, hillComplexDiscriminant hL hq hp z*U z=hillComplexEndpointProduct A z*
      (hillComplexMovingDirichlet (hillComplexEnergyFrame q L hL hq hp z) L t)^2)
    (w : ℂ) (hw : 1≤‖w‖) (c e : ℝ) (hc : 0<c) (he : 0<e)
    (hd : c^2/2*e^2≤‖hillComplexDiscriminant hL hq hp (w^2)‖)
    (hm : ‖w*hillComplexMovingDirichlet (hillComplexEnergyFrame q L hL hq hp (w^2)) L t‖≤2*e) :
    ‖U (w^2)‖≤(8/c^2)*‖hillComplexEndpointProduct A (w^2)‖/‖w‖^2 := by
  let D := hillComplexMovingDirichlet (hillComplexEnergyFrame q L hL hq hp (w^2)) L t
  let R := hillComplexEndpointProduct A (w^2)
  have hr : 0<‖w‖ := by linarith
  have hh := congrArg norm (hU (w^2))
  simp only [norm_mul,norm_pow] at hh
  change ‖hillComplexDiscriminant hL hq hp (w^2)‖*‖U (w^2)‖=‖R‖*‖D‖^2 at hh
  change ‖w*D‖≤2*e at hm
  rw [norm_mul] at hm
  have hs : ‖w‖^2*‖D‖^2≤4*e^2 := by
    have h := mul_le_mul hm hm (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
    nlinarith
  have h1 := mul_le_mul_of_nonneg_right hd (norm_nonneg (U (w^2)))
  rw [hh] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖w‖)
  have h3 := mul_le_mul_of_nonneg_left hs (norm_nonneg R)
  have h4 : (c^2/2*e^2*‖w‖^2)*‖U (w^2)‖≤‖R‖*(4*e^2) := by
    calc
      _ = ‖w‖^2*(c^2/2*e^2*‖U (w^2)‖) := by ring
      _ ≤ ‖w‖^2*(‖R‖*‖D‖^2) := h2
      _ = ‖R‖*(‖w‖^2*‖D‖^2) := by ring
      _ ≤ _ := h3
  apply (le_div_iff₀ (sq_pos_of_pos hr)).2
  apply (le_of_mul_le_mul_left _ (show 0<c^2/2*e^2 by positivity))
  calc
    _ = (c^2/2*e^2*‖w‖^2)*‖U (w^2)‖ := by ring
    _ ≤ ‖R‖*(4*e^2) := h4
    _ = _ := by field_simp; ring

/-- Polynomiality of the actual globally reconstructed entire function.
No polynomial growth or contour separation is assumed in this theorem. -/
theorem hill_reduced_square_polynomial {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (A : Finset ℝ) (U : ℂ → ℂ) (t : ℝ)
    (haU : ∀ z, AnalyticAt ℂ U z)
    (hU : ∀ z, hillComplexDiscriminant hL hq hp z*U z=hillComplexEndpointProduct A z*
      (hillComplexMovingDirichlet (hillComplexEnergyFrame q L hL hq hp z) L t)^2) :
    ∃ P : Polynomial ℂ, ∀ z, U z=P.eval z := by
  obtain ⟨Q,hQ,hb⟩ := hill_periodic_potential_bound q L hL.ne' hq hp
  obtain ⟨c,hc,R,_,hsep⟩ := hill_contour_uniform_sine
  obtain ⟨C,hC,hprod⟩ := hill_contour_endpoint_growth A
  let a := min 1 (c^2/6)
  have ha : 0<a := lt_min zero_lt_one (by positivity)
  have ha1 : a≤1 := min_le_left _ _
  have ha2 : 6*a≤c^2 := by have h : a≤c^2/6 := min_le_right _ _; linarith
  let K := Q*L*Real.exp (Q*L/2)
  apply hill_entire_polynomial_of_circle_growth A.card U haU (8/c^2*C) (by positivity)
  intro M
  let N := max 1 (max (max 1 M) (K/a))
  obtain ⟨n,hn⟩ := hill_contour_radius_cofinal (max R (L*N))
  let r := hillContourRadius n/L
  have hrN : N≤r := (le_div_iff₀ hL).2 (by
    have h := (le_max_right R (L*N)).trans hn
    simpa [mul_comm] using h)
  have hr1 : 1≤r := (le_max_left _ _).trans hrN
  have hrM : max 1 M≤r := (le_max_left (max 1 M) (K/a)).trans ((le_max_right 1 _).trans hrN)
  have hrK : K/a≤r := (le_max_right (max 1 M) (K/a)).trans ((le_max_right 1 _).trans hrN)
  have hr0 : 0<r := by linarith
  have hsqr : r≤r^2 := by nlinarith
  refine ⟨r^2,hrM.trans hsqr,?_⟩
  intro z hz
  obtain ⟨w,hwz⟩ := Complex.isSquare z
  have hwz' : w^2=z := by simpa [pow_two] using hwz.symm
  have hwn : ‖w‖=r := by
    have h := congrArg norm hwz'
    rw [norm_pow,hz] at h
    exact le_antisymm (le_of_sq_le_sq h.le hr0.le) (le_of_sq_le_sq h.ge (norm_nonneg _))
  have hwr : 1≤‖w‖ := by rwa [hwn]
  have hnorm : ‖w*(L:ℂ)‖=hillContourRadius n := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL,hwn]
    dsimp [r]
    field_simp
  have him : (w*(L:ℂ)).im=w.im*L := by simp [Complex.mul_im]
  have hsin := hsep n ((le_max_left R (L*N)).trans hn) (w*(L:ℂ)) hnorm
  rw [him,abs_mul,abs_of_pos hL] at hsin
  have hsmall : Q*L*Real.exp (Q*L/2)/‖w‖≤a := by
    rw [hwn]
    exact (div_le_iff₀ hr0).2 (by
      have h := (div_le_iff₀ ha).1 hrK
      simpa [K,mul_comm] using h)
  have h := hill_contour_actual_separation hL hq hp Q hQ hb c hc a ha.le ha1 ha2 w hwr hsmall hsin t
  have hu := hill_contour_reduced_bound hL hq hp A U t hU w hwr c _ hc (Real.exp_pos _) h.1 h.2
  rw [hwz',hwn] at hu
  have hR := hprod z (by rw [hz]; nlinarith)
  have hR0 : 0≤8/c^2*‖hillComplexEndpointProduct A z‖ := by positivity
  calc
    _ ≤ (8/c^2)*‖hillComplexEndpointProduct A z‖/r^2 := hu
    _ ≤ (8/c^2)*‖hillComplexEndpointProduct A z‖ := (div_le_iff₀ (by positivity : 0<r^2)).2 (by
      nlinarith [mul_nonneg hR0 (show 0≤r^2-1 by nlinarith)])
    _ ≤ (8/c^2)*(C*‖z‖^A.card) := mul_le_mul_of_nonneg_left hR (by positivity)
    _ = _ := by rw [hz]; ring

/-- Global polynomial reconstruction from the original real spectral half-line. -/
theorem hill_gapless_global_polynomial_reconstruction {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hb : Ici (0:ℝ) ⊆ hillRealSpectrum hq) :
    ∃ A : Finset ℝ, (∀ E, E∈A ↔ HillSimpleEdge hL hq hp E) ∧
      ∃ P : ℝ → Polynomial ℂ, ∀ t z,
        hillComplexDiscriminant hL hq hp z*(P t).eval z=hillComplexEndpointProduct A z*
          (hillComplexMovingDirichlet (hillComplexEnergyFrame q L hL hq hp z) L t)^2 := by
  classical
  obtain ⟨A,hA,U,hU,he⟩ := hill_gapless_global_reduced_square hL hq hp hb
  have h (t : ℝ) := hill_reduced_square_polynomial hL hq hp A (U t) t (hU t) (he t)
  choose P hP using h
  refine ⟨A,hA,P,?_⟩
  intro t z
  rw [← hP t z]
  exact he t z

end SAP

#print axioms SAP.hill_contour_error_envelope
#print axioms SAP.hill_contour_actual_separation
#print axioms SAP.hill_contour_endpoint_growth
#print axioms SAP.hill_contour_reduced_bound
#print axioms SAP.hill_reduced_square_polynomial
#print axioms SAP.hill_gapless_global_polynomial_reconstruction


namespace SAP

open Polynomial

/-! S096–S100. Local multiplicity of the actual reduced square.
All factors are continuous at the cancelled centre; no totalized division
at a branch point is used. -/

def HillExactDoubleZero (f : ℂ → ℂ) (a : ℂ) : Prop :=
  ∃ K : ℂ → ℂ, ContinuousAt K a ∧ K a ≠ 0 ∧
    ∀ᶠ z in 𝓝 a, f z = (z-a)^2*K z

theorem hill_punctured_continuous_eq (f g : ℂ → ℂ) (a : ℂ)
    (hf : ContinuousAt f a) (hg : ContinuousAt g a)
    (he : f =ᶠ[𝓝[≠] a] g) : f a=g a := by
  exact tendsto_nhds_unique (hf.mono_left nhdsWithin_le_nhds)
    ((hg.mono_left nhdsWithin_le_nhds).congr' he.symm)

theorem hill_exact_double_zero_value {f : ℂ → ℂ} {a : ℂ}
    (h : HillExactDoubleZero f a) : f a=0 := by
  obtain ⟨K,_,_,he⟩ := h
  have ha := mem_of_mem_nhds he
  simpa using ha

theorem hill_exact_double_zero_isolated {f : ℂ → ℂ} {a : ℂ}
    (h : HillExactDoubleZero f a) : ∀ᶠ z in 𝓝 a, z=a ∨ f z≠0 := by
  obtain ⟨K,hK,hn,he⟩ := h
  filter_upwards [he,hK (isOpen_ne.mem_nhds hn)] with z hz hk
  by_cases hza : z=a
  · exact Or.inl hza
  · exact Or.inr (by rw [hz]; exact mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hza)) hk)

theorem hill_exact_double_zero_factor_unique {f K V : ℂ → ℂ} {a : ℂ}
    (hK : ContinuousAt K a) (hV : ContinuousAt V a)
    (he : ∀ᶠ z in 𝓝 a, f z=(z-a)^2*K z)
    (hv : ∀ᶠ z in 𝓝 a, f z=(z-a)^2*V z) : K a=V a := by
  apply hill_punctured_continuous_eq K V a hK hV
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,hv.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z hz hw hza
  exact mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr (show z≠a from hza))) (hz.symm.trans hw)

theorem hill_cancel_linear_everywhere (f g : ℂ → ℂ) (a : ℂ)
    (hf : ContinuousAt f a) (hg : ContinuousAt g a)
    (h : ∀ z, (z-a)*f z=(z-a)*g z) : ∀ z, f z=g z := by
  intro z
  by_cases hz : z=a
  · subst z
    exact hill_cancel_power_centre f g a 1 hf hg (by simpa only [pow_one] using h)
  · exact mul_left_cancel₀ (sub_ne_zero.mpr hz) (h z)

theorem hill_exact_double_zero_of_quotient (D R Q U : ℂ → ℂ) (a : ℂ)
    (hD : ContinuousAt D a) (hR : ContinuousAt R a)
    (hnD : D a≠0) (hnR : R a≠0)
    (V : ℂ → ℂ) (hV : ContinuousAt V a) (hnV : V a≠0)
    (hQ : ∀ z, Q z=(z-a)*V z)
    (he : ∀ z, D z*U z=R z*(Q z)^2) : HillExactDoubleZero U a := by
  refine ⟨fun z => R z*(V z)^2/D z,(hR.mul (hV.pow 2)).div hD hnD,
    div_ne_zero (mul_ne_zero hnR (pow_ne_zero 2 hnV)) hnD,?_⟩
  filter_upwards [hD (isOpen_ne.mem_nhds hnD)] with z hz
  have h := he z
  rw [hQ] at h
  calc
    U z = (R z*((z-a)*V z)^2)/D z := (eq_div_iff hz).2 (by linear_combination h)
    _ = (z-a)^2*(R z*(V z)^2/D z) := by ring

theorem hill_exact_double_zero_at_simple_edge (D R Q U K V W : ℂ → ℂ) (a : ℂ)
    (hK : ContinuousAt K a) (hV : ContinuousAt V a) (hQ : ContinuousAt Q a)
    (hU : ContinuousAt U a) (hW : ContinuousAt W a)
    (hnK : K a≠0) (hnV : V a≠0) (hnW : W a≠0)
    (hd : ∀ z, D z=(z-a)*K z) (hr : ∀ z, R z=(z-a)*V z)
    (hq : ∀ z, Q z=(z-a)*W z) (he : ∀ z, D z*U z=R z*(Q z)^2) :
    HillExactDoubleZero U a := by
  have hh : ∀ z, K z*U z=V z*(Q z)^2 := by
    apply hill_cancel_linear_everywhere (fun z => K z*U z) (fun z => V z*(Q z)^2) a
      (hK.mul hU) (hV.mul (hQ.pow 2))
    intro z
    have h := he z
    rw [hd,hr] at h
    simpa only [mul_assoc] using h
  exact hill_exact_double_zero_of_quotient K V Q U a hK hV hnK hnV W hW hnW hq hh

/-- Every zero of the actual globally reduced square has exact order two. -/
theorem hill_reduced_square_exact_double_zero {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (A : Finset ℝ) (hA : ∀ e, e∈A ↔ HillSimpleEdge hL hq hp e)
    (t : ℝ) (U : ℂ → ℂ) (hU : ∀ z, AnalyticAt ℂ U z)
    (he : ∀ z, hillComplexDiscriminant hL hq hp z*U z=hillComplexEndpointProduct A z*
      (hillComplexMovingDirichlet (hillComplexEnergyFrame q L hL hq hp z) L t)^2)
    (a : ℂ) (ha : U a=0) : HillExactDoubleZero U a := by
  let D := hillComplexDiscriminant hL hq hp
  let R := hillComplexEndpointProduct A
  let Q := fun z => hillComplexMovingDirichlet (hillComplexEnergyFrame q L hL hq hp z) L t
  obtain ⟨E,hE,hzero,hn⟩ := (hill_reduced_square_zero_iff hL hq hp A hA t U hU he a).1 ha
  have hQa : Q a=0 := by
    rw [← hE]
    change hillComplexMovingDirichlet (hillComplexEnergyFrame q L hL hq hp (E:ℂ)) L t=0
    rw [hill_complex_moving_dirichlet_real_restriction hL hq hp E t,hzero,Complex.ofReal_zero]
  obtain ⟨v,hv,hder⟩ := hill_complex_moving_dirichlet_simple_zero hL hq hp a t hQa
  obtain ⟨W,hW,hnW,hQ⟩ := hill_entire_simple_zero_factor Q
    (fun z => hill_complex_moving_dirichlet_entire hL hq hp z t) a hQa v hv hder
  by_cases hd : D a=0
  · have hs : HillSimpleEdge hL hq hp E := by
      apply Or.resolve_right _ hn
      apply hill_real_edge_dichotomy hL hq hp
      apply (hill_complex_discriminant_zero_iff hL hq hp).1
      rwa [hE]
    obtain ⟨K,hK,hnK,hDK⟩ := hill_complex_simple_edge_entire_factor hL hq hp hs
    obtain ⟨V,hV,hnV,hRV⟩ := hill_complex_endpoint_product_simple_factor A E ((hA E).2 hs)
    rw [← hE] at hnW hQ ⊢
    exact hill_exact_double_zero_at_simple_edge D R Q U K V W (E:ℂ)
      (hK _).continuousAt (hV _).continuousAt
      (hill_complex_moving_dirichlet_entire hL hq hp (E:ℂ) t).continuousAt
      (hU _).continuousAt (hW _).continuousAt hnK hnV hnW hDK hRV hQ he
  · have hr : R a≠0 := by
      intro hz
      obtain ⟨e,hm,hz'⟩ := (hill_complex_endpoint_product_zero_iff A a).1 hz
      apply hd
      rw [hz']
      exact (hill_complex_discriminant_zero_iff hL hq hp).2 ((hA e).1 hm).1
    exact hill_exact_double_zero_of_quotient D R Q U a
      (hill_complex_discriminant_entire hL hq hp a).continuousAt
      (hill_complex_endpoint_product_entire A a).continuousAt hd hr W (hW a).continuousAt hnW hQ he

/-! S101–S110. Polynomial double division and exact divisor extraction. -/

theorem hill_complex_polynomial_eval_ext (P Q : Polynomial ℂ)
    (h : ∀ z : ℂ, P.eval z=Q.eval z) : P=Q := by
  apply sub_eq_zero.mp
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply (Set.infinite_univ : (Set.univ : Set ℂ).Infinite).mono
  intro z _
  change (P-Q).eval z=0
  rw [Polynomial.eval_sub,h z,sub_self]

theorem hill_complex_polynomial_root_division (P : Polynomial ℂ) (a : ℂ)
    (h : P.eval a=0) : ∃ Q : Polynomial ℂ, P=(X-C a)*Q := by
  exact Polynomial.dvd_iff_isRoot.mpr h

theorem hill_complex_polynomial_linear_eval (P Q : Polynomial ℂ) (a : ℂ)
    (h : P=(X-C a)*Q) : ∀ z : ℂ, P.eval z=(z-a)*Q.eval z := by
  intro z
  rw [h]
  simp only [Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]

theorem hill_complex_polynomial_double_division (P : Polynomial ℂ) (a : ℂ)
    (h : HillExactDoubleZero (fun z => P.eval z) a) :
    ∃ Q : Polynomial ℂ, P=(X-C a)^2*Q ∧ Q.eval a≠0 := by
  have ha := hill_exact_double_zero_value h
  obtain ⟨K,hK,hnK,he⟩ := h
  obtain ⟨P1,hP1⟩ := hill_complex_polynomial_root_division P a ha
  have h1 := hill_complex_polynomial_linear_eval P P1 a hP1
  have h1e : (fun z => P1.eval z) =ᶠ[𝓝[≠] a] (fun z => (z-a)*K z) := by
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hza
    apply mul_left_cancel₀ (sub_ne_zero.mpr (show z≠a from hza))
    calc
      (z-a)*P1.eval z=P.eval z := (h1 z).symm
      _=(z-a)^2*K z := hz
      _=(z-a)*((z-a)*K z) := by ring
  have h1a := hill_punctured_continuous_eq (fun z => P1.eval z) (fun z => (z-a)*K z) a
    P1.continuousAt ((continuous_id.sub continuous_const).continuousAt.mul hK) h1e
  have hz1 : P1.eval a=0 := by simpa using h1a
  obtain ⟨P2,hP2⟩ := hill_complex_polynomial_root_division P1 a hz1
  have h2 := hill_complex_polynomial_linear_eval P1 P2 a hP2
  have hprod : P=(X-C a)^2*P2 := by rw [hP1,hP2]; ring
  refine ⟨P2,hprod,?_⟩
  have hnear : (fun z => P2.eval z) =ᶠ[𝓝[≠] a] K := by
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hza
    apply mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr (show z≠a from hza)))
    calc
      (z-a)^2*P2.eval z=P.eval z := by rw [h1 z,h2 z]; ring
      _=(z-a)^2*K z := hz
  have hcentre := hill_punctured_continuous_eq (fun z => P2.eval z) K a P2.continuousAt hK hnear
  rw [hcentre]
  exact hnK

theorem hill_polynomial_double_eval (P Q : Polynomial ℂ) (a : ℂ)
    (h : P=(X-C a)^2*Q) : ∀ z : ℂ, P.eval z=(z-a)^2*Q.eval z := by
  intro z
  rw [h]
  simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]

theorem hill_polynomial_double_remove_root (P Q : Polynomial ℂ) (a b : ℂ)
    (h : P=(X-C a)^2*Q) (hb : b≠a) : Q.eval b=0 ↔ P.eval b=0 := by
  rw [hill_polynomial_double_eval P Q a h b]
  exact ⟨fun hz => by rw [hz,mul_zero],fun hz =>
    (mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr hb))⟩

theorem hill_polynomial_double_remove_local (P Q : Polynomial ℂ) (a b : ℂ)
    (h : P=(X-C a)^2*Q) (hb : b≠a)
    (hd : HillExactDoubleZero (fun z => P.eval z) b) :
    HillExactDoubleZero (fun z => Q.eval z) b := by
  obtain ⟨K,hK,hnK,he⟩ := hd
  have hden : ContinuousAt (fun z : ℂ => (z-a)^2) b := ((continuous_id.sub continuous_const).pow 2).continuousAt
  have hn : (b-a)^2≠0 := pow_ne_zero 2 (sub_ne_zero.mpr hb)
  refine ⟨fun z => K z/(z-a)^2,hK.div hden hn,div_ne_zero hnK hn,?_⟩
  filter_upwards [he,hden (isOpen_ne.mem_nhds hn)] with z hz hza
  have hp := hill_polynomial_double_eval P Q a h z
  calc
    Q.eval z = P.eval z/(z-a)^2 := (eq_div_iff hza).2 (by linear_combination -hp)
    _ = (z-b)^2*(K z/(z-a)^2) := by rw [hz]; ring

/-- Complex polynomial whose coefficients are induced by a finite real divisor. -/
noncomputable def hillComplexDivisorPolynomial (B : Finset ℝ) : Polynomial ℂ :=
  ∏ e ∈ B, (X-C (e:ℂ))

theorem hill_complex_divisor_polynomial_monic (B : Finset ℝ) :
    (hillComplexDivisorPolynomial B).Monic := by
  classical
  unfold hillComplexDivisorPolynomial
  induction B using Finset.induction_on with
  | empty => simp
  | @insert e B he ih =>
    rw [Finset.prod_insert he]
    exact (monic_X_sub_C (e:ℂ)).mul ih

theorem hill_complex_divisor_polynomial_eval (B : Finset ℝ) (z : ℂ) :
    (hillComplexDivisorPolynomial B).eval z=hillComplexEndpointProduct B z := by
  classical
  unfold hillComplexDivisorPolynomial hillComplexEndpointProduct
  induction B using Finset.induction_on with
  | empty => simp
  | @insert e B he ih =>
    rw [Finset.prod_insert he,Finset.prod_insert he,Polynomial.eval_mul,ih]
    simp

theorem hill_complex_divisor_polynomial_natDegree (B : Finset ℝ) :
    (hillComplexDivisorPolynomial B).natDegree=B.card := by
  classical
  induction B using Finset.induction_on with
  | empty => simp [hillComplexDivisorPolynomial]
  | @insert e B he ih =>
    have hB := (hill_complex_divisor_polynomial_monic B).ne_zero
    rw [hillComplexDivisorPolynomial,Finset.prod_insert he,Finset.card_insert_of_notMem he]
    change ((X-C (e:ℂ))*hillComplexDivisorPolynomial B).natDegree=B.card+1
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero (e:ℂ)) hB,
      Polynomial.natDegree_X_sub_C,ih]
    omega

theorem hill_complex_divisor_polynomial_root_iff (B : Finset ℝ) (z : ℂ) :
    (hillComplexDivisorPolynomial B).eval z=0 ↔ ∃ e∈B, z=(e:ℂ) := by
  rw [hill_complex_divisor_polynomial_eval,hill_complex_endpoint_product_zero_iff]

theorem hill_complex_rootfree_polynomial_constant (P : Polynomial ℂ)
    (h : ∀ z : ℂ, P.eval z≠0) : ∃ c : ℂ, c≠0 ∧ P=C c := by
  have hd : P.degree=0 := by
    by_contra hn
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_root P hn
    exact h a ha
  have he := Polynomial.eq_C_of_degree_eq_zero hd
  refine ⟨P.coeff 0,?_,he⟩
  intro hz
  apply h 0
  rw [he,hz]
  simp

/-- Exact finite factorization by induction over the genuine moving divisor. -/
theorem hill_polynomial_double_divisor_factorization (B : Finset ℝ) (P : Polynomial ℂ)
    (hroot : ∀ z : ℂ, P.eval z=0 ↔ ∃ e∈B, z=(e:ℂ))
    (hdouble : ∀ z : ℂ, P.eval z=0 → HillExactDoubleZero (fun w => P.eval w) z) :
    ∃ c : ℂ, c≠0 ∧ P=C c*(hillComplexDivisorPolynomial B)^2 := by
  classical
  induction B using Finset.induction_on generalizing P with
  | empty =>
    obtain ⟨c,hc,he⟩ := hill_complex_rootfree_polynomial_constant P (by
      intro z hz
      obtain ⟨e,hm,_⟩ := (hroot z).1 hz
      simp at hm)
    exact ⟨c,hc,by simpa [hillComplexDivisorPolynomial] using he⟩
  | @insert e B he ih =>
    have hz : P.eval (e:ℂ)=0 := (hroot _).2 ⟨e,Finset.mem_insert_self _ _,rfl⟩
    obtain ⟨Q,hQ,hQe⟩ := hill_complex_polynomial_double_division P (e:ℂ) (hdouble _ hz)
    have hrootQ (z : ℂ) : Q.eval z=0 ↔ ∃ b∈B, z=(b:ℂ) := by
      by_cases hz' : z=(e:ℂ)
      · subst z
        constructor
        · intro h; exact (hQe h).elim
        · rintro ⟨b,hb,hbe⟩
          have h : e=b := by exact_mod_cast hbe
          subst b
          exact (he hb).elim
      · rw [hill_polynomial_double_remove_root P Q (e:ℂ) z hQ hz',hroot]
        constructor
        · rintro ⟨b,hb,hzb⟩
          rcases Finset.mem_insert.mp hb with h|h
          · subst b; exact (hz' hzb).elim
          · exact ⟨b,h,hzb⟩
        · rintro ⟨b,hb,hzb⟩
          exact ⟨b,Finset.mem_insert_of_mem hb,hzb⟩
    have hdQ (z : ℂ) (hzQ : Q.eval z=0) : HillExactDoubleZero (fun w => Q.eval w) z := by
      have hne : z≠(e:ℂ) := by intro hh; rw [hh] at hzQ; exact hQe hzQ
      exact hill_polynomial_double_remove_local P Q (e:ℂ) z hQ hne
        (hdouble z ((hill_polynomial_double_remove_root P Q (e:ℂ) z hQ hne).1 hzQ))
    obtain ⟨c,hc,hcQ⟩ := ih Q hrootQ hdQ
    refine ⟨c,hc,?_⟩
    have hprod : hillComplexDivisorPolynomial (insert e B)=(X-C (e:ℂ))*hillComplexDivisorPolynomial B := by
      simp only [hillComplexDivisorPolynomial,Finset.prod_insert he]
    rw [hQ,hcQ,hprod]
    change (X-C (e:ℂ))^2*(C c*(hillComplexDivisorPolynomial B)^2)=
      C c*((X-C (e:ℂ))*hillComplexDivisorPolynomial B)^2
    ring

/-! S111–S120. The actual Hill polynomial is a scalar times the square
of the monic real moving divisor. The scalar is not postulated. -/

theorem hill_reduced_square_polynomial_factorization {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hb : Ici (0:ℝ) ⊆ hillRealSpectrum hq)
    (A : Finset ℝ) (hA : ∀ e, e∈A ↔ HillSimpleEdge hL hq hp e)
    (t : ℝ) (U : ℂ → ℂ) (hU : ∀ z, AnalyticAt ℂ U z)
    (he : ∀ z, hillComplexDiscriminant hL hq hp z*U z=hillComplexEndpointProduct A z*
      (hillComplexMovingDirichlet (hillComplexEnergyFrame q L hL hq hp z) L t)^2)
    (P : Polynomial ℂ) (hP : ∀ z, U z=P.eval z) :
    ∃ B : Finset ℝ, (∀ E, E∈B ↔
      hillMovingDirichlet (hillEnergyFrame q L hL hq hp E) L t=0 ∧
      ¬ HillClosedResonance hL hq hp E) ∧
      ∃ c : ℂ, c≠0 ∧ P=C c*(hillComplexDivisorPolynomial B)^2 := by
  obtain ⟨B,hB,_,_⟩ := hill_movable_dirichlet_polynomial_exists hL hq hp hb t
  have hroot (z : ℂ) : P.eval z=0 ↔ ∃ E∈B, z=(E:ℂ) := by
    rw [← hP z,hill_reduced_square_zero_iff hL hq hp A hA t U hU he]
    constructor
    · rintro ⟨E,hE,hD,hn⟩
      exact ⟨E,(hB E).2 ⟨hD,hn⟩,hE.symm⟩
    · rintro ⟨E,hm,hE⟩
      exact ⟨E,hE.symm,((hB E).1 hm).1,((hB E).1 hm).2⟩
  have hd (z : ℂ) (hz : P.eval z=0) : HillExactDoubleZero (fun w => P.eval w) z := by
    have hu : U z=0 := by rwa [hP z]
    have h := hill_reduced_square_exact_double_zero hL hq hp A hA t U hU he z hu
    have hf : (fun w => P.eval w)=U := funext (fun w => (hP w).symm)
    rw [hf]
    exact h
  exact ⟨B,hB,hill_polynomial_double_divisor_factorization B P hroot hd⟩

theorem hill_complex_divisor_square_nonzero (B : Finset ℝ) :
    (hillComplexDivisorPolynomial B)^2≠0 :=
  pow_ne_zero 2 (hill_complex_divisor_polynomial_monic B).ne_zero

theorem hill_complex_divisor_square_degree (B : Finset ℝ) (c : ℂ) (hc : c≠0) :
    (C c*(hillComplexDivisorPolynomial B)^2).natDegree=2*B.card := by
  rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hc) (hill_complex_divisor_square_nonzero B),
    Polynomial.natDegree_C,zero_add,Polynomial.natDegree_pow,hill_complex_divisor_polynomial_natDegree]

theorem hill_complex_divisor_square_leadingCoeff (B : Finset ℝ) (c : ℂ) :
    (C c*(hillComplexDivisorPolynomial B)^2).leadingCoeff=c := by
  rw [Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_C,Polynomial.leadingCoeff_pow]
  have h : (hillComplexDivisorPolynomial B).leadingCoeff=1 := hill_complex_divisor_polynomial_monic B
  rw [h,one_pow,mul_one]

theorem hill_complex_divisor_square_scalar_unique (B : Finset ℝ) (c d : ℂ)
    (h : C c*(hillComplexDivisorPolynomial B)^2=C d*(hillComplexDivisorPolynomial B)^2) : c=d := by
  have hh := congrArg Polynomial.leadingCoeff h
  simpa only [hill_complex_divisor_square_leadingCoeff] using hh

theorem hill_complex_divisor_polynomial_real (B : Finset ℝ) (E : ℝ) :
    (hillComplexDivisorPolynomial B).eval (E:ℂ)=Complex.ofReal ((hillEndpointPolynomial B).eval E) := by
  rw [hill_complex_divisor_polynomial_eval,hill_complex_endpoint_product_real]

theorem hill_gapless_global_monic_square_factorization {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hb : Ici (0:ℝ) ⊆ hillRealSpectrum hq) :
    ∃ A : Finset ℝ, (∀ E, E∈A ↔ HillSimpleEdge hL hq hp E) ∧
      ∃ B : ℝ → Finset ℝ, ∃ c : ℝ → ℂ,
        (∀ t, c t≠0) ∧
        (∀ t E, E∈B t ↔ hillMovingDirichlet (hillEnergyFrame q L hL hq hp E) L t=0 ∧
          ¬ HillClosedResonance hL hq hp E) ∧
        ∀ t z, hillComplexDiscriminant hL hq hp z*c t*(hillComplexEndpointProduct (B t) z)^2=
          hillComplexEndpointProduct A z*
            (hillComplexMovingDirichlet (hillComplexEnergyFrame q L hL hq hp z) L t)^2 := by
  classical
  obtain ⟨A,hA,U,hU,he⟩ := hill_gapless_global_reduced_square hL hq hp hb
  have h (t : ℝ) := hill_reduced_square_polynomial hL hq hp A (U t) t (hU t) (he t)
  choose P hP using h
  have hf (t : ℝ) := hill_reduced_square_polynomial_factorization hL hq hp hb A hA t
    (U t) (hU t) (he t) (P t) (hP t)
  choose B hB c hc hfac using hf
  refine ⟨A,hA,B,c,hc,hB,?_⟩
  intro t z
  have hh := he t z
  rw [hP t z,hfac t] at hh
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,hill_complex_divisor_polynomial_eval] at hh
  simpa only [mul_assoc] using hh

end SAP

namespace SAP

open Polynomial

/-! S121–S130. Exact high-energy normalization on the real subsequence of
free sine maxima. In particular, the scalar from the preceding factorization
is forced to be one, and the branch-point count is odd. -/

noncomputable def hillRealContourRoot (L : ℝ) (n : ℕ) : ℝ := hillContourRadius n/L
noncomputable def hillRealContourEnergy (L : ℝ) (n : ℕ) : ℝ := (hillRealContourRoot L n)^2

theorem hill_real_contour_radius_monotone : Monotone hillContourRadius := by
  intro m n h
  have hc : (m:ℝ)≤(n:ℝ) := by exact_mod_cast h
  unfold hillContourRadius
  linarith only [mul_le_mul_of_nonneg_right hc (show 0≤2*Real.pi by positivity)]

theorem hill_real_contour_root_pos (L : ℝ) (hL : 0<L) (n : ℕ) : 0<hillRealContourRoot L n := by
  unfold hillRealContourRoot hillContourRadius
  positivity

theorem hill_real_contour_root_tendsto (L : ℝ) (hL : 0<L) :
    Tendsto (hillRealContourRoot L) atTop atTop := by
  apply tendsto_atTop.2
  intro M
  obtain ⟨N,hN⟩ := hill_contour_radius_cofinal (L*M)
  filter_upwards [eventually_ge_atTop N] with n hn
  unfold hillRealContourRoot
  apply (le_div_iff₀ hL).2
  rw [mul_comm M L]
  exact hN.trans (hill_real_contour_radius_monotone hn)

theorem hill_real_contour_energy_tendsto (L : ℝ) (hL : 0<L) :
    Tendsto (hillRealContourEnergy L) atTop atTop := by
  apply tendsto_atTop.2
  intro M
  have hr : ∀ᶠ n : ℕ in atTop, max 1 M≤hillRealContourRoot L n :=
    (hill_real_contour_root_tendsto L hL) (eventually_ge_atTop (max 1 M))
  filter_upwards [hr] with n hn
  have h1 := (le_max_left 1 M).trans hn
  have h2 := (le_max_right 1 M).trans hn
  unfold hillRealContourEnergy
  nlinarith only [h1,h2,mul_nonneg (show 0≤hillRealContourRoot L n by linarith) (sub_nonneg.mpr h1)]

theorem hill_real_contour_sine_one (L : ℝ) (hL : 0<L) (n : ℕ) :
    Complex.sin ((hillRealContourRoot L n:ℂ)*(L:ℂ))=1 := by
  have hr : hillRealContourRoot L n*L=hillContourRadius n := by
    unfold hillRealContourRoot
    exact div_mul_cancel₀ _ hL.ne'
  rw [← Complex.ofReal_mul,hr,← Complex.ofReal_sin]
  have hs : Real.sin (hillContourRadius n)=1 := by
    simpa using hill_contour_radius_sine n 0
  rw [hs,Complex.ofReal_one]

theorem hill_real_contour_estimates {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) :
    ∃ K : ℝ, 0≤K ∧ ∀ n : ℕ, 1≤hillRealContourRoot L n → ∀ t : ℝ,
      ‖(hillRealContourRoot L n:ℂ)*hillComplexMovingDirichlet
        (hillComplexEnergyFrame q L hL hq hp (hillRealContourEnergy L n:ℂ)) L t-1‖≤K/hillRealContourRoot L n ∧
      ‖hillComplexDiscriminant hL hq hp (hillRealContourEnergy L n:ℂ)-1‖≤
        (K/hillRealContourRoot L n)*(2+K/hillRealContourRoot L n) := by
  obtain ⟨Q,hQ,hb⟩ := hill_periodic_potential_bound q L hL.ne' hq hp
  let K := Q*L*Real.exp (Q*L/2)
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro n hn t
  let r := hillRealContourRoot L n
  let w : ℂ := (r:ℂ)
  let B := Q*L*hillHighEnvelope w Q L/‖w‖
  have hr : 0<r := hill_real_contour_root_pos L hL n
  have hw : w≠0 := by dsimp [w]; exact_mod_cast hr.ne'
  have hnorm : ‖w‖=r := by simp [w,Complex.norm_real,abs_of_pos hr]
  have him : w.im=0 := Complex.ofReal_im r
  have he : (hillRealContourEnergy L n:ℂ)=w^2 := by
    simp only [hillRealContourEnergy,Complex.ofReal_pow,w,r]
  have hsin : Complex.sin (w*(L:ℂ))=1 := hill_real_contour_sine_one L hL n
  have hwr : 1≤‖w‖ := by rwa [hnorm]
  have hB : B≤K/r := by
    have h := hill_contour_error_envelope w Q L hQ hL.le hwr
    change B≤(K/‖w‖)*Real.exp (|w.im| * L) at h
    simpa only [hnorm,him,abs_zero,zero_mul,Real.exp_zero,mul_one] using h
  have hB0 : 0≤B := div_nonneg (mul_nonneg (mul_nonneg hQ hL.le)
    (hill_high_envelope_pos w Q L).le) (norm_nonneg _)
  rw [he]
  constructor
  · have h := hill_high_scaled_dirichlet_comparison hL hq hp w hw Q hQ hb t
    change ‖w*hillComplexMovingDirichlet (hillComplexEnergyFrame q L hL hq hp (w^2)) L t-
      Complex.sin (w*(L:ℂ))‖≤B at h
    rw [hsin] at h
    exact h.trans hB
  · have h := hill_high_discriminant_comparison hL hq hp w hw Q hQ hb
    change ‖hillComplexDiscriminant hL hq hp (w^2)-(Complex.sin (w*(L:ℂ)))^2‖≤
      B*(2*Real.exp (|w.im| * L)+B) at h
    rw [hsin,one_pow,him,abs_zero,zero_mul,Real.exp_zero,mul_one] at h
    exact h.trans (mul_le_mul hB (by linarith only [hB]) (by linarith only [hB0]) (hB0.trans hB))

theorem hill_real_contour_normalized_limits {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) (t : ℝ) :
    Tendsto (fun n : ℕ => (hillRealContourRoot L n:ℂ)*hillComplexMovingDirichlet
        (hillComplexEnergyFrame q L hL hq hp (hillRealContourEnergy L n:ℂ)) L t) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => hillComplexDiscriminant hL hq hp (hillRealContourEnergy L n:ℂ)) atTop (𝓝 1) := by
  obtain ⟨K,_,hest⟩ := hill_real_contour_estimates hL hq hp
  have hr := hill_real_contour_root_tendsto L hL
  have hlarge : ∀ᶠ n : ℕ in atTop, 1≤hillRealContourRoot L n := hr (eventually_ge_atTop 1)
  have hk : Tendsto (fun n : ℕ => K/hillRealContourRoot L n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x:=K)).mul (tendsto_inv_atTop_zero.comp hr)
  have hk2 : Tendsto (fun n : ℕ => (K/hillRealContourRoot L n)*(2+K/hillRealContourRoot L n)) atTop (𝓝 0) := by
    simpa using hk.mul ((tendsto_const_nhds (x:=(2:ℝ))).add hk)
  constructor
  · apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => dist_nonneg)) _ hk
    filter_upwards [hlarge] with n hn
    simpa only [dist_eq_norm] using (hest n hn t).1
  · apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => dist_nonneg)) _ hk2
    filter_upwards [hlarge] with n hn
    simpa only [dist_eq_norm] using (hest n hn t).2

theorem hill_real_endpoint_polynomial_natDegree (A : Finset ℝ) :
    (hillEndpointPolynomial A).natDegree=A.card := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [hillEndpointPolynomial]
  | @insert e A he ih =>
    have hA := (hill_endpoint_polynomial_monic A).ne_zero
    rw [hillEndpointPolynomial,Finset.prod_insert he,Finset.card_insert_of_notMem he]
    change ((X-C e)*hillEndpointPolynomial A).natDegree=A.card+1
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero e) hA,
      Polynomial.natDegree_X_sub_C,ih]
    omega

theorem hill_real_endpoint_eventually_pos (A : Finset ℝ) :
    ∀ᶠ E : ℝ in atTop, 0<(hillEndpointPolynomial A).eval E := by
  classical
  induction A using Finset.induction_on with
  | empty => exact Filter.Eventually.of_forall (fun E => by simp [hillEndpointPolynomial])
  | @insert e A he ih =>
    filter_upwards [ih,eventually_gt_atTop e] with E hE heE
    rw [hillEndpointPolynomial,Finset.prod_insert he,Polynomial.eval_mul,Polynomial.eval_sub,
      Polynomial.eval_X,Polynomial.eval_C]
    change 0<(E-e)*(hillEndpointPolynomial A).eval E
    exact mul_pos (sub_pos.mpr heE) hE

noncomputable def hillEnergyTimesDivisorSquare (B : Finset ℝ) : Polynomial ℝ :=
  X*(hillEndpointPolynomial B)^2

theorem hill_energy_times_divisor_square_monic (B : Finset ℝ) :
    (hillEnergyTimesDivisorSquare B).Monic :=
  Polynomial.monic_X.mul ((hill_endpoint_polynomial_monic B).pow 2)

theorem hill_energy_times_divisor_square_eval (B : Finset ℝ) (E : ℝ) :
    (hillEnergyTimesDivisorSquare B).eval E=E*((hillEndpointPolynomial B).eval E)^2 := by
  simp [hillEnergyTimesDivisorSquare]

theorem hill_energy_times_divisor_square_natDegree (B : Finset ℝ) :
    (hillEnergyTimesDivisorSquare B).natDegree=2*B.card+1 := by
  unfold hillEnergyTimesDivisorSquare
  rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 (hill_endpoint_polynomial_monic B).ne_zero),
    Polynomial.natDegree_X,Polynomial.natDegree_pow,hill_real_endpoint_polynomial_natDegree]
  omega

theorem hill_energy_times_divisor_square_eventually_pos (B : Finset ℝ) :
    ∀ᶠ E : ℝ in atTop, 0<(hillEnergyTimesDivisorSquare B).eval E := by
  filter_upwards [hill_real_endpoint_eventually_pos B,eventually_gt_atTop (0:ℝ)] with E hE h0
  rw [hill_energy_times_divisor_square_eval]
  positivity

/-- A nonzero constant times the quotient of two monic real polynomials
can tend to one along an unbounded real sequence only at equal degrees,
and only when the constant is exactly one. -/
theorem hill_monic_ratio_normalization (P R : Polynomial ℝ) (hP : P.Monic) (hR : R.Monic)
    (E : ℕ → ℝ) (hE : Tendsto E atTop atTop) (c : ℂ) (hc : c≠0)
    (hPn : ∀ᶠ n in atTop, P.eval (E n)≠0) (hRn : ∀ᶠ n in atTop, R.eval (E n)≠0)
    (h : Tendsto (fun n => c*((P.eval (E n)/R.eval (E n):ℝ):ℂ)) atTop (𝓝 1)) :
    P.natDegree=R.natDegree ∧ c=1 := by
  have hdeg : P.degree=R.degree := by
    rcases lt_trichotomy P.degree R.degree with hlt|heq|hgt
    · have h0 := (Polynomial.div_tendsto_atTop_zero_of_degree_lt hlt).comp hE
      have h0c : Tendsto (fun n => ((P.eval (E n)/R.eval (E n):ℝ):ℂ)) atTop (𝓝 0) := by
        simpa only [Function.comp_def,Complex.ofReal_zero] using
          (Complex.continuous_ofReal.continuousAt (x:=0)).tendsto.comp h0
      have hh : Tendsto (fun n => c*((P.eval (E n)/R.eval (E n):ℝ):ℂ)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x:=c)).mul h0c
      exact (one_ne_zero (tendsto_nhds_unique h hh)).elim
    · exact heq
    · have h0 := (Polynomial.div_tendsto_atTop_zero_of_degree_lt hgt).comp hE
      have h0c : Tendsto (fun n => ((R.eval (E n)/P.eval (E n):ℝ):ℂ)) atTop (𝓝 0) := by
        simpa only [Function.comp_def,Complex.ofReal_zero] using
          (Complex.continuous_ofReal.continuousAt (x:=0)).tendsto.comp h0
      have hh : Tendsto (fun n => (c*((P.eval (E n)/R.eval (E n):ℝ):ℂ))*
        ((R.eval (E n)/P.eval (E n):ℝ):ℂ)) atTop (𝓝 0) := by
        simpa using h.mul h0c
      have hconst : Tendsto (fun _ : ℕ => c) atTop (𝓝 0) := by
        apply hh.congr'
        filter_upwards [hPn,hRn] with n hnP hnR
        have ha : (Complex.ofReal (P.eval (E n)))≠0 := by exact_mod_cast hnP
        have hb : (Complex.ofReal (R.eval (E n)))≠0 := by exact_mod_cast hnR
        push_cast
        field_simp
      exact (hc (tendsto_nhds_unique hconst tendsto_const_nhds).symm).elim
  have hratio := (Polynomial.div_tendsto_atTop_leadingCoeff_div_of_degree_eq hdeg).comp hE
  have hpr : P.leadingCoeff=1 := hP
  have hrr : R.leadingCoeff=1 := hR
  rw [hpr,hrr,div_one] at hratio
  have hratioc : Tendsto (fun n => ((P.eval (E n)/R.eval (E n):ℝ):ℂ)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,Complex.ofReal_one] using
      (Complex.continuous_ofReal.continuousAt (x:=1)).tendsto.comp hratio
  have hc' : Tendsto (fun n => c*((P.eval (E n)/R.eval (E n):ℝ):ℂ)) atTop (𝓝 c) := by
    simpa using (tendsto_const_nhds (x:=c)).mul hratioc
  refine ⟨?_,tendsto_nhds_unique hc' h⟩
  rw [Polynomial.degree_eq_natDegree hP.ne_zero,Polynomial.degree_eq_natDegree hR.ne_zero] at hdeg
  exact_mod_cast hdeg

/-- The actual Hill data force the constant and the degree of the moving
polynomial. This uses real high-energy estimates, not formal leading-term
cancellation of unrelated entire functions. -/
theorem hill_actual_monic_normalization {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (A B : Finset ℝ) (c : ℂ) (hc : c≠0) (t : ℝ)
    (he : ∀ z, hillComplexDiscriminant hL hq hp z*c*(hillComplexEndpointProduct B z)^2=
      hillComplexEndpointProduct A z*(hillComplexMovingDirichlet
        (hillComplexEnergyFrame q L hL hq hp z) L t)^2) :
    A.card=2*B.card+1 ∧ c=1 := by
  let E := hillRealContourEnergy L
  let P := hillEnergyTimesDivisorSquare B
  let R := hillEndpointPolynomial A
  let D := fun n : ℕ => hillComplexMovingDirichlet (hillComplexEnergyFrame q L hL hq hp (E n:ℂ)) L t
  let d := fun n : ℕ => hillComplexDiscriminant hL hq hp (E n:ℂ)
  let w := fun n : ℕ => (hillRealContourRoot L n:ℂ)
  have hE := hill_real_contour_energy_tendsto L hL
  have hlim := hill_real_contour_normalized_limits hL hq hp t
  have hD : Tendsto (fun n => w n*D n) atTop (𝓝 1) := hlim.1
  have hd : Tendsto d atTop (𝓝 1) := hlim.2
  have hPn : ∀ᶠ n in atTop, P.eval (E n)≠0 := by
    have hh : ∀ᶠ n in atTop, 0<P.eval (E n) := hE (hill_energy_times_divisor_square_eventually_pos B)
    exact hh.mono (fun _ hx => ne_of_gt hx)
  have hRn : ∀ᶠ n in atTop, R.eval (E n)≠0 := by
    have hh : ∀ᶠ n in atTop, 0<R.eval (E n) := hE (hill_real_endpoint_eventually_pos A)
    exact hh.mono (fun _ hx => ne_of_gt hx)
  have hdn : ∀ᶠ n in atTop, d n≠0 := hd (isOpen_ne.mem_nhds (one_ne_zero : (1:ℂ)≠0))
  have hlim' : Tendsto (fun n => (w n*D n)^2/d n) atTop (𝓝 1) := by
    have hh := (hD.pow 2).div hd (one_ne_zero : (1:ℂ)≠0)
    change Tendsto (fun n => (w n*D n)^2/d n) atTop (𝓝 ((1:ℂ)^2/1)) at hh
    simpa using hh
  have hratio : Tendsto (fun n => c*((P.eval (E n)/R.eval (E n):ℝ):ℂ)) atTop (𝓝 1) := by
    apply hlim'.congr'
    filter_upwards [hRn,hdn] with n hnR hnd
    have hr : (Complex.ofReal (R.eval (E n)))≠0 := by exact_mod_cast hnR
    have hz : (E n:ℂ)=w n^2 := by simp [E,w,hillRealContourEnergy,Complex.ofReal_pow]
    have hh := he (E n:ℂ)
    rw [hill_complex_endpoint_product_real B,hill_complex_endpoint_product_real A] at hh
    change d n*c*(Complex.ofReal ((hillEndpointPolynomial B).eval (E n)))^2=
      (Complex.ofReal (R.eval (E n)))*(D n)^2 at hh
    have hP : (Complex.ofReal (P.eval (E n)))=w n^2*(Complex.ofReal ((hillEndpointPolynomial B).eval (E n)))^2 := by
      change (Complex.ofReal ((hillEnergyTimesDivisorSquare B).eval (E n)))=_
      rw [hill_energy_times_divisor_square_eval,Complex.ofReal_mul,Complex.ofReal_pow,hz]
    have hh' : d n*c*(Complex.ofReal (P.eval (E n)))=(Complex.ofReal (R.eval (E n)))*(w n*D n)^2 := by
      rw [hP]
      linear_combination (w n)^2*hh
    push_cast
    calc
      (w n*D n)^2/d n = (c*(Complex.ofReal (P.eval (E n))))/(Complex.ofReal (R.eval (E n))) :=
        (div_eq_div_iff hnd hr).2 (by linear_combination -hh')
      _ = c*((Complex.ofReal (P.eval (E n)))/(Complex.ofReal (R.eval (E n)))) := by ring
  obtain ⟨hdeg,hc1⟩ := hill_monic_ratio_normalization P R
    (hill_energy_times_divisor_square_monic B) (hill_endpoint_polynomial_monic A) E hE c hc hPn hRn hratio
  change (hillEnergyTimesDivisorSquare B).natDegree=(hillEndpointPolynomial A).natDegree at hdeg
  rw [hill_energy_times_divisor_square_natDegree,hill_real_endpoint_polynomial_natDegree] at hdeg
  exact ⟨hdeg.symm,hc1⟩

/-- Global normalized inverse polynomial identity and exact finite genus. -/
theorem hill_gapless_global_normalized_square {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hb : Ici (0:ℝ) ⊆ hillRealSpectrum hq) :
    ∃ A : Finset ℝ, (∀ E, E∈A ↔ HillSimpleEdge hL hq hp E) ∧
      ∃ B : ℝ → Finset ℝ,
        (∀ t, A.card=2*(B t).card+1) ∧
        (∀ t E, E∈B t ↔ hillMovingDirichlet (hillEnergyFrame q L hL hq hp E) L t=0 ∧
          ¬ HillClosedResonance hL hq hp E) ∧
        ∀ t z, hillComplexDiscriminant hL hq hp z*(hillComplexEndpointProduct (B t) z)^2=
          hillComplexEndpointProduct A z*(hillComplexMovingDirichlet
            (hillComplexEnergyFrame q L hL hq hp z) L t)^2 := by
  obtain ⟨A,hA,B,c,hc,hB,he⟩ := hill_gapless_global_monic_square_factorization hL hq hp hb
  have h (t : ℝ) := hill_actual_monic_normalization hL hq hp A (B t) (c t) (hc t) t (he t)
  refine ⟨A,hA,B,fun t => (h t).1,hB,?_⟩
  intro t z
  have hh := he t z
  rwa [(h t).2,mul_one] at hh

end SAP

namespace SAP

open Polynomial

/-! S131–S140. Removal of the remaining divisor, global sign selection,
and a base-point independent entire factor. -/

theorem hill_complex_endpoint_product_at_imaginary_ne_zero (A : Finset ℝ) :
    hillComplexEndpointProduct A Complex.I≠0 := by
  intro h
  obtain ⟨e,_,he⟩ := (hill_complex_endpoint_product_zero_iff A Complex.I).1 h
  have hi := congrArg Complex.im he
  norm_num at hi

theorem hill_complex_endpoint_product_isolated (A : Finset ℝ) (a : ℂ) :
    ∀ᶠ z in 𝓝 a, z=a ∨ hillComplexEndpointProduct A z≠0 := by
  by_cases h : hillComplexEndpointProduct A a=0
  · obtain ⟨e,he,ha⟩ := (hill_complex_endpoint_product_zero_iff A a).1 h
    obtain ⟨V,hV,hn,hf⟩ := hill_complex_endpoint_product_simple_factor A e he
    rw [ha]
    apply hill_entire_factor_isolated _ V _ 1 (hV _).continuousAt hn
    intro z
    simpa only [pow_one] using hf z
  · have hc := (hill_complex_endpoint_product_entire A a).continuousAt
    filter_upwards [hc (isOpen_ne.mem_nhds h)] with z hz
    exact Or.inr hz

/-- An entire numerator vanishing at every member of a finite simple
real divisor is divisible by that divisor in the ring of entire functions. -/
theorem hill_entire_divisor_quotient (A : Finset ℝ) (Q : ℂ → ℂ)
    (hQ : ∀ z, AnalyticAt ℂ Q z) (hz : ∀ e∈A, Q (e:ℂ)=0) :
    ∃ H : ℂ → ℂ, (∀ z, AnalyticAt ℂ H z) ∧
      ∀ z, hillComplexEndpointProduct A z*H z=Q z := by
  let P := hillComplexEndpointProduct A
  have hi := hill_complex_endpoint_product_isolated A
  have hl (a : ℂ) : ∃ V : ℂ → ℂ, AnalyticAt ℂ V a ∧ ∀ z, P z≠0 → V z=Q z/P z := by
    by_cases ha : P a=0
    · obtain ⟨e,he,hae⟩ := (hill_complex_endpoint_product_zero_iff A a).1 ha
      obtain ⟨K,hK,hn,hP⟩ := hill_complex_endpoint_product_simple_factor A e he
      obtain ⟨W,hW,_,hWQ⟩ := hill_entire_linear_factor Q hQ (e:ℂ) (hz e he)
      refine ⟨fun z => W z/K z,?_,?_⟩
      · rw [hae]
        exact (hW _).div (hK _) hn
      · intro z hne
        have hne' : z-(e:ℂ)≠0 := by
          intro h
          apply hne
          change hillComplexEndpointProduct A z = 0
          rw [hP,h,zero_mul]
        have hk : K z≠0 := by
          intro h
          apply hne
          change hillComplexEndpointProduct A z = 0
          rw [hP,h,mul_zero]
        change W z / K z = Q z / hillComplexEndpointProduct A z
        rw [hWQ,hP]
        field_simp
    · exact ⟨fun z => Q z/P z,(hQ a).div (hill_complex_endpoint_product_entire A a) ha,fun _ _ => rfl⟩
  obtain ⟨H,hH,hh⟩ := hill_glue_analytic_quotient P Q hi hl
  have hcP : Continuous P := continuous_iff_continuousAt.mpr (fun z => (hill_complex_endpoint_product_entire A z).continuousAt)
  have hcQ : Continuous Q := continuous_iff_continuousAt.mpr (fun z => (hQ z).continuousAt)
  have hcH : Continuous H := continuous_iff_continuousAt.mpr (fun z => (hH z).continuousAt)
  exact ⟨H,hH,hill_analytic_quotient_identity P Q H hi hcP hcQ hcH hh⟩

theorem hill_entire_eq_of_local_eq (f g : ℂ → ℂ) (a : ℂ)
    (hf : ∀ z, AnalyticAt ℂ f z) (hg : ∀ z, AnalyticAt ℂ g z)
    (he : f =ᶠ[𝓝 a] g) : f=g := by
  have h1 : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf z
  have h2 : AnalyticOnNhd ℂ g Set.univ := fun z _ => hg z
  exact h1.eq_of_eventuallyEq h2 he

theorem hill_entire_cancel_nonzero (F f g : ℂ → ℂ) (a : ℂ)
    (hF : ContinuousAt F a) (hn : F a≠0)
    (hf : ∀ z, AnalyticAt ℂ f z) (hg : ∀ z, AnalyticAt ℂ g z)
    (he : ∀ z, F z*f z=F z*g z) : f=g := by
  apply hill_entire_eq_of_local_eq f g a hf hg
  filter_upwards [hF (isOpen_ne.mem_nhds hn)] with z hz
  exact mul_left_cancel₀ hz (he z)

theorem hill_entire_square_sign (f g : ℂ → ℂ) (a : ℂ)
    (hf : ∀ z, AnalyticAt ℂ f z) (hg : ∀ z, AnalyticAt ℂ g z)
    (hn : f a+g a≠0) (he : ∀ z, (f z)^2=(g z)^2) : f=g := by
  apply hill_entire_cancel_nonzero (fun z => f z+g z) f g a
    ((hf a).continuousAt.add (hg a).continuousAt) hn hf hg
  intro z
  linear_combination he z

theorem hill_real_contour_energy_pos (L : ℝ) (hL : 0<L) (n : ℕ) :
    0<hillRealContourEnergy L n := sq_pos_of_pos (hill_real_contour_root_pos L hL n)

theorem hill_real_contour_uniform_dirichlet_positive {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) :
    ∃ n : ℕ, ∀ t : ℝ, 0<hillMovingDirichlet
      (hillEnergyFrame q L hL hq hp (hillRealContourEnergy L n)) L t := by
  obtain ⟨K,_,hest⟩ := hill_real_contour_estimates hL hq hp
  obtain ⟨n,hn⟩ := hill_contour_radius_cofinal (L*max 1 (K+1))
  have hr : max 1 (K+1)≤hillRealContourRoot L n := by
    unfold hillRealContourRoot
    apply (le_div_iff₀ hL).2
    simpa only [mul_comm] using hn
  have hr1 : 1≤hillRealContourRoot L n := (le_max_left _ _).trans hr
  have hrK : K+1≤hillRealContourRoot L n := (le_max_right _ _).trans hr
  have hr0 := hill_real_contour_root_pos L hL n
  have hsmall : K/hillRealContourRoot L n<1 := (div_lt_iff₀ hr0).2 (by linarith)
  refine ⟨n,?_⟩
  intro t
  have hh := (hest n hr1 t).1
  rw [hill_complex_moving_dirichlet_real_restriction,← Complex.ofReal_mul,
    ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hh
  have hlt := (abs_lt.mp (hh.trans_lt hsmall)).1
  by_contra hnpos
  have hm := mul_nonpos_of_nonneg_of_nonpos hr0.le (le_of_not_gt hnpos)
  linarith only [hlt,hm]

theorem hill_moving_divisor_nonpositive {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hb : Ici (0:ℝ) ⊆ hillRealSpectrum hq) (t : ℝ) (B : Finset ℝ)
    (hB : ∀ E, E∈B ↔ hillMovingDirichlet (hillEnergyFrame q L hL hq hp E) L t=0 ∧
      ¬ HillClosedResonance hL hq hp E) : ∀ e∈B, e≤0 := by
  intro e he
  by_contra hn
  exact ((hB e).1 he).2 ((hill_positive_dirichlet_zero_iff hL hq hp hb (lt_of_not_ge hn) t).1 ((hB e).1 he).1)

theorem hill_real_endpoint_positive_of_nonpositive (B : Finset ℝ)
    (hB : ∀ e∈B, e≤0) {E : ℝ} (hE : 0<E) : 0<(hillEndpointPolynomial B).eval E := by
  rw [hill_endpoint_polynomial_eval]
  apply Finset.prod_pos
  intro e he
  exact sub_pos.mpr ((hB e he).trans_lt hE)

theorem hill_complex_endpoint_positive_real (B : Finset ℝ)
    (hB : ∀ e∈B, e≤0) {E : ℝ} (hE : 0<E) :
    0<(hillComplexEndpointProduct B (E:ℂ)).re ∧ (hillComplexEndpointProduct B (E:ℂ)).im=0 := by
  rw [hill_complex_endpoint_product_real]
  exact ⟨by simpa only [Complex.ofReal_re] using hill_real_endpoint_positive_of_nonpositive B hB hE,
    Complex.ofReal_im _⟩

/-- Reconstruction of the common entire factor from one base point, then
removal of the sign ambiguity using the uniform positive high-energy mode. -/
theorem hill_gapless_global_common_entire_factor {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hb : Ici (0:ℝ) ⊆ hillRealSpectrum hq) :
    ∃ A : Finset ℝ, (∀ E, E∈A ↔ HillSimpleEdge hL hq hp E) ∧
      ∃ B : ℝ → Finset ℝ, ∃ H : ℂ → ℂ,
        (∀ z, AnalyticAt ℂ H z) ∧ (∀ t, A.card=2*(B t).card+1) ∧
        (∀ t E, E∈B t ↔ hillMovingDirichlet (hillEnergyFrame q L hL hq hp E) L t=0 ∧
          ¬ HillClosedResonance hL hq hp E) ∧
        (∀ z, hillComplexDiscriminant hL hq hp z=hillComplexEndpointProduct A z*(H z)^2) ∧
        ∀ t z, hillComplexMovingDirichlet (hillComplexEnergyFrame q L hL hq hp z) L t=
          H z*hillComplexEndpointProduct (B t) z := by
  obtain ⟨A,hA,B,hcard,hB,he⟩ := hill_gapless_global_normalized_square hL hq hp hb
  let D := hillComplexDiscriminant hL hq hp
  let R := hillComplexEndpointProduct A
  let F := fun t : ℝ => hillComplexEndpointProduct (B t)
  let Q := fun t : ℝ => fun z : ℂ => hillComplexMovingDirichlet (hillComplexEnergyFrame q L hL hq hp z) L t
  have hQ (t : ℝ) (z : ℂ) : AnalyticAt ℂ (Q t) z := hill_complex_moving_dirichlet_entire hL hq hp z t
  have hF (t : ℝ) (z : ℂ) : AnalyticAt ℂ (F t) z := hill_complex_endpoint_product_entire (B t) z
  have hQ0 (e : ℝ) (hme : e∈B 0) : Q 0 (e:ℂ)=0 := by
    change hillComplexMovingDirichlet (hillComplexEnergyFrame q L hL hq hp (e:ℂ)) L 0=0
    rw [hill_complex_moving_dirichlet_real_restriction,((hB 0 e).1 hme).1,Complex.ofReal_zero]
  obtain ⟨H,hH,hH0⟩ := hill_entire_divisor_quotient (B 0) (Q 0) (hQ 0) hQ0
  have hH0' (z : ℂ) : F 0 z*H z=Q 0 z := hH0 z
  have hD : D = fun z => R z*(H z)^2 := by
    apply hill_entire_cancel_nonzero (fun z => (F 0 z)^2) D (fun z => R z*(H z)^2) Complex.I
      ((hF 0 _).pow 2).continuousAt (pow_ne_zero 2 (hill_complex_endpoint_product_at_imaginary_ne_zero _))
      (hill_complex_discriminant_entire hL hq hp)
      (fun z => (hill_complex_endpoint_product_entire A z).mul ((hH z).pow 2))
    intro z
    have hh := he 0 z
    change D z*(F 0 z)^2=R z*(Q 0 z)^2 at hh
    rw [← hH0' z] at hh
    linear_combination hh
  have hDs (z : ℂ) : D z=R z*(H z)^2 := congrFun hD z
  obtain ⟨n,hn⟩ := hill_real_contour_uniform_dirichlet_positive hL hq hp
  let E := hillRealContourEnergy L n
  let a : ℂ := (E:ℂ)
  have hE : 0<E := hill_real_contour_energy_pos L hL n
  have hFp (t : ℝ) : 0<(F t a).re ∧ (F t a).im=0 :=
    hill_complex_endpoint_positive_real (B t) (hill_moving_divisor_nonpositive hL hq hp hb t (B t) (hB t)) hE
  have hQp (t : ℝ) : 0<(Q t a).re := by
    change 0<(hillComplexMovingDirichlet (hillComplexEnergyFrame q L hL hq hp (E:ℂ)) L t).re
    rw [hill_complex_moving_dirichlet_real_restriction,Complex.ofReal_re]
    exact hn t
  have hHp : 0<(H a).re := by
    have hh := congrArg Complex.re (hH0' a)
    rw [Complex.mul_re,(hFp 0).2,zero_mul,sub_zero] at hh
    by_contra h
    have hneg := mul_nonpos_of_nonneg_of_nonpos (hFp 0).1.le (le_of_not_gt h)
    linarith only [hh,hneg,hQp 0]
  have hfact (t : ℝ) : Q t = fun z => H z*F t z := by
    apply hill_entire_square_sign (Q t) (fun z => H z*F t z) a (hQ t) (fun z => (hH z).mul (hF t z))
    · intro hz
      have hh := congrArg Complex.re hz
      rw [Complex.add_re,Complex.mul_re,(hFp t).2,mul_zero,sub_zero,Complex.zero_re] at hh
      linarith only [hh,hQp t,mul_pos hHp (hFp t).1]
    · have heq : (fun z => (Q t z)^2) = fun z => (H z*F t z)^2 := by
        apply hill_entire_cancel_nonzero R (fun z => (Q t z)^2) (fun z => (H z*F t z)^2) Complex.I
          (hill_complex_endpoint_product_entire A _).continuousAt (hill_complex_endpoint_product_at_imaginary_ne_zero A)
          (fun z => (hQ t z).pow 2) (fun z => ((hH z).mul (hF t z)).pow 2)
        intro z
        have hh := he t z
        change D z*(F t z)^2=R z*(Q t z)^2 at hh
        rw [hDs z] at hh
        linear_combination -hh
      exact congrFun heq
  exact ⟨A,hA,B,H,hH,hcard,hB,hDs,fun t z => congrFun (hfact t) z⟩

/-! S141–S145. The real common factor and the actual spectral invariant.
No derivative regularity is assumed to obtain the factorization. -/

theorem hill_common_factor_real_of_positive_eval (H : ℂ → ℂ) (F Q : ℝ → ℝ)
    (E : ℝ) (hF : 0<F E) (he : (Q E:ℂ)=H (E:ℂ)*(F E:ℂ)) :
    H (E:ℂ)=((H (E:ℂ)).re:ℂ) := by
  have hh := congrArg Complex.im he
  rw [Complex.ofReal_im,Complex.mul_im,Complex.ofReal_im,mul_zero,zero_add,Complex.ofReal_re] at hh
  have hzero : (H (E:ℂ)).im=0 := (mul_eq_zero.mp hh.symm).resolve_right hF.ne'
  apply Complex.ext
  · simp
  · simpa only [Complex.ofReal_im] using hzero

theorem hill_gapless_global_real_factor {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hb : Ici (0:ℝ) ⊆ hillRealSpectrum hq) :
    ∃ A : Finset ℝ, (∀ E, E∈A ↔ HillSimpleEdge hL hq hp E) ∧
      ∃ B : ℝ → Finset ℝ, ∃ H : ℝ → ℝ,
        Continuous H ∧ (∀ t, A.card=2*(B t).card+1) ∧
        (∀ t E, E∈B t ↔ hillMovingDirichlet (hillEnergyFrame q L hL hq hp E) L t=0 ∧
          ¬ HillClosedResonance hL hq hp E) ∧
        (∀ E : ℝ, 0<E → 1-(hillEnergyTrace q L hL hq hp E/2)^2=(hillEndpointPolynomial A).eval E*(H E)^2) ∧
        ∀ E t, hillMovingQuadratic (hillEnergyFrame q L hL hq hp E) L t=H E*(hillEndpointPolynomial (B t)).eval E := by
  obtain ⟨A,hA,B,H,hH,hcard,hB,hD,hQ⟩ := hill_gapless_global_common_entire_factor hL hq hp hb
  let G := fun E : ℝ => (H (E:ℂ)).re
  have hcont : Continuous H := continuous_iff_continuousAt.mpr (fun z => (hH z).continuousAt)
  refine ⟨A,hA,B,G,Complex.continuous_re.comp (hcont.comp Complex.continuous_ofReal),hcard,hB,?_,?_⟩
  · intro E hE
    have hpos : 0<(hillEndpointPolynomial (B 0)).eval E := hill_real_endpoint_positive_of_nonpositive _
      (hill_moving_divisor_nonpositive hL hq hp hb 0 (B 0) (hB 0)) hE
    have h0 := hQ 0 (E:ℂ)
    rw [hill_complex_moving_dirichlet_real_restriction,hill_complex_endpoint_product_real] at h0
    have hreal := hill_common_factor_real_of_positive_eval H
      (fun x => (hillEndpointPolynomial (B 0)).eval x)
      (fun x => hillMovingDirichlet (hillEnergyFrame q L hL hq hp x) L 0) E hpos h0
    have hh := hD (E:ℂ)
    rw [hill_complex_discriminant_real_restriction,hill_complex_endpoint_product_real,hreal] at hh
    change (1-(hillEnergyTrace q L hL hq hp E/2)^2:ℝ) = (hillEndpointPolynomial A).eval E*(G E)^2
    exact_mod_cast hh
  · intro E t
    have hh := hQ t (E:ℂ)
    rw [hill_complex_moving_dirichlet_real_restriction,hill_complex_endpoint_product_real] at hh
    have hr := congrArg Complex.re hh
    rw [Complex.ofReal_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at hr
    rw [← hill_moving_dirichlet_quadratic _ hp]
    exact hr

theorem hill_real_factor_nonzero_on_elliptic {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (A : Finset ℝ) (H : ℝ → ℝ)
    (he : ∀ E : ℝ, 0<E → 1-(hillEnergyTrace q L hL hq hp E/2)^2=(hillEndpointPolynomial A).eval E*(H E)^2)
    {E : ℝ} (hE : 0<E) (htrace : (hillEnergyTrace q L hL hq hp E)^2<4) : H E≠0 := by
  intro hn
  have hh := he E hE
  rw [hn,zero_pow (by decide : 2≠0),mul_zero] at hh
  nlinarith only [hh,htrace]

theorem hill_moving_divisor_periodic {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (B : ℝ → Finset ℝ)
    (hB : ∀ t E, E∈B t ↔ hillMovingDirichlet (hillEnergyFrame q L hL hq hp E) L t=0 ∧
      ¬ HillClosedResonance hL hq hp E) : Function.Periodic B L := by
  intro t
  ext E
  rw [hB,hB,hill_moving_dirichlet_periodic (hillEnergyFrame q L hL hq hp E) hp t]

theorem hill_moving_divisor_card_constant (A : Finset ℝ) (B : ℝ → Finset ℝ)
    (hc : ∀ t, A.card=2*(B t).card+1) (t s : ℝ) : (B t).card=(B s).card := by
  have ht := hc t
  have hs := hc s
  omega

theorem hill_moving_polynomial_degree_constant (A : Finset ℝ) (B : ℝ → Finset ℝ)
    (hc : ∀ t, A.card=2*(B t).card+1) (t s : ℝ) :
    (hillEndpointPolynomial (B t)).natDegree=(hillEndpointPolynomial (B s)).natDegree := by
  rw [hill_real_endpoint_polynomial_natDegree,hill_real_endpoint_polynomial_natDegree]
  exact hill_moving_divisor_card_constant A B hc t s

theorem hill_moving_polynomial_periodic {L : ℝ} (B : ℝ → Finset ℝ)
    (hB : Function.Periodic B L) : Function.Periodic (fun t => hillEndpointPolynomial (B t)) L := by
  intro t
  change hillEndpointPolynomial (B (t+L)) = hillEndpointPolynomial (B t)
  rw [hB t]

theorem hill_moving_polynomial_monic (B : ℝ → Finset ℝ) (t : ℝ) :
    (hillEndpointPolynomial (B t)).Monic := hill_endpoint_polynomial_monic _

end SAP

namespace SAP
open Polynomial

/-! S146–S150. Recover time jets through fixed finite interpolation.
The first two jets require only continuity of the potential. -/
theorem hill_moving_quadratic_first_two_jets {q : ℝ → ℝ} {E L : ℝ} (F : HillFrame q E)
    (t : ℝ) :
    HasDerivAt (hillMovingQuadratic F L) (hillMovingQuadraticD F L t) t ∧
    HasDerivAt (hillMovingQuadraticD F L) (hillMovingQuadraticDD F L t) t := by
  have hy := F.first.1 t
  have hp := F.first.2 t
  have hz := F.second.1 t
  have hr := F.second.2 t
  have hc (c : ℝ) := hasDerivAt_const (x:=t) (c:=c)
  have h1 := (((hc (F.z L)).mul (hy.pow 2)).add
    ((hc (F.r L-F.y L)).mul (hy.mul hz))).sub ((hc (F.p L)).mul (hz.pow 2))
  have h1' : HasDerivAt (hillMovingQuadratic F L) (hillMovingQuadraticD F L t) t := by
    apply h1.congr_deriv
    unfold hillMovingQuadraticD
    ring
  have h2 := (((hc (2*F.z L)).mul (hy.mul hp)).add
    ((hc (F.r L-F.y L)).mul ((hp.mul hz).add (hy.mul hr)))).sub
    ((hc (2*F.p L)).mul (hz.mul hr))
  have h2' : HasDerivAt (hillMovingQuadraticD F L) (hillMovingQuadraticDD F L t) t := by
    apply h2.congr_deriv
    unfold hillMovingQuadraticDD hillMovingQuadratic
    ring
  exact ⟨h1',h2'⟩

theorem hill_interpolation_reproduces {m : ℕ} (v : Fin (m+1) → ℝ)
    (hv : Function.Injective v) (P : ℝ[X]) (hP : P.natDegree ≤ m) :
    P=Lagrange.interpolate Finset.univ v (fun i => P.eval (v i)) := by
  apply Lagrange.eq_interpolate (fun i _ j _ h => hv h)
  have hd : P.degree≤(m : WithBot ℕ) := Polynomial.degree_le_of_natDegree_le hP
  apply lt_of_le_of_lt hd
  simp
  exact_mod_cast (Nat.lt_succ_self m)

theorem hill_interpolation_eval_formula {m : ℕ} (v : Fin (m+1) → ℝ)
    (r : Fin (m+1) → ℝ) (E : ℝ) :
    (Lagrange.interpolate Finset.univ v r).eval E =
      ∑ i, r i*(Lagrange.basis Finset.univ v i).eval E := by
  rw [Lagrange.interpolate_apply,Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul,Polynomial.eval_C]

theorem hill_interpolation_time_derivative {m : ℕ} (v : Fin (m+1) → ℝ)
    (f g : ℝ → Fin (m+1) → ℝ)
    (h : ∀ i t, HasDerivAt (fun x => f x i) (g t i) t) (E t : ℝ) :
    HasDerivAt (fun x => (Lagrange.interpolate Finset.univ v (f x)).eval E)
      ((Lagrange.interpolate Finset.univ v (g t)).eval E) t := by
  simp only [hill_interpolation_eval_formula]
  exact HasDerivAt.fun_sum (fun i _ => (h i t).mul_const _)

theorem hill_interpolation_degree_bound {m : ℕ} (v : Fin (m+1) → ℝ)
    (hv : Function.Injective v) (r : Fin (m+1) → ℝ) :
    (Lagrange.interpolate Finset.univ v r).natDegree ≤ m := by
  apply Polynomial.natDegree_le_of_degree_le
  have hh := Lagrange.degree_interpolate_le r
    (show Set.InjOn v (↑(Finset.univ : Finset (Fin (m+1)))) from fun _ _ _ _ h => hv h)
  simpa using hh

theorem hill_bounded_polynomial_derivative_from_samples {m : ℕ}
    (v : Fin (m+1) → ℝ) (hv : Function.Injective v)
    (P : ℝ → ℝ[X]) (hd : ∀ t, (P t).natDegree ≤ m)
    (g : ℝ → Fin (m+1) → ℝ)
    (hg : ∀ i t, HasDerivAt (fun x => (P x).eval (v i)) (g t i) t) :
    ∃ G : ℝ → ℝ[X], (∀ t, (G t).natDegree ≤ m) ∧
      ∀ E t, HasDerivAt (fun x => (P x).eval E) ((G t).eval E) t := by
  let G := fun t => Lagrange.interpolate Finset.univ v (g t)
  refine ⟨G,fun t => hill_interpolation_degree_bound v hv (g t),?_⟩
  intro E t
  have hh := hill_interpolation_time_derivative v (fun x i => (P x).eval (v i)) g hg E t
  have he : (fun x => (Lagrange.interpolate Finset.univ v (fun i => (P x).eval (v i))).eval E) =
      (fun x => (P x).eval E) := by
    funext x
    rw [← hill_interpolation_reproduces v hv (P x) (hd x)]
  rw [he] at hh
  exact hh

theorem hill_time_factor_derivative {F G : ℝ → ℝ} {a b t : ℝ}
    (c : ℝ) (he : ∀ x, F x=c*G x)
    (hf : HasDerivAt F a t) (hg : HasDerivAt G b t) : a=c*b := by
  have hh := (hasDerivAt_const (x:=t) (c:=c)).mul hg
  have he' : (fun x => c*G x)=F := funext (fun x => (he x).symm)
  change HasDerivAt (fun x => c*G x) _ t at hh
  rw [he'] at hh
  exact hf.unique (by simpa only [zero_mul,zero_add] using hh)

theorem hill_time_factor_divided_derivative {F G : ℝ → ℝ} {a t c : ℝ}
    (hc : c≠0) (he : ∀ x, F x=c*G x) (hf : HasDerivAt F a t) :
    HasDerivAt G (a/c) t := by
  have hh := hf.div_const c
  have he' : (fun x => F x/c)=G := by
    funext x
    rw [he]
    field_simp
  change HasDerivAt (fun x => F x/c) _ t at hh
  rwa [he'] at hh

theorem hill_reduced_polynomial_first_two_jets {q : ℝ → ℝ} {L : ℝ} {m : ℕ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (H : ℝ → ℝ) (P : ℝ → ℝ[X]) (hd : ∀ t, (P t).natDegree ≤ m)
    (hP : ∀ E t, hillMovingQuadratic (hillEnergyFrame q L hL hq hp E) L t=H E*(P t).eval E)
    (v : Fin (m+1) → ℝ) (hv : Function.Injective v) (hn : ∀ i, H (v i)≠0) :
    ∃ G J : ℝ → ℝ[X], (∀ t, (G t).natDegree ≤ m) ∧ (∀ t, (J t).natDegree ≤ m) ∧
      (∀ E t, HasDerivAt (fun x => (P x).eval E) ((G t).eval E) t) ∧
      ∀ E t, HasDerivAt (fun x => (G x).eval E) ((J t).eval E) t := by
  let g := fun t i => hillMovingQuadraticD (hillEnergyFrame q L hL hq hp (v i)) L t/H (v i)
  have hg (i : Fin (m+1)) (t : ℝ) : HasDerivAt (fun x => (P x).eval (v i)) (g t i) t :=
    hill_time_factor_divided_derivative (hn i) (hP (v i))
      (hill_moving_quadratic_first_two_jets (hillEnergyFrame q L hL hq hp (v i)) (L:=L) t).1
  obtain ⟨G,hG,h1⟩ := hill_bounded_polynomial_derivative_from_samples v hv P hd g hg
  have he (i : Fin (m+1)) : (fun x => (G x).eval (v i))=fun x => g x i :=
    funext (fun x => (h1 (v i) x).unique (hg i x))
  let j := fun t i => hillMovingQuadraticDD (hillEnergyFrame q L hL hq hp (v i)) L t/H (v i)
  have hj (i : Fin (m+1)) (t : ℝ) : HasDerivAt (fun x => (G x).eval (v i)) (j t i) t := by
    rw [he]
    exact (hill_moving_quadratic_first_two_jets (hillEnergyFrame q L hL hq hp (v i)) (L:=L) t).2.div_const _
  obtain ⟨J,hJ,h2⟩ := hill_bounded_polynomial_derivative_from_samples v hv G hG j hj
  exact ⟨G,J,hG,hJ,h1,h2⟩

theorem hill_reduced_polynomial_third_jet {q dq : ℝ → ℝ} {L : ℝ} {m : ℕ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hqd : ∀ t, HasDerivAt q (dq t) t)
    (H : ℝ → ℝ) (P G J : ℝ → ℝ[X]) (hd : ∀ t, (J t).natDegree ≤ m)
    (hP : ∀ E t, hillMovingQuadratic (hillEnergyFrame q L hL hq hp E) L t=H E*(P t).eval E)
    (h1 : ∀ E t, HasDerivAt (fun x => (P x).eval E) ((G t).eval E) t)
    (h2 : ∀ E t, HasDerivAt (fun x => (G x).eval E) ((J t).eval E) t)
    (v : Fin (m+1) → ℝ) (hv : Function.Injective v) (hn : ∀ i, H (v i)≠0) :
    ∃ K : ℝ → ℝ[X], (∀ t, (K t).natDegree ≤ m) ∧
      ∀ E t, HasDerivAt (fun x => (J x).eval E) ((K t).eval E) t := by
  have hG (E t : ℝ) : hillMovingQuadraticD (hillEnergyFrame q L hL hq hp E) L t=H E*(G t).eval E :=
    hill_time_factor_derivative (H E) (hP E)
      (hill_moving_quadratic_first_two_jets (hillEnergyFrame q L hL hq hp E) (L:=L) t).1 (h1 E t)
  have hJ (E t : ℝ) : hillMovingQuadraticDD (hillEnergyFrame q L hL hq hp E) L t=H E*(J t).eval E :=
    hill_time_factor_derivative (H E) (hG E)
      (hill_moving_quadratic_first_two_jets (hillEnergyFrame q L hL hq hp E) (L:=L) t).2 (h2 E t)
  let k := fun t i => (-4*(v i+q t)*hillMovingQuadraticD (hillEnergyFrame q L hL hq hp (v i)) L t-
    2*dq t*hillMovingQuadratic (hillEnergyFrame q L hL hq hp (v i)) L t)/H (v i)
  have hk (i : Fin (m+1)) (t : ℝ) : HasDerivAt (fun x => (J x).eval (v i)) (k t i) t :=
    hill_time_factor_divided_derivative (hn i) (hJ (v i))
      (hill_moving_quadratic_jet (hillEnergyFrame q L hL hq hp (v i)) hqd (L:=L) t).2.2
  exact hill_bounded_polynomial_derivative_from_samples v hv J hd k hk

end SAP

#print axioms SAP.hill_punctured_continuous_eq
#print axioms SAP.hill_exact_double_zero_value
#print axioms SAP.hill_exact_double_zero_isolated
#print axioms SAP.hill_exact_double_zero_factor_unique
#print axioms SAP.hill_cancel_linear_everywhere
#print axioms SAP.hill_exact_double_zero_of_quotient
#print axioms SAP.hill_exact_double_zero_at_simple_edge
#print axioms SAP.hill_reduced_square_exact_double_zero
#print axioms SAP.hill_complex_polynomial_eval_ext
#print axioms SAP.hill_complex_polynomial_root_division
#print axioms SAP.hill_complex_polynomial_linear_eval
#print axioms SAP.hill_complex_polynomial_double_division
#print axioms SAP.hill_polynomial_double_eval
#print axioms SAP.hill_polynomial_double_remove_root
#print axioms SAP.hill_polynomial_double_remove_local
#print axioms SAP.hill_complex_divisor_polynomial_monic
#print axioms SAP.hill_complex_divisor_polynomial_eval
#print axioms SAP.hill_complex_divisor_polynomial_natDegree
#print axioms SAP.hill_complex_divisor_polynomial_root_iff
#print axioms SAP.hill_complex_rootfree_polynomial_constant
#print axioms SAP.hill_polynomial_double_divisor_factorization
#print axioms SAP.hill_reduced_square_polynomial_factorization
#print axioms SAP.hill_complex_divisor_square_nonzero
#print axioms SAP.hill_complex_divisor_square_degree
#print axioms SAP.hill_complex_divisor_square_leadingCoeff
#print axioms SAP.hill_complex_divisor_square_scalar_unique
#print axioms SAP.hill_complex_divisor_polynomial_real
#print axioms SAP.hill_gapless_global_monic_square_factorization
#print axioms SAP.hill_real_contour_radius_monotone
#print axioms SAP.hill_real_contour_root_pos
#print axioms SAP.hill_real_contour_root_tendsto
#print axioms SAP.hill_real_contour_energy_tendsto
#print axioms SAP.hill_real_contour_sine_one
#print axioms SAP.hill_real_contour_estimates
#print axioms SAP.hill_real_contour_normalized_limits
#print axioms SAP.hill_real_endpoint_polynomial_natDegree
#print axioms SAP.hill_real_endpoint_eventually_pos
#print axioms SAP.hill_energy_times_divisor_square_monic
#print axioms SAP.hill_energy_times_divisor_square_eval
#print axioms SAP.hill_energy_times_divisor_square_natDegree
#print axioms SAP.hill_energy_times_divisor_square_eventually_pos
#print axioms SAP.hill_monic_ratio_normalization
#print axioms SAP.hill_actual_monic_normalization
#print axioms SAP.hill_gapless_global_normalized_square
#print axioms SAP.hill_complex_endpoint_product_at_imaginary_ne_zero
#print axioms SAP.hill_complex_endpoint_product_isolated
#print axioms SAP.hill_entire_divisor_quotient
#print axioms SAP.hill_entire_eq_of_local_eq
#print axioms SAP.hill_entire_cancel_nonzero
#print axioms SAP.hill_entire_square_sign
#print axioms SAP.hill_real_contour_energy_pos
#print axioms SAP.hill_real_contour_uniform_dirichlet_positive
#print axioms SAP.hill_moving_divisor_nonpositive
#print axioms SAP.hill_real_endpoint_positive_of_nonpositive
#print axioms SAP.hill_complex_endpoint_positive_real
#print axioms SAP.hill_gapless_global_common_entire_factor
#print axioms SAP.hill_common_factor_real_of_positive_eval
#print axioms SAP.hill_gapless_global_real_factor
#print axioms SAP.hill_real_factor_nonzero_on_elliptic
#print axioms SAP.hill_moving_divisor_periodic
#print axioms SAP.hill_moving_divisor_card_constant
#print axioms SAP.hill_moving_polynomial_degree_constant
#print axioms SAP.hill_moving_polynomial_periodic
#print axioms SAP.hill_moving_polynomial_monic
#print axioms SAP.hill_moving_quadratic_first_two_jets
#print axioms SAP.hill_interpolation_reproduces
#print axioms SAP.hill_interpolation_eval_formula
#print axioms SAP.hill_interpolation_time_derivative
#print axioms SAP.hill_interpolation_degree_bound
#print axioms SAP.hill_bounded_polynomial_derivative_from_samples
#print axioms SAP.hill_time_factor_derivative
#print axioms SAP.hill_time_factor_divided_derivative
#print axioms SAP.hill_reduced_polynomial_first_two_jets
#print axioms SAP.hill_reduced_polynomial_third_jet

namespace SAP
open Polynomial

/-! S151–S160. Recover the potential from the conserved spectral polynomial
before taking any third time derivative. The degree-zero case is included. -/

theorem hill_interpolation_coeff_formula {m : ℕ} (v : Fin (m+1) → ℝ)
    (r : Fin (m+1) → ℝ) (k : ℕ) :
    (Lagrange.interpolate Finset.univ v r).coeff k =
      ∑ i, r i * (Lagrange.basis Finset.univ v i).coeff k := by
  rw [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul]

theorem hill_interpolation_coeff_time_derivative {m : ℕ} (v : Fin (m+1) → ℝ)
    (f g : ℝ → Fin (m+1) → ℝ)
    (h : ∀ i t, HasDerivAt (fun x => f x i) (g t i) t) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun x => (Lagrange.interpolate Finset.univ v (f x)).coeff k)
      ((Lagrange.interpolate Finset.univ v (g t)).coeff k) t := by
  simp only [hill_interpolation_coeff_formula]
  exact HasDerivAt.fun_sum (fun i _ => (h i t).mul_const _)

theorem hill_real_interpolation_nodes (m : ℕ) :
    Function.Injective (fun i : Fin (m+1) => (i.val : ℝ)) := by
  intro i j h
  apply Fin.ext
  change (i.val : ℝ) = (j.val : ℝ) at h
  exact_mod_cast h

theorem hill_polynomial_coeff_time_derivative {m : ℕ} (P G : ℝ → ℝ[X])
    (hP : ∀ t, (P t).natDegree ≤ m) (hG : ∀ t, (G t).natDegree ≤ m)
    (h : ∀ E t, HasDerivAt (fun x => (P x).eval E) ((G t).eval E) t)
    (k : ℕ) (t : ℝ) :
    HasDerivAt (fun x => (P x).coeff k) ((G t).coeff k) t := by
  let v : Fin (m+1) → ℝ := fun i => i.val
  have hv : Function.Injective v := hill_real_interpolation_nodes m
  have hh := hill_interpolation_coeff_time_derivative v
    (fun x i => (P x).eval (v i)) (fun x i => (G x).eval (v i))
    (fun i x => h (v i) x) k t
  have he : (fun x => (Lagrange.interpolate Finset.univ v (fun i => (P x).eval (v i))).coeff k) =
      (fun x => (P x).coeff k) := by
    funext x
    rw [← hill_interpolation_reproduces v hv (P x) (hP x)]
  rw [he, ← hill_interpolation_reproduces v hv (G t) (hG t)] at hh
  exact hh

theorem hill_monic_top_coeff {m : ℕ} (P : ℝ[X]) (hm : P.Monic)
    (hd : P.natDegree = m) : P.coeff m = 1 := by
  rw [← hd]
  exact hm

theorem hill_polynomial_monic_jet_top_zero {m : ℕ} (P G : ℝ → ℝ[X])
    (hP : ∀ t, (P t).Monic) (hd : ∀ t, (P t).natDegree = m)
    (hG : ∀ t, (G t).natDegree ≤ m)
    (h : ∀ E t, HasDerivAt (fun x => (P x).eval E) ((G t).eval E) t) (t : ℝ) :
    (G t).coeff m = 0 := by
  have hh := hill_polynomial_coeff_time_derivative P G (fun x => (hd x).le) hG h m t
  have he : (fun x => (P x).coeff m) = (fun _ : ℝ => (1:ℝ)) :=
    funext (fun x => hill_monic_top_coeff (P x) (hP x) (hd x))
  rw [he] at hh
  exact hh.unique (hasDerivAt_const (x:=t) (c:=(1:ℝ)))

theorem hill_polynomial_second_jet_top_zero {m : ℕ} (G J : ℝ → ℝ[X])
    (hG : ∀ t, (G t).natDegree ≤ m) (hJ : ∀ t, (J t).natDegree ≤ m)
    (hz : ∀ t, (G t).coeff m = 0)
    (h : ∀ E t, HasDerivAt (fun x => (G x).eval E) ((J t).eval E) t) (t : ℝ) :
    (J t).coeff m = 0 := by
  have hh := hill_polynomial_coeff_time_derivative G J hG hJ h m t
  have he : (fun x => (G x).coeff m) = (fun _ : ℝ => (0:ℝ)) := funext hz
  rw [he] at hh
  exact hh.unique (hasDerivAt_const (x:=t) (c:=(0:ℝ)))

theorem hill_product_top_coeff {m : ℕ} (P Q : ℝ[X])
    (hP : P.natDegree ≤ m) (hQ : Q.natDegree ≤ m) :
    (P*Q).coeff (2*m) = P.coeff m * Q.coeff m := by
  rw [show 2*m=m+m by omega]
  exact Polynomial.coeff_mul_add_eq_of_natDegree_le hP hQ

theorem hill_spectral_trace_coefficient {m : ℕ} (q : ℝ) (P G J : ℝ[X])
    (hP : P.natDegree ≤ m) (hG : G.natDegree ≤ m) (hJ : J.natDegree ≤ m)
    (hp : P.coeff m = 1) (hg : G.coeff m = 0) (hj : J.coeff m = 0) :
    (hillSpectralPolynomial q P G J).coeff (2*m) = (X*P^2).coeff (2*m)+q := by
  have hpp : (P^2).coeff (2*m)=1 := by
    rw [pow_two,hill_product_top_coeff P P hP hP,hp,mul_one]
  have hgg : (G^2).coeff (2*m)=0 := by
    rw [pow_two,hill_product_top_coeff G G hG hG,hg,mul_zero]
  have hpj := hill_product_top_coeff P J hP hJ
  rw [hp,hj,mul_zero] at hpj
  unfold hillSpectralPolynomial
  rw [add_mul, mul_assoc (C (1/2)) P J]
  simp only [Polynomial.coeff_sub,Polynomial.coeff_add,Polynomial.coeff_C_mul,hpp,hgg,hpj]
  ring

theorem hill_trace_recovery_from_invariant {m : ℕ} (q : ℝ → ℝ) (P G J : ℝ → ℝ[X])
    (R : ℝ[X]) (hP : ∀ t, (P t).Monic) (hd : ∀ t, (P t).natDegree = m)
    (hG : ∀ t, (G t).natDegree ≤ m) (hJ : ∀ t, (J t).natDegree ≤ m)
    (h1 : ∀ E t, HasDerivAt (fun x => (P x).eval E) ((G t).eval E) t)
    (h2 : ∀ E t, HasDerivAt (fun x => (G x).eval E) ((J t).eval E) t)
    (hi : ∀ t, hillSpectralPolynomial (q t) (P t) (G t) (J t)=R) (t : ℝ) :
    q t=R.coeff (2*m)-(X*(P t)^2).coeff (2*m) := by
  have hg := hill_polynomial_monic_jet_top_zero P G hP hd hG h1
  have hj := hill_polynomial_second_jet_top_zero G J hG hJ hg h2 t
  have hh := hill_spectral_trace_coefficient (q t) (P t) (G t) (J t) (hd t).le
    (hG t) (hJ t) (hill_monic_top_coeff (P t) (hP t) (hd t)) (hg t) hj
  rw [hi t] at hh
  linarith only [hh]

/-! S161–S170. Differentiate the trace formula using finite polynomial
interpolation, not an a priori derivative of q. -/

theorem hill_natDegree_product_bound {m n : ℕ} (P Q : ℝ[X])
    (hP : P.natDegree ≤ m) (hQ : Q.natDegree ≤ n) : (P*Q).natDegree ≤ m+n :=
  Polynomial.natDegree_mul_le_of_le hP hQ

theorem hill_X_square_polynomial_degree {m : ℕ} (P : ℝ[X])
    (hP : P.natDegree ≤ m) : (X*P^2).natDegree ≤ 2*m+1 := by
  rw [pow_two]
  have hh := hill_natDegree_product_bound P P hP hP
  have hx := hill_natDegree_product_bound (X:ℝ[X]) (P*P) (show (X:ℝ[X]).natDegree≤1 by simp) hh
  exact hx.trans (by omega)

theorem hill_X_square_jet_degree {m : ℕ} (P G : ℝ[X])
    (hP : P.natDegree ≤ m) (hG : G.natDegree ≤ m) :
    (C 2*X*(P*G)).natDegree ≤ 2*m+1 := by
  have hh := hill_natDegree_product_bound P G hP hG
  have hc := hill_natDegree_product_bound (C (2:ℝ)) (X:ℝ[X])
    (show (C (2:ℝ)).natDegree≤0 by simp) (show (X:ℝ[X]).natDegree≤1 by simp)
  have hx := hill_natDegree_product_bound (C 2*X) (P*G) hc hh
  exact hx.trans (by omega)

theorem hill_X_square_jet_eval (P G : ℝ → ℝ[X])
    (h : ∀ E t, HasDerivAt (fun x => (P x).eval E) ((G t).eval E) t) (E t : ℝ) :
    HasDerivAt (fun x => (X*(P x)^2).eval E) ((C 2*X*(P t*G t)).eval E) t := by
  simp only [Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_pow,Polynomial.eval_C]
  have hh := (h E t).pow 2
  apply (hh.const_mul E).congr_deriv
  ring

theorem hill_trace_recovery_hasDerivAt {m : ℕ} (q : ℝ → ℝ) (P G : ℝ → ℝ[X])
    (R : ℝ[X]) (hP : ∀ t, (P t).natDegree ≤ m) (hG : ∀ t, (G t).natDegree ≤ m)
    (h1 : ∀ E t, HasDerivAt (fun x => (P x).eval E) ((G t).eval E) t)
    (htr : ∀ t, q t=R.coeff (2*m)-(X*(P t)^2).coeff (2*m)) (t : ℝ) :
    HasDerivAt q (-((C 2*X*(P t*G t)).coeff (2*m))) t := by
  have hh := hill_polynomial_coeff_time_derivative
    (fun x => X*(P x)^2) (fun x => C 2*X*(P x*G x))
    (fun x => hill_X_square_polynomial_degree (P x) (hP x))
    (fun x => hill_X_square_jet_degree (P x) (G x) (hP x) (hG x))
    (hill_X_square_jet_eval P G h1) (2*m) t
  have hd := (hasDerivAt_const (x:=t) (c:=R.coeff (2*m))).sub hh
  have he : (fun x => R.coeff (2*m)-(X*(P x)^2).coeff (2*m))=q :=
    funext (fun x => (htr x).symm)
  change HasDerivAt (fun x => R.coeff (2*m)-(X*(P x)^2).coeff (2*m)) _ t at hd
  rw [he] at hd
  simpa only [zero_sub] using hd

/-! S171–S180. Identify the invariant on an actual positive energy interval.
No spectral polynomial or time differentiability is imposed as an axiom. -/

theorem hill_positive_factor_interval {H : ℝ → ℝ} (hH : Continuous H)
    {E : ℝ} (hE : 0<E) (hn : H E≠0) :
    ∃ a b : ℝ, 0<a ∧ a<b ∧ ∀ x∈Ioo a b, H x≠0 := by
  have hN : {x : ℝ | H x≠0} ∈ 𝓝 E :=
    hH.continuousAt (isOpen_ne.mem_nhds hn)
  obtain ⟨r,hr,hrb⟩ := Metric.mem_nhds_iff.mp hN
  let d := min (E/2) (r/2)
  have hd : 0<d := lt_min (by linarith) (by linarith)
  have hdE : d≤E/2 := min_le_left _ _
  have hdr : d≤r/2 := min_le_right _ _
  refine ⟨E-d,E+d,by linarith,by linarith,?_⟩
  intro x hx
  apply hrb
  rw [Metric.mem_ball,Real.dist_eq]
  apply abs_lt.mpr
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

theorem hill_interval_interpolation_nodes (m : ℕ) {a b : ℝ} (hab : a<b) :
    ∃ v : Fin (m+1) → ℝ, Function.Injective v ∧ ∀ i, v i∈Ioo a b := by
  let v : Fin (m+1) → ℝ := fun i => a+(b-a)*((i.val:ℝ)+1)/((m:ℝ)+2)
  have hd : 0<(m:ℝ)+2 := by positivity
  have hba : 0<b-a := sub_pos.mpr hab
  refine ⟨v,?_,?_⟩
  · intro i j he
    change a+(b-a)*((i.val:ℝ)+1)/((m:ℝ)+2)=a+(b-a)*((j.val:ℝ)+1)/((m:ℝ)+2) at he
    have hmul : (b-a)*((i.val:ℝ)+1)=(b-a)*((j.val:ℝ)+1) := by
      have hh : (b-a)*((i.val:ℝ)+1)/((m:ℝ)+2)=(b-a)*((j.val:ℝ)+1)/((m:ℝ)+2) := by linarith only [he]
      have hh' := congrArg (fun x : ℝ => x*((m:ℝ)+2)) hh
      simpa only [div_mul_cancel₀ _ hd.ne'] using hh'
    have hh : (i.val:ℝ)=(j.val:ℝ) := by
      have hk := mul_left_cancel₀ hba.ne' hmul
      linarith only [hk]
    apply Fin.ext
    exact_mod_cast hh
  · intro i
    have hi : (i.val:ℝ)<(m:ℝ)+1 := by exact_mod_cast i.isLt
    have hi0 : 0≤(i.val:ℝ) := by positivity
    constructor
    · change a<a+(b-a)*((i.val:ℝ)+1)/((m:ℝ)+2)
      have hh := div_pos (mul_pos hba (show 0<(i.val:ℝ)+1 by linarith)) hd
      linarith only [hh]
    · change a+(b-a)*((i.val:ℝ)+1)/((m:ℝ)+2)<b
      have hh : (b-a)*((i.val:ℝ)+1)<(b-a)*((m:ℝ)+2) :=
        mul_lt_mul_of_pos_left (by linarith only [hi]) hba
      have hk : (b-a)*((i.val:ℝ)+1)/((m:ℝ)+2)<b-a := (div_lt_iff₀ hd).2 hh
      linarith only [hk]

theorem hill_actual_reduced_spectral_identity {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (A : Finset ℝ) (H : ℝ → ℝ) (P G J : ℝ → ℝ[X])
    (S : Set ℝ) (hS : S.Infinite) (hpos : ∀ E∈S, 0<E) (hn : ∀ E∈S, H E≠0)
    (hD : ∀ E : ℝ, 0<E → 1-(hillEnergyTrace q L hL hq hp E/2)^2=(hillEndpointPolynomial A).eval E*(H E)^2)
    (hP : ∀ E t, hillMovingQuadratic (hillEnergyFrame q L hL hq hp E) L t=H E*(P t).eval E)
    (h1 : ∀ E t, HasDerivAt (fun x => (P x).eval E) ((G t).eval E) t)
    (h2 : ∀ E t, HasDerivAt (fun x => (G x).eval E) ((J t).eval E) t) (t : ℝ) :
    hillSpectralPolynomial (q t) (P t) (G t) (J t)=hillEndpointPolynomial A := by
  apply sub_eq_zero.mp
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply hS.mono
  intro E hE
  let F := hillEnergyFrame q L hL hq hp E
  have hg (x : ℝ) : hillMovingQuadraticD F L x=H E*(G x).eval E :=
    hill_time_factor_derivative (H E) (hP E) (hill_moving_quadratic_first_two_jets F (L:=L) x).1 (h1 E x)
  have hj (x : ℝ) : hillMovingQuadraticDD F L x=H E*(J x).eval E :=
    hill_time_factor_derivative (H E) hg (hill_moving_quadratic_first_two_jets F (L:=L) x).2 (h2 E x)
  have hi := hill_reduced_dirichlet_invariant F (L:=L) t (H E) ((P t).eval E)
    ((G t).eval E) ((J t).eval E) (hn E hE) (hP E t) (hg t) (hj t)
  have he : spectralDelta (F.y L) (F.r L)=1-(hillEnergyTrace q L hL hq hp E/2)^2 := by
    unfold spectralDelta hillEnergyTrace
    dsimp [F]
  rw [he,hD E (hpos E hE)] at hi
  have hh : (E+q t)*((P t).eval E)^2+(P t).eval E*(J t).eval E/2-((G t).eval E)^2/4=
      (hillEndpointPolynomial A).eval E := by
    have hh := (eq_div_iff (pow_ne_zero 2 (hn E hE))).mp hi
    exact mul_right_cancel₀ (pow_ne_zero 2 (hn E hE)) hh
  change (hillSpectralPolynomial (q t) (P t) (G t) (J t)-hillEndpointPolynomial A).eval E=0
  rw [Polynomial.eval_sub,hill_spectral_polynomial_eval,hh,sub_self]

/-! S181. The complete forward theorem from the spectral half-line.
The third jet and stationary polynomial equation are conclusions. -/

theorem hill_gapless_automatic_stationary {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hb : Ici (0:ℝ) ⊆ hillRealSpectrum hq) :
    ∃ (A : Finset ℝ) (m : ℕ) (P G J K : ℝ → ℝ[X]) (dq : ℝ → ℝ),
      (∀ E, E∈A ↔ HillSimpleEdge hL hq hp E) ∧
      A.card=2*m+1 ∧ (∀ t, (P t).Monic ∧ (P t).natDegree=m) ∧
      (∀ t, HasDerivAt q (dq t) t) ∧
      (∀ t, (G t).natDegree ≤ m ∧ (J t).natDegree ≤ m ∧ (K t).natDegree ≤ m) ∧
      (∀ E t, HasDerivAt (fun x => (P x).eval E) ((G t).eval E) t) ∧
      (∀ E t, HasDerivAt (fun x => (G x).eval E) ((J t).eval E) t) ∧
      (∀ E t, HasDerivAt (fun x => (J x).eval E) ((K t).eval E) t) ∧
      (∀ t, hillSpectralPolynomial (q t) (P t) (G t) (J t)=hillEndpointPolynomial A) ∧
      (∀ t, q t=(hillEndpointPolynomial A).coeff (2*m)-(X*(P t)^2).coeff (2*m)) ∧
      ∀ t, K t+C 4*(X+C (q t))*G t+C (2*dq t)*P t=0 := by
  obtain ⟨A,hA,B,H,hH,hcard,hB,hD,hP⟩ := hill_gapless_global_real_factor hL hq hp hb
  let m := (B 0).card
  let P : ℝ → ℝ[X] := fun t => hillEndpointPolynomial (B t)
  have hmon (t : ℝ) : (P t).Monic := hill_endpoint_polynomial_monic _
  have hd (t : ℝ) : (P t).natDegree=m := by
    change (hillEndpointPolynomial (B t)).natDegree=(B 0).card
    rw [hill_real_endpoint_polynomial_natDegree]
    exact hill_moving_divisor_card_constant A B hcard t 0
  obtain ⟨n,hn⟩ := hill_real_contour_uniform_dirichlet_positive hL hq hp
  let E := hillRealContourEnergy L n
  have hE : 0<E := hill_real_contour_energy_pos L hL n
  have hne : H E≠0 := by
    intro hz
    have hh := hP E 0
    rw [hz,zero_mul, ← hill_moving_dirichlet_quadratic _ hp] at hh
    exact (ne_of_gt (hn 0)) hh
  obtain ⟨a,b,ha,hab,hint⟩ := hill_positive_factor_interval hH hE hne
  obtain ⟨v,hv,hvI⟩ := hill_interval_interpolation_nodes m hab
  have hvH (i : Fin (m+1)) : H (v i)≠0 := hint _ (hvI i)
  obtain ⟨G,J,hG,hJ,h1,h2⟩ := hill_reduced_polynomial_first_two_jets hL hq hp H P
    (fun t => (hd t).le) hP v hv hvH
  have hS : (Ioo a b).Infinite := by
    let : Infinite ↥(Ioo a b) := Set.Ioo.infinite hab
    exact Set.infinite_coe_iff.mp inferInstance
  have hpos (x : ℝ) (hx : x∈Ioo a b) : 0<x := ha.trans hx.1
  have hi := hill_actual_reduced_spectral_identity hL hq hp A H P G J (Ioo a b) hS hpos hint hD hP h1 h2
  have htr := hill_trace_recovery_from_invariant q P G J (hillEndpointPolynomial A) hmon hd hG hJ h1 h2 hi
  let dq : ℝ → ℝ := fun t => -((C 2*X*(P t*G t)).coeff (2*m))
  have hqd : ∀ t, HasDerivAt q (dq t) t :=
    hill_trace_recovery_hasDerivAt q P G (hillEndpointPolynomial A) (fun t => (hd t).le) hG h1 htr
  obtain ⟨K,hK,h3⟩ := hill_reduced_polynomial_third_jet hL hq hp hqd H P G J hJ hP h1 h2 v hv hvH
  have hstat := hill_reduced_dirichlet_stationary hL hq hp hqd H P G J K (Ioo a b) hS hint hP h1 h2 h3
  exact ⟨A,m,P,G,J,K,dq,hA,hcard 0,fun t => ⟨hmon t,hd t⟩,hqd,
    fun t => ⟨hG t,hJ t,hK t⟩,h1,h2,h3,hi,htr,hstat⟩

end SAP

#print axioms SAP.hill_interpolation_coeff_formula
#print axioms SAP.hill_interpolation_coeff_time_derivative
#print axioms SAP.hill_real_interpolation_nodes
#print axioms SAP.hill_polynomial_coeff_time_derivative
#print axioms SAP.hill_monic_top_coeff
#print axioms SAP.hill_polynomial_monic_jet_top_zero
#print axioms SAP.hill_polynomial_second_jet_top_zero
#print axioms SAP.hill_product_top_coeff
#print axioms SAP.hill_spectral_trace_coefficient
#print axioms SAP.hill_trace_recovery_from_invariant
#print axioms SAP.hill_natDegree_product_bound
#print axioms SAP.hill_X_square_polynomial_degree
#print axioms SAP.hill_X_square_jet_degree
#print axioms SAP.hill_X_square_jet_eval
#print axioms SAP.hill_trace_recovery_hasDerivAt
#print axioms SAP.hill_positive_factor_interval
#print axioms SAP.hill_interval_interpolation_nodes
#print axioms SAP.hill_actual_reduced_spectral_identity
#print axioms SAP.hill_gapless_automatic_stationary

namespace SAP
open Polynomial

/-! S182–S190: arbitrary finite differentiability, with no a priori
regularity of the potential beyond continuity. All interpolation is on
fixed, distinct real nodes; no differentiability of roots is needed. -/

def HillSmooth (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) f

theorem hill_smooth_iff_all (f : ℝ → ℝ) :
    HillSmooth f ↔ ∀ n : ℕ, ContDiff ℝ (↑n) f :=
  contDiff_infty

theorem hill_contDiff_next_of_jet {n : ℕ} {f g : ℝ → ℝ}
    (h : ∀ t, HasDerivAt f (g t) t) (hg : ContDiff ℝ (↑n) g) :
    ContDiff ℝ (↑(n+1)) f := by
  have he : deriv f = g := funext (fun t => (h t).deriv)
  have hh : ContDiff ℝ ((↑n : WithTop ENat)+1) f :=
    contDiff_succ_iff_deriv.mpr ⟨fun t => (h t).differentiableAt,
      by simp, by rw [he]; exact hg⟩
  simpa only [Nat.cast_succ] using hh

theorem hill_contDiff_interpolation_coeff {n m : ℕ} (P : ℝ → ℝ[X])
    (hd : ∀ t, (P t).natDegree ≤ m)
    (h : ∀ E : ℝ, ContDiff ℝ (↑n) (fun t => (P t).eval E)) (k : ℕ) :
    ContDiff ℝ (↑n) (fun t => (P t).coeff k) := by
  let v : Fin (m+1) → ℝ := fun i => i.val
  have hv : Function.Injective v := hill_real_interpolation_nodes m
  have he : (fun t => (P t).coeff k) =
      (fun t => ∑ i : Fin (m+1), (P t).eval (v i) *
        (Lagrange.basis Finset.univ v i).coeff k) := by
    funext t
    exact (congrArg (fun p : ℝ[X] => p.coeff k)
      (hill_interpolation_reproduces v hv (P t) (hd t))).trans
      (hill_interpolation_coeff_formula v _ k)
  rw [he]
  exact ContDiff.sum (fun i _ => (h (v i)).mul contDiff_const)

theorem hill_contDiff_trace_recovery {n m : ℕ} {q : ℝ → ℝ}
    (P : ℝ → ℝ[X]) (R : ℝ[X]) (hd : ∀ t, (P t).natDegree ≤ m)
    (h : ∀ E : ℝ, ContDiff ℝ (↑n) (fun t => (P t).eval E))
    (htr : ∀ t, q t=R.coeff (2*m)-(X*(P t)^2).coeff (2*m)) :
    ContDiff ℝ (↑n) q := by
  have hs : ∀ E : ℝ, ContDiff ℝ (↑n) (fun t => (X*(P t)^2).eval E) := by
    intro E
    simp only [Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_pow]
    exact contDiff_const.mul ((h E).pow 2)
  have hc := hill_contDiff_interpolation_coeff (fun t => X*(P t)^2)
    (fun t => hill_X_square_polynomial_degree (P t) (hd t)) hs (2*m)
  have he : q = (fun t => R.coeff (2*m)-(X*(P t)^2).coeff (2*m)) := funext htr
  rw [he]
  exact contDiff_const.sub hc

theorem hill_trace_derivative_formula {m : ℕ} {q dq : ℝ → ℝ}
    (P G : ℝ → ℝ[X]) (R : ℝ[X])
    (hP : ∀ t, (P t).natDegree ≤ m) (hG : ∀ t, (G t).natDegree ≤ m)
    (h1 : ∀ E t, HasDerivAt (fun x => (P x).eval E) ((G t).eval E) t)
    (htr : ∀ t, q t=R.coeff (2*m)-(X*(P t)^2).coeff (2*m))
    (hqd : ∀ t, HasDerivAt q (dq t) t) (t : ℝ) :
    dq t = -((C 2*X*(P t*G t)).coeff (2*m)) :=
  (hqd t).unique (hill_trace_recovery_hasDerivAt q P G R hP hG h1 htr t)

theorem hill_contDiff_trace_derivative {n m : ℕ} {q dq : ℝ → ℝ}
    (P G : ℝ → ℝ[X]) (R : ℝ[X])
    (hP : ∀ t, (P t).natDegree ≤ m) (hG : ∀ t, (G t).natDegree ≤ m)
    (h1 : ∀ E t, HasDerivAt (fun x => (P x).eval E) ((G t).eval E) t)
    (htr : ∀ t, q t=R.coeff (2*m)-(X*(P t)^2).coeff (2*m))
    (hqd : ∀ t, HasDerivAt q (dq t) t)
    (hp : ∀ E : ℝ, ContDiff ℝ (↑n) (fun t => (P t).eval E))
    (hg : ∀ E : ℝ, ContDiff ℝ (↑n) (fun t => (G t).eval E)) :
    ContDiff ℝ (↑n) dq := by
  have hs : ∀ E : ℝ, ContDiff ℝ (↑n) (fun t => (C 2*X*(P t*G t)).eval E) := by
    intro E
    simp only [Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
    exact contDiff_const.mul ((hp E).mul (hg E))
  have hc := hill_contDiff_interpolation_coeff (fun t => C 2*X*(P t*G t))
    (fun t => hill_X_square_jet_degree (P t) (G t) (hP t) (hG t)) hs (2*m)
  have he : dq = (fun t => -((C 2*X*(P t*G t)).coeff (2*m))) :=
    funext (hill_trace_derivative_formula P G R hP hG h1 htr hqd)
  rw [he]
  exact hc.neg

theorem hill_stationary_eval_rhs {q dq : ℝ → ℝ} {P G K : ℝ → ℝ[X]}
    (h : ∀ t, K t+C 4*(X+C (q t))*G t+C (2*dq t)*P t=0) (E t : ℝ) :
    (K t).eval E = -(4*(E+q t)*(G t).eval E+2*dq t*(P t).eval E) := by
  have hh := congrArg (fun p : ℝ[X] => p.eval E) (h t)
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
    Polynomial.eval_C,Polynomial.eval_zero] at hh
  linarith only [hh]

theorem hill_contDiff_stationary_rhs {n : ℕ} {q dq : ℝ → ℝ} {P G K : ℝ → ℝ[X]}
    (h : ∀ t, K t+C 4*(X+C (q t))*G t+C (2*dq t)*P t=0)
    (hq : ContDiff ℝ (↑n) q) (hdq : ContDiff ℝ (↑n) dq)
    (hp : ∀ E : ℝ, ContDiff ℝ (↑n) (fun t => (P t).eval E))
    (hg : ∀ E : ℝ, ContDiff ℝ (↑n) (fun t => (G t).eval E)) (E : ℝ) :
    ContDiff ℝ (↑n) (fun t => (K t).eval E) := by
  have he := funext (hill_stationary_eval_rhs h E)
  rw [he]
  exact (((contDiff_const.mul (contDiff_const.add hq)).mul (hg E)).add
    ((contDiff_const.mul hdq).mul (hp E))).neg

theorem hill_stationary_regular_bootstrap {m : ℕ} {q dq : ℝ → ℝ}
    (P G J K : ℝ → ℝ[X]) (R : ℝ[X])
    (hP : ∀ t, (P t).natDegree ≤ m) (hG : ∀ t, (G t).natDegree ≤ m)
    (hqd : ∀ t, HasDerivAt q (dq t) t)
    (h1 : ∀ E t, HasDerivAt (fun x => (P x).eval E) ((G t).eval E) t)
    (h2 : ∀ E t, HasDerivAt (fun x => (G x).eval E) ((J t).eval E) t)
    (h3 : ∀ E t, HasDerivAt (fun x => (J x).eval E) ((K t).eval E) t)
    (htr : ∀ t, q t=R.coeff (2*m)-(X*(P t)^2).coeff (2*m))
    (hs : ∀ t, K t+C 4*(X+C (q t))*G t+C (2*dq t)*P t=0) :
    ∀ n : ℕ, (∀ E : ℝ, ContDiff ℝ (↑n) (fun t => (P t).eval E)) ∧
      (∀ E : ℝ, ContDiff ℝ (↑n) (fun t => (G t).eval E)) ∧
      (∀ E : ℝ, ContDiff ℝ (↑n) (fun t => (J t).eval E)) := by
  intro n
  induction n with
  | zero =>
    exact ⟨fun E => contDiff_zero.mpr (continuous_iff_continuousAt.mpr
      (fun t => (h1 E t).continuousAt)),
      fun E => contDiff_zero.mpr (continuous_iff_continuousAt.mpr
      (fun t => (h2 E t).continuousAt)),
      fun E => contDiff_zero.mpr (continuous_iff_continuousAt.mpr
      (fun t => (h3 E t).continuousAt))⟩
  | succ n ih =>
    obtain ⟨hp,hg,hj⟩ := ih
    have hq := hill_contDiff_trace_recovery P R hP hp htr
    have hdq := hill_contDiff_trace_derivative P G R hP hG h1 htr hqd hp hg
    have hk := hill_contDiff_stationary_rhs hs hq hdq hp hg
    exact ⟨fun E => hill_contDiff_next_of_jet (h1 E) (hg E),
      fun E => hill_contDiff_next_of_jet (h2 E) (hj E),
      fun E => hill_contDiff_next_of_jet (h3 E) (hk E)⟩

theorem hill_stationary_smooth_all {m : ℕ} {q dq : ℝ → ℝ}
    (P G J K : ℝ → ℝ[X]) (R : ℝ[X])
    (hP : ∀ t, (P t).natDegree ≤ m) (hG : ∀ t, (G t).natDegree ≤ m)
    (hqd : ∀ t, HasDerivAt q (dq t) t)
    (h1 : ∀ E t, HasDerivAt (fun x => (P x).eval E) ((G t).eval E) t)
    (h2 : ∀ E t, HasDerivAt (fun x => (G x).eval E) ((J t).eval E) t)
    (h3 : ∀ E t, HasDerivAt (fun x => (J x).eval E) ((K t).eval E) t)
    (htr : ∀ t, q t=R.coeff (2*m)-(X*(P t)^2).coeff (2*m))
    (hs : ∀ t, K t+C 4*(X+C (q t))*G t+C (2*dq t)*P t=0) :
    HillSmooth q ∧ HillSmooth dq ∧
      (∀ E : ℝ, HillSmooth (fun t => (P t).eval E)) ∧
      (∀ E : ℝ, HillSmooth (fun t => (G t).eval E)) ∧
      (∀ E : ℝ, HillSmooth (fun t => (J t).eval E)) ∧
      (∀ E : ℝ, HillSmooth (fun t => (K t).eval E)) := by
  have hh := hill_stationary_regular_bootstrap P G J K R hP hG hqd h1 h2 h3 htr hs
  have hq (n : ℕ) := hill_contDiff_trace_recovery P R hP (hh n).1 htr
  have hdq (n : ℕ) := hill_contDiff_trace_derivative P G R hP hG h1 htr hqd (hh n).1 (hh n).2.1
  exact ⟨(hill_smooth_iff_all q).mpr hq, (hill_smooth_iff_all dq).mpr hdq,
    fun E => (hill_smooth_iff_all _).mpr (fun n => (hh n).1 E),
    fun E => (hill_smooth_iff_all _).mpr (fun n => (hh n).2.1 E),
    fun E => (hill_smooth_iff_all _).mpr (fun n => (hh n).2.2 E),
    fun E => (hill_smooth_iff_all _).mpr (fun n =>
      hill_contDiff_stationary_rhs hs (hq n) (hdq n) (hh n).1 (hh n).2.1 E)⟩

theorem hill_smooth_polynomial_coeff {m : ℕ} (P : ℝ → ℝ[X])
    (hd : ∀ t, (P t).natDegree ≤ m)
    (h : ∀ E : ℝ, HillSmooth (fun t => (P t).eval E)) (k : ℕ) :
    HillSmooth (fun t => (P t).coeff k) := by
  apply (hill_smooth_iff_all _).mpr
  intro n
  exact hill_contDiff_interpolation_coeff P hd (fun E => (hill_smooth_iff_all _).mp (h E) n) k

theorem hill_gapless_automatic_smooth {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hb : Ici (0:ℝ) ⊆ hillRealSpectrum hq) : HillSmooth q := by
  obtain ⟨A,m,P,G,J,K,dq,_,_,hm,hqd,hd,h1,h2,h3,_,htr,hs⟩ :=
    hill_gapless_automatic_stationary hL hq hp hb
  exact (hill_stationary_smooth_all P G J K (hillEndpointPolynomial A)
    (fun t => (hm t).2.le) (fun t => (hd t).1) hqd h1 h2 h3 htr hs).1

/-! S191–S205. Actual differential expressions acting on smooth real
functions. No unbounded-operator domain assertion is made in this block. -/

theorem hill_smooth_deriv {f : ℝ → ℝ} (hf : HillSmooth f) : HillSmooth (deriv f) :=
  (contDiff_infty_iff_deriv.mp hf).2

theorem hill_smooth_hasDerivAt {f : ℝ → ℝ} (hf : HillSmooth f) (t : ℝ) :
    HasDerivAt f (deriv f t) t :=
  ((contDiff_infty_iff_deriv.mp hf).1 t).hasDerivAt

theorem hill_smooth_const (c : ℝ) : HillSmooth (fun _ : ℝ => c) := contDiff_const

theorem hill_smooth_add {f g : ℝ → ℝ} (hf : HillSmooth f) (hg : HillSmooth g) :
    HillSmooth (fun t => f t+g t) := hf.add hg

theorem hill_smooth_sub {f g : ℝ → ℝ} (hf : HillSmooth f) (hg : HillSmooth g) :
    HillSmooth (fun t => f t-g t) := hf.sub hg

theorem hill_smooth_mul {f g : ℝ → ℝ} (hf : HillSmooth f) (hg : HillSmooth g) :
    HillSmooth (fun t => f t*g t) := hf.mul hg

theorem hill_smooth_neg {f : ℝ → ℝ} (hf : HillSmooth f) :
    HillSmooth (fun t => -f t) := hf.neg

theorem hill_smooth_half {f : ℝ → ℝ} (hf : HillSmooth f) :
    HillSmooth (fun t => f t/2) := hf.div_const 2

theorem hill_smooth_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, HillSmooth (f i)) : HillSmooth (fun t => ∑ i ∈ s, f i t) :=
  ContDiff.sum hf

noncomputable def hillLaxL (q u : ℝ → ℝ) : ℝ → ℝ :=
  fun t => -deriv (deriv u) t-q t*u t

noncomputable def hillLaxB (f u : ℝ → ℝ) : ℝ → ℝ :=
  fun t => f t*deriv u t-deriv f t*u t/2

noncomputable def hillLaxPower (q : ℝ → ℝ) : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, u => u
  | n+1, u => hillLaxL q (hillLaxPower q n u)

noncomputable def hillLaxA (m : ℕ) (q : ℝ → ℝ) (P : ℝ → ℝ[X]) (u : ℝ → ℝ) : ℝ → ℝ :=
  fun t => ∑ j ∈ Finset.range (m+1),
    hillLaxB (fun x => (P x).coeff j) (hillLaxPower q j u) t

theorem hill_lax_L_smooth {q u : ℝ → ℝ} (hq : HillSmooth q) (hu : HillSmooth u) :
    HillSmooth (hillLaxL q u) :=
  hill_smooth_sub (hill_smooth_neg (hill_smooth_deriv (hill_smooth_deriv hu))) (hill_smooth_mul hq hu)

theorem hill_lax_B_smooth {f u : ℝ → ℝ} (hf : HillSmooth f) (hu : HillSmooth u) :
    HillSmooth (hillLaxB f u) :=
  hill_smooth_sub (hill_smooth_mul hf (hill_smooth_deriv hu))
    (hill_smooth_half (hill_smooth_mul (hill_smooth_deriv hf) hu))

theorem hill_lax_power_smooth {q u : ℝ → ℝ} (hq : HillSmooth q) (hu : HillSmooth u) (j : ℕ) :
    HillSmooth (hillLaxPower q j u) := by
  induction j with
  | zero => exact hu
  | succ j ih => exact hill_lax_L_smooth hq ih

theorem hill_lax_A_smooth {m : ℕ} {q u : ℝ → ℝ} (P : ℝ → ℝ[X])
    (hq : HillSmooth q) (hu : HillSmooth u)
    (hf : ∀ j : ℕ, HillSmooth (fun t => (P t).coeff j)) :
    HillSmooth (hillLaxA m q P u) :=
  hill_smooth_sum _ _ (fun j _ => hill_lax_B_smooth (hf j) (hill_lax_power_smooth hq hu j))

theorem hill_lax_power_shift (q u : ℝ → ℝ) (j : ℕ) :
    hillLaxPower q j (hillLaxL q u)=hillLaxPower q (j+1) u := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change hillLaxL q (hillLaxPower q j (hillLaxL q u))=
      hillLaxL q (hillLaxPower q (j+1) u)
    rw [ih]

theorem hill_smooth_sum_derivative {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, HillSmooth (f i)) :
    deriv (fun t => ∑ i ∈ s, f i t) = (fun t => ∑ i ∈ s, deriv (f i) t) := by
  funext t
  exact (HasDerivAt.fun_sum (fun i hi => hill_smooth_hasDerivAt (hf i hi) t)).deriv

theorem hill_lax_L_sum {ι : Type*} (q : ℝ → ℝ) (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, HillSmooth (f i)) :
    hillLaxL q (fun t => ∑ i ∈ s, f i t) = (fun t => ∑ i ∈ s, hillLaxL q (f i) t) := by
  unfold hillLaxL
  rw [hill_smooth_sum_derivative s f hf,
    hill_smooth_sum_derivative s (fun i => deriv (f i)) (fun i hi => hill_smooth_deriv (hf i hi))]
  funext t
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]

/-! S206–S215. Leibniz calculation of the commutator, with actual
one-dimensional derivatives and explicit coefficient jets. -/

theorem hill_lax_B_derivative {f u : ℝ → ℝ} (hf : HillSmooth f) (hu : HillSmooth u) :
    deriv (hillLaxB f u) = (fun t => f t*deriv (deriv u) t+
      deriv f t*deriv u t/2-deriv (deriv f) t*u t/2) := by
  funext t
  have h := ((hill_smooth_hasDerivAt hf t).mul
    (hill_smooth_hasDerivAt (hill_smooth_deriv hu) t)).sub
    (((hill_smooth_hasDerivAt (hill_smooth_deriv hf) t).mul
      (hill_smooth_hasDerivAt hu t)).div_const 2)
  change HasDerivAt (hillLaxB f u) _ t at h
  rw [h.deriv]
  ring

theorem hill_lax_B_second_derivative {f u : ℝ → ℝ} (hf : HillSmooth f) (hu : HillSmooth u) (t : ℝ) :
    deriv (deriv (hillLaxB f u)) t =
      f t*deriv (deriv (deriv u)) t+3/2*deriv f t*deriv (deriv u) t-
        deriv (deriv (deriv f)) t*u t/2 := by
  rw [hill_lax_B_derivative hf hu]
  have h := (((hill_smooth_hasDerivAt hf t).mul
    (hill_smooth_hasDerivAt (hill_smooth_deriv (hill_smooth_deriv hu)) t)).add
    (((hill_smooth_hasDerivAt (hill_smooth_deriv hf) t).mul
      (hill_smooth_hasDerivAt (hill_smooth_deriv hu) t)).div_const 2)).sub
    (((hill_smooth_hasDerivAt (hill_smooth_deriv (hill_smooth_deriv hf)) t).mul
      (hill_smooth_hasDerivAt hu t)).div_const 2)
  change HasDerivAt (fun x => f x*deriv (deriv u) x+
    deriv f x*deriv u x/2-deriv (deriv f) x*u x/2) _ t at h
  rw [h.deriv]
  ring

theorem hill_lax_L_derivative {q u : ℝ → ℝ} (hq : HillSmooth q) (hu : HillSmooth u) (t : ℝ) :
    deriv (hillLaxL q u) t = -deriv (deriv (deriv u)) t-deriv q t*u t-q t*deriv u t := by
  have h := (hill_smooth_hasDerivAt (hill_smooth_deriv (hill_smooth_deriv hu)) t).neg.sub
    ((hill_smooth_hasDerivAt hq t).mul (hill_smooth_hasDerivAt hu t))
  change HasDerivAt (hillLaxL q u) _ t at h
  rw [h.deriv]
  ring

theorem hill_lax_local_commutator {q f u : ℝ → ℝ}
    (hq : HillSmooth q) (hf : HillSmooth f) (hu : HillSmooth u) (t : ℝ) :
    hillLaxL q (hillLaxB f u) t-hillLaxB f (hillLaxL q u) t =
      2*deriv f t*hillLaxL q u t+
      (deriv (deriv (deriv f)) t/2+2*q t*deriv f t+deriv q t*f t)*u t := by
  change -deriv (deriv (hillLaxB f u)) t-q t*hillLaxB f u t-
    (f t*deriv (hillLaxL q u) t-deriv f t*hillLaxL q u t/2)=_
  rw [hill_lax_B_second_derivative hf hu, hill_lax_L_derivative hq hu]
  unfold hillLaxB hillLaxL
  ring

theorem hill_lax_coefficient_jets {m : ℕ} (P G J K : ℝ → ℝ[X])
    (hP : ∀ t, (P t).natDegree ≤ m) (hG : ∀ t, (G t).natDegree ≤ m)
    (hJ : ∀ t, (J t).natDegree ≤ m) (hK : ∀ t, (K t).natDegree ≤ m)
    (h1 : ∀ E t, HasDerivAt (fun x => (P x).eval E) ((G t).eval E) t)
    (h2 : ∀ E t, HasDerivAt (fun x => (G x).eval E) ((J t).eval E) t)
    (h3 : ∀ E t, HasDerivAt (fun x => (J x).eval E) ((K t).eval E) t) (j : ℕ) :
    deriv (fun t => (P t).coeff j) = (fun t => (G t).coeff j) ∧
    deriv (deriv (fun t => (P t).coeff j)) = (fun t => (J t).coeff j) ∧
    deriv (deriv (deriv (fun t => (P t).coeff j))) = (fun t => (K t).coeff j) := by
  have e1 := funext (fun t => (hill_polynomial_coeff_time_derivative P G hP hG h1 j t).deriv)
  have e2 := funext (fun t => (hill_polynomial_coeff_time_derivative G J hG hJ h2 j t).deriv)
  have e3 := funext (fun t => (hill_polynomial_coeff_time_derivative J K hJ hK h3 j t).deriv)
  exact ⟨e1, by rw [e1,e2], by rw [e1,e2,e3]⟩

theorem hill_lax_local_coeff_commutator {q dq : ℝ → ℝ} {P G K : ℝ → ℝ[X]}
    {u : ℝ → ℝ} (hq : HillSmooth q) (hu : HillSmooth u)
    (hf : ∀ j : ℕ, HillSmooth (fun t => (P t).coeff j))
    (hqd : ∀ t, HasDerivAt q (dq t) t)
    (hjet : ∀ j : ℕ, deriv (fun t => (P t).coeff j) = (fun t => (G t).coeff j) ∧
      deriv (deriv (deriv (fun t => (P t).coeff j))) = (fun t => (K t).coeff j))
    (j : ℕ) (t : ℝ) :
    hillLaxL q (hillLaxB (fun x => (P x).coeff j) u) t-
      hillLaxB (fun x => (P x).coeff j) (hillLaxL q u) t =
      2*(G t).coeff j*hillLaxL q u t+
      ((K t).coeff j/2+2*q t*(G t).coeff j+dq t*(P t).coeff j)*u t := by
  rw [hill_lax_local_commutator hq (hf j) hu, (hjet j).2, (hjet j).1, (hqd t).deriv]

theorem hill_lax_telescoping (a b w : ℕ → ℝ) (m : ℕ)
    (h0 : b 0=0) (hs : ∀ j, b (j+1) = -a j) :
    (∑ j ∈ Finset.range (m+1), (a j*w (j+1)+b j*w j)) = a m*w (m+1) := by
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    rw [Finset.sum_range_succ,ih,hs m]
    ring

theorem hill_lax_stationary_coefficient_zero (q dq : ℝ) (P G K : ℝ[X])
    (hs : K+C 4*(X+C q)*G+C (2*dq)*P=0) :
    K.coeff 0/2+2*q*G.coeff 0+dq*P.coeff 0=0 := by
  linarith only [hill_kdv_polynomial_coeff_zero q dq P G K hs]

theorem hill_lax_stationary_coefficient_succ (q dq : ℝ) (P G K : ℝ[X])
    (hs : K+C 4*(X+C q)*G+C (2*dq)*P=0) (j : ℕ) :
    K.coeff (j+1)/2+2*q*G.coeff (j+1)+dq*P.coeff (j+1)= -(2*G.coeff j) := by
  linarith only [hill_kdv_polynomial_coeff_succ q dq P G K hs j]

/-! S216. General commutation on smooth functions, not merely on solutions
of a fixed eigenvalue equation. All genera, including zero. -/

theorem hill_lax_commutation_all_degrees {m : ℕ} {q dq : ℝ → ℝ}
    (P G J K : ℝ → ℝ[X]) (hq : HillSmooth q)
    (hf : ∀ j : ℕ, HillSmooth (fun t => (P t).coeff j))
    (hmon : ∀ t, (P t).Monic) (hd : ∀ t, (P t).natDegree=m)
    (hG : ∀ t, (G t).natDegree ≤ m) (hJ : ∀ t, (J t).natDegree ≤ m)
    (hK : ∀ t, (K t).natDegree ≤ m)
    (hqd : ∀ t, HasDerivAt q (dq t) t)
    (h1 : ∀ E t, HasDerivAt (fun x => (P x).eval E) ((G t).eval E) t)
    (h2 : ∀ E t, HasDerivAt (fun x => (G x).eval E) ((J t).eval E) t)
    (h3 : ∀ E t, HasDerivAt (fun x => (J x).eval E) ((K t).eval E) t)
    (hs : ∀ t, K t+C 4*(X+C (q t))*G t+C (2*dq t)*P t=0)
    (u : ℝ → ℝ) (hu : HillSmooth u) :
    hillLaxL q (hillLaxA m q P u)=hillLaxA m q P (hillLaxL q u) := by
  have hj (j : ℕ) := hill_lax_coefficient_jets P G J K (fun t => (hd t).le) hG hJ hK h1 h2 h3 j
  have ht : ∀ t, (G t).coeff m=0 := hill_polynomial_monic_jet_top_zero P G hmon hd hG h1
  unfold hillLaxA
  rw [hill_lax_L_sum q _ _ (fun j _ => hill_lax_B_smooth (hf j) (hill_lax_power_smooth hq hu j))]
  funext t
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  let a : ℕ → ℝ := fun j => 2*(G t).coeff j
  let b : ℕ → ℝ := fun j => (K t).coeff j/2+2*q t*(G t).coeff j+dq t*(P t).coeff j
  let w : ℕ → ℝ := fun j => hillLaxPower q j u t
  have he : (∑ j ∈ Finset.range (m+1),
      (hillLaxL q (hillLaxB (fun x => (P x).coeff j) (hillLaxPower q j u)) t-
       hillLaxB (fun x => (P x).coeff j) (hillLaxPower q j (hillLaxL q u)) t)) =
      ∑ j ∈ Finset.range (m+1), (a j*w (j+1)+b j*w j) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hill_lax_power_shift]
    change hillLaxL q (hillLaxB (fun x => (P x).coeff j) (hillLaxPower q j u)) t-
      hillLaxB (fun x => (P x).coeff j) (hillLaxL q (hillLaxPower q j u)) t=_
    exact hill_lax_local_coeff_commutator hq (hill_lax_power_smooth hq hu j) hf hqd
      (fun k => ⟨(hj k).1,(hj k).2.2⟩) j t
  rw [he,hill_lax_telescoping a b w m
    (hill_lax_stationary_coefficient_zero (q t) (dq t) (P t) (G t) (K t) (hs t))
    (fun j => hill_lax_stationary_coefficient_succ (q t) (dq t) (P t) (G t) (K t) (hs t) j)]
  simp [a,ht t]

/-! S217. Unconditional forward conclusion from the actual spectrum. -/

theorem hill_gapless_automatic_lax {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hb : Ici (0:ℝ) ⊆ hillRealSpectrum hq) :
    HillSmooth q ∧ ∃ (A : Finset ℝ) (m : ℕ) (P : ℝ → ℝ[X]),
      (∀ E, E∈A ↔ HillSimpleEdge hL hq hp E) ∧ A.card=2*m+1 ∧
      (∀ t, (P t).Monic ∧ (P t).natDegree=m) ∧
      (∀ j : ℕ, HillSmooth (fun t => (P t).coeff j)) ∧
      ∀ u : ℝ → ℝ, HillSmooth u →
        HillSmooth (hillLaxA m q P u) ∧
        hillLaxL q (hillLaxA m q P u)=hillLaxA m q P (hillLaxL q u) := by
  obtain ⟨A,m,P,G,J,K,dq,hA,hcard,hm,hqd,hd,h1,h2,h3,_,htr,hs⟩ :=
    hill_gapless_automatic_stationary hL hq hp hb
  have hP : ∀ t, (P t).natDegree ≤ m := fun t => (hm t).2.le
  obtain ⟨hqS,_,hpS,_,_,_⟩ := hill_stationary_smooth_all P G J K (hillEndpointPolynomial A)
    hP (fun t => (hd t).1) hqd h1 h2 h3 htr hs
  have hf := hill_smooth_polynomial_coeff P hP hpS
  refine ⟨hqS,A,m,P,hA,hcard,hm,hf,?_⟩
  intro u hu
  exact ⟨hill_lax_A_smooth P hqS hu hf,
    hill_lax_commutation_all_degrees P G J K hqS hf (fun t => (hm t).1)
      (fun t => (hm t).2) (fun t => (hd t).1) (fun t => (hd t).2.1)
      (fun t => (hd t).2.2) hqd h1 h2 h3 hs u hu⟩

end SAP

namespace SAP
open Polynomial

/-! S218–S228. Linearity, the eigenfunction reduction, and the spectral
square identity on each eigenspace. -/

theorem hill_lax_L_const_mul (q : ℝ → ℝ) {u : ℝ → ℝ} (hu : HillSmooth u) (c : ℝ) :
    hillLaxL q (fun t => c*u t) = (fun t => c*hillLaxL q u t) := by
  have h1 : deriv (fun t => c*u t) = (fun t => c*deriv u t) :=
    funext (fun t => ((hill_smooth_hasDerivAt hu t).const_mul c).deriv)
  have h2 : deriv (fun t => c*deriv u t) = (fun t => c*deriv (deriv u) t) :=
    funext (fun t => ((hill_smooth_hasDerivAt (hill_smooth_deriv hu) t).const_mul c).deriv)
  unfold hillLaxL
  rw [h1,h2]
  funext t
  ring

theorem hill_lax_B_const_mul (f : ℝ → ℝ) {u : ℝ → ℝ} (hu : HillSmooth u) (c : ℝ) :
    hillLaxB f (fun t => c*u t) = (fun t => c*hillLaxB f u t) := by
  have h1 : deriv (fun t => c*u t) = (fun t => c*deriv u t) :=
    funext (fun t => ((hill_smooth_hasDerivAt hu t).const_mul c).deriv)
  unfold hillLaxB
  rw [h1]
  funext t
  ring

theorem hill_lax_power_const_mul {q u : ℝ → ℝ} (hq : HillSmooth q) (hu : HillSmooth u)
    (c : ℝ) (j : ℕ) :
    hillLaxPower q j (fun t => c*u t) = (fun t => c*hillLaxPower q j u t) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change hillLaxL q (hillLaxPower q j (fun t => c*u t)) =
      (fun t => c*hillLaxL q (hillLaxPower q j u) t)
    rw [ih,hill_lax_L_const_mul q (hill_lax_power_smooth hq hu j)]

theorem hill_lax_A_const_mul {q u : ℝ → ℝ} (hq : HillSmooth q) (hu : HillSmooth u)
    (m : ℕ) (P : ℝ → ℝ[X]) (c : ℝ) :
    hillLaxA m q P (fun t => c*u t) = (fun t => c*hillLaxA m q P u t) := by
  funext t
  unfold hillLaxA
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hill_lax_power_const_mul hq hu c j,
    hill_lax_B_const_mul _ (hill_lax_power_smooth hq hu j)]

theorem hill_lax_power_eigen {q u : ℝ → ℝ} (hu : HillSmooth u) (E : ℝ)
    (he : hillLaxL q u = (fun t => E*u t)) (j : ℕ) :
    hillLaxPower q j u = (fun t => E^j*u t) := by
  induction j with
  | zero =>
    change u = (fun t => E^0*u t)
    simp
  | succ j ih =>
    change hillLaxL q (hillLaxPower q j u) = (fun t => E^(j+1)*u t)
    rw [ih,hill_lax_L_const_mul q hu (E^j),he]
    funext t
    rw [pow_succ]
    ring

theorem hill_polynomial_eval_bounded_sum {m : ℕ} (P : ℝ[X]) (hP : P.natDegree ≤ m) (E : ℝ) :
    P.eval E = ∑ j ∈ Finset.range (m+1), P.coeff j*E^j := by
  have he := congrArg (fun p : ℝ[X] => p.eval E)
    (Polynomial.as_sum_range' P (m+1) (by omega))
  simpa only [Polynomial.eval_finsetSum,Polynomial.eval_monomial] using he

theorem hill_lax_A_eigen_reduction {m : ℕ} {q u : ℝ → ℝ} (hu : HillSmooth u)
    (P G : ℝ → ℝ[X]) (hP : ∀ t, (P t).natDegree ≤ m) (hG : ∀ t, (G t).natDegree ≤ m)
    (h1 : ∀ E t, HasDerivAt (fun x => (P x).eval E) ((G t).eval E) t)
    (E : ℝ) (he : hillLaxL q u = (fun t => E*u t)) :
    hillLaxA m q P u = hillLaxB (fun t => (P t).eval E) u := by
  have hjet (j : ℕ) : deriv (fun t => (P t).coeff j) = (fun t => (G t).coeff j) :=
    funext (fun t => (hill_polynomial_coeff_time_derivative P G hP hG h1 j t).deriv)
  have hE : deriv (fun t => (P t).eval E) = (fun t => (G t).eval E) :=
    funext (fun t => (h1 E t).deriv)
  funext t
  unfold hillLaxA
  calc
    (∑ j ∈ Finset.range (m+1), hillLaxB (fun x => (P x).coeff j) (hillLaxPower q j u) t) =
        ∑ j ∈ Finset.range (m+1), ((P t).coeff j*E^j*deriv u t-(G t).coeff j*E^j*u t/2) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hill_lax_power_eigen hu E he j,hill_lax_B_const_mul _ hu (E^j)]
      unfold hillLaxB
      rw [hjet j]
      ring
    _ = hillLaxB (fun x => (P x).eval E) u t := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_mul]
      rw [← hill_polynomial_eval_bounded_sum (P t) (hP t) E,
        ← hill_polynomial_eval_bounded_sum (G t) (hG t) E]
      unfold hillLaxB
      rw [hE]

theorem hill_lax_B_square_eigen {q f u : ℝ → ℝ} (hf : HillSmooth f) (hu : HillSmooth u)
    (E : ℝ) (he : hillLaxL q u = (fun t => E*u t)) (t : ℝ) :
    hillLaxB f (hillLaxB f u) t =
      -((E+q t)*(f t)^2+f t*deriv (deriv f) t/2-(deriv f t)^2/4)*u t := by
  have hh := congrFun he t
  change -deriv (deriv u) t-q t*u t=E*u t at hh
  have h2 : deriv (deriv u) t= -(E+q t)*u t := by linarith only [hh]
  change f t*deriv (hillLaxB f u) t-deriv f t*hillLaxB f u t/2=_
  rw [hill_lax_B_derivative hf hu]
  unfold hillLaxB
  dsimp only
  rw [h2]
  ring

theorem hill_lax_A_preserves_eigen {q u : ℝ → ℝ} (hq : HillSmooth q) (hu : HillSmooth u)
    (m : ℕ) (P : ℝ → ℝ[X]) (E : ℝ) (he : hillLaxL q u = (fun t => E*u t))
    (hc : hillLaxL q (hillLaxA m q P u)=hillLaxA m q P (hillLaxL q u)) :
    hillLaxL q (hillLaxA m q P u) = (fun t => E*hillLaxA m q P u t) := by
  rw [hc,he,hill_lax_A_const_mul hq hu m P E]

theorem hill_lax_spectral_square_on_eigen {m : ℕ} {q u : ℝ → ℝ}
    (P G J : ℝ → ℝ[X]) (R : ℝ[X]) (hq : HillSmooth q) (hu : HillSmooth u)
    (hf : ∀ j : ℕ, HillSmooth (fun t => (P t).coeff j))
    (hp : ∀ E : ℝ, HillSmooth (fun t => (P t).eval E))
    (hP : ∀ t, (P t).natDegree ≤ m) (hG : ∀ t, (G t).natDegree ≤ m)
    (h1 : ∀ E t, HasDerivAt (fun x => (P x).eval E) ((G t).eval E) t)
    (h2 : ∀ E t, HasDerivAt (fun x => (G x).eval E) ((J t).eval E) t)
    (hi : ∀ t, hillSpectralPolynomial (q t) (P t) (G t) (J t)=R)
    (E : ℝ) (he : hillLaxL q u = (fun t => E*u t))
    (hc : hillLaxL q (hillLaxA m q P u)=hillLaxA m q P (hillLaxL q u)) :
    hillLaxA m q P (hillLaxA m q P u) = (fun t => -(R.eval E)*u t) := by
  have hAu := hill_lax_A_smooth (m := m) P hq hu hf
  have heA := hill_lax_A_preserves_eigen hq hu m P E he hc
  have hred := hill_lax_A_eigen_reduction hu P G hP hG h1 E he
  have hredA := hill_lax_A_eigen_reduction hAu P G hP hG h1 E heA
  have e1 : deriv (fun t => (P t).eval E) = (fun t => (G t).eval E) :=
    funext (fun t => (h1 E t).deriv)
  have e2 : deriv (fun t => (G t).eval E) = (fun t => (J t).eval E) :=
    funext (fun t => (h2 E t).deriv)
  rw [hredA,hred]
  funext t
  rw [hill_lax_B_square_eigen (hp E) hu E he t,e1,e2]
  have hh := congrArg (fun p : ℝ[X] => p.eval E) (hi t)
  rw [hill_spectral_polynomial_eval] at hh
  rw [hh]

end SAP

namespace SAP
open Polynomial

/-! S229–S245. Polynomial functional calculus on differential expressions.
The coefficients of the polynomial argument in hillPolynomialWeight are
scalars at a fixed base point. No commutation with variable multipliers
is assumed in the polynomial identities. -/

noncomputable def hillPolynomialWeight (w : ℕ → ℝ) (p : ℝ[X]) : ℝ :=
  p.sum (fun n c => c*w n)

theorem hill_weight_zero (w : ℕ → ℝ) : hillPolynomialWeight w 0=0 := by
  simp [hillPolynomialWeight]

theorem hill_weight_add (w : ℕ → ℝ) (P Q : ℝ[X]) :
    hillPolynomialWeight w (P+Q)=hillPolynomialWeight w P+hillPolynomialWeight w Q := by
  unfold hillPolynomialWeight
  exact Polynomial.sum_add_index P Q _ (fun n => zero_mul (w n))
    (fun n a b => add_mul a b (w n))

theorem hill_weight_monomial (w : ℕ → ℝ) (n : ℕ) (c : ℝ) :
    hillPolynomialWeight w (monomial n c)=c*w n := by
  unfold hillPolynomialWeight
  exact Polynomial.sum_monomial_index c _ (zero_mul (w n))

theorem hill_weight_sub (w : ℕ → ℝ) (P Q : ℝ[X]) :
    hillPolynomialWeight w (P-Q)=hillPolynomialWeight w P-hillPolynomialWeight w Q := by
  have h := hill_weight_add w (P-Q) Q
  rw [sub_add_cancel] at h
  linarith only [h]

theorem hill_weight_finset_sum {ι : Type*} (w : ℕ → ℝ) (s : Finset ι) (p : ι → ℝ[X]) :
    hillPolynomialWeight w (∑ i ∈ s, p i)=∑ i ∈ s, hillPolynomialWeight w (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hill_weight_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,hill_weight_add,ih]

theorem hill_weight_range {m : ℕ} (w : ℕ → ℝ) (P : ℝ[X]) (hP : P.natDegree ≤ m) :
    hillPolynomialWeight w P=∑ j ∈ Finset.range (m+1), P.coeff j*w j := by
  calc
    hillPolynomialWeight w P=hillPolynomialWeight w
        (∑ j ∈ Finset.range (m+1), monomial j (P.coeff j)) :=
      congrArg (hillPolynomialWeight w) (Polynomial.as_sum_range' P (m+1) (by omega))
    _ = _ := by simp only [hill_weight_finset_sum,hill_weight_monomial]

theorem hill_weight_product {m n : ℕ} (w : ℕ → ℝ) (P Q : ℝ[X])
    (hP : P.natDegree ≤ m) (hQ : Q.natDegree ≤ n) :
    hillPolynomialWeight w (P*Q)=∑ j ∈ Finset.range (m+1), ∑ k ∈ Finset.range (n+1),
      P.coeff j*Q.coeff k*w (j+k) := by
  calc
    hillPolynomialWeight w (P*Q)=hillPolynomialWeight w
        ((∑ j ∈ Finset.range (m+1), monomial j (P.coeff j))*
        (∑ k ∈ Finset.range (n+1), monomial k (Q.coeff k))) :=
      congrArg (hillPolynomialWeight w) (congrArg₂ (fun p q : ℝ[X] => p*q)
        (Polynomial.as_sum_range' P (m+1) (by omega))
        (Polynomial.as_sum_range' Q (n+1) (by omega)))
    _ = _ := by
      simp only [Finset.sum_mul,Finset.mul_sum,hill_weight_finset_sum,
        Polynomial.monomial_mul_monomial,hill_weight_monomial]
      exact Finset.sum_comm

theorem hill_weight_C_mul (w : ℕ → ℝ) (c : ℝ) (P : ℝ[X]) :
    hillPolynomialWeight w (C c*P)=c*hillPolynomialWeight w P := by
  calc
    hillPolynomialWeight w (C c*P)=hillPolynomialWeight w
        (C c*(∑ j ∈ Finset.range (P.natDegree+1), monomial j (P.coeff j))) :=
      congrArg (fun p => hillPolynomialWeight w (C c*p))
        (Polynomial.as_sum_range' P (P.natDegree+1) (by omega))
    _ = _ := by
      rw [Finset.mul_sum,hill_weight_finset_sum,hill_weight_range w P le_rfl,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Polynomial.C_mul_monomial,hill_weight_monomial]
      ring

theorem hill_weight_X_mul (w : ℕ → ℝ) (P : ℝ[X]) :
    hillPolynomialWeight w (X*P)=hillPolynomialWeight (fun j => w (j+1)) P := by
  calc
    hillPolynomialWeight w (X*P)=hillPolynomialWeight w
        (X*(∑ j ∈ Finset.range (P.natDegree+1), monomial j (P.coeff j))) :=
      congrArg (fun p => hillPolynomialWeight w (X*p))
        (Polynomial.as_sum_range' P (P.natDegree+1) (by omega))
    _ = _ := by
      rw [Finset.mul_sum,hill_weight_finset_sum,hill_weight_range (fun j => w (j+1)) P le_rfl]
      apply Finset.sum_congr rfl
      intro j _
      rw [Polynomial.X_mul_monomial,hill_weight_monomial]

theorem hill_weight_spectral_polynomial {m : ℕ} (w : ℕ → ℝ) (q : ℝ) (P G J : ℝ[X])
    (hP : P.natDegree ≤ m) (hG : G.natDegree ≤ m) (hJ : J.natDegree ≤ m) :
    hillPolynomialWeight w (hillSpectralPolynomial q P G J)=
      ∑ j ∈ Finset.range (m+1), ∑ k ∈ Finset.range (m+1),
        (P.coeff j*P.coeff k*w (j+k+1)+
          (q*P.coeff j*P.coeff k+P.coeff j*J.coeff k/2-G.coeff j*G.coeff k/4)*w (j+k)) := by
  unfold hillSpectralPolynomial
  rw [add_mul,mul_assoc (C (1/2)) P J,hill_weight_sub,hill_weight_add,hill_weight_add,
    hill_weight_X_mul,hill_weight_C_mul,hill_weight_C_mul,hill_weight_C_mul,pow_two,pow_two]
  rw [hill_weight_product (fun j => w (j+1)) P P hP hP,
    hill_weight_product w P P hP hP,hill_weight_product w P J hP hJ,
    hill_weight_product w G G hG hG]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

noncomputable def hillLaxPolynomial (q : ℝ → ℝ) (R : ℝ[X]) (u : ℝ → ℝ) : ℝ → ℝ :=
  fun t => hillPolynomialWeight (fun j => hillLaxPower q j u t) R

theorem hill_lax_polynomial_range {m : ℕ} (q u : ℝ → ℝ) (R : ℝ[X]) (hR : R.natDegree ≤ m) (t : ℝ) :
    hillLaxPolynomial q R u t = ∑ j ∈ Finset.range (m+1), R.coeff j*hillLaxPower q j u t :=
  hill_weight_range _ R hR

theorem hill_lax_polynomial_smooth {q u : ℝ → ℝ} (hq : HillSmooth q) (hu : HillSmooth u)
    (R : ℝ[X]) : HillSmooth (hillLaxPolynomial q R u) := by
  have he : hillLaxPolynomial q R u = (fun t => ∑ j ∈ Finset.range (R.natDegree+1),
      R.coeff j*hillLaxPower q j u t) :=
    funext (hill_lax_polynomial_range q u R le_rfl)
  rw [he]
  exact hill_smooth_sum _ _ (fun j _ => hill_smooth_mul (hill_smooth_const _) (hill_lax_power_smooth hq hu j))

theorem hill_lax_power_add (q u : ℝ → ℝ) (j k : ℕ) :
    hillLaxPower q k (hillLaxPower q j u)=hillLaxPower q (j+k) u := by
  induction k with
  | zero => simp [hillLaxPower]
  | succ k ih =>
    change hillLaxL q (hillLaxPower q k (hillLaxPower q j u))=hillLaxPower q (j+(k+1)) u
    rw [ih]
    rfl

theorem hill_lax_power_commute_A {q u : ℝ → ℝ} (hq : HillSmooth q) (hu : HillSmooth u)
    (m : ℕ) (P : ℝ → ℝ[X])
    (hc : ∀ v : ℝ → ℝ, HillSmooth v → hillLaxL q (hillLaxA m q P v)=hillLaxA m q P (hillLaxL q v))
    (j : ℕ) :
    hillLaxPower q j (hillLaxA m q P u)=hillLaxA m q P (hillLaxPower q j u) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change hillLaxL q (hillLaxPower q j (hillLaxA m q P u))=
      hillLaxA m q P (hillLaxL q (hillLaxPower q j u))
    rw [ih,hc _ (hill_lax_power_smooth hq hu j)]

theorem hill_lax_B_sum {ι : Type*} (f : ℝ → ℝ) (s : Finset ι) (u : ι → ℝ → ℝ)
    (hu : ∀ i ∈ s, HillSmooth (u i)) :
    hillLaxB f (fun t => ∑ i ∈ s, u i t) = (fun t => ∑ i ∈ s, hillLaxB f (u i) t) := by
  unfold hillLaxB
  rw [hill_smooth_sum_derivative s u hu]
  funext t
  rw [Finset.mul_sum,Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]

theorem hill_lax_A_square_expansion {q u : ℝ → ℝ} (hq : HillSmooth q) (hu : HillSmooth u)
    (m : ℕ) (P : ℝ → ℝ[X]) (hf : ∀ j : ℕ, HillSmooth (fun t => (P t).coeff j))
    (hc : ∀ v : ℝ → ℝ, HillSmooth v → hillLaxL q (hillLaxA m q P v)=hillLaxA m q P (hillLaxL q v))
    (t : ℝ) :
    hillLaxA m q P (hillLaxA m q P u) t=
      ∑ j ∈ Finset.range (m+1), ∑ k ∈ Finset.range (m+1),
        hillLaxB (fun x => (P x).coeff j)
          (hillLaxB (fun x => (P x).coeff k) (hillLaxPower q (j+k) u)) t := by
  change (∑ j ∈ Finset.range (m+1), hillLaxB (fun x => (P x).coeff j)
    (hillLaxPower q j (hillLaxA m q P u)) t)=_
  apply Finset.sum_congr rfl
  intro j _
  rw [hill_lax_power_commute_A hq hu m P hc j]
  change hillLaxB (fun x => (P x).coeff j) (fun x => ∑ k ∈ Finset.range (m+1),
    hillLaxB (fun y => (P y).coeff k) (hillLaxPower q k (hillLaxPower q j u)) x) t=_
  rw [hill_lax_B_sum _ _ _ (fun k _ => hill_lax_B_smooth (hf k)
    (hill_lax_power_smooth hq (hill_lax_power_smooth hq hu j) k))]
  apply Finset.sum_congr rfl
  intro k _
  rw [hill_lax_power_add]

theorem hill_lax_B_product {q f g u : ℝ → ℝ} (hg : HillSmooth g) (hu : HillSmooth u) (t : ℝ) :
    hillLaxB f (hillLaxB g u) t =
      -(f t*g t)*hillLaxL q u t+
      (f t*deriv g t-deriv f t*g t)/2*deriv u t+
      (-q t*f t*g t-f t*deriv (deriv g) t/2+deriv f t*deriv g t/4)*u t := by
  change f t*deriv (hillLaxB g u) t-deriv f t*hillLaxB g u t/2=_
  rw [hill_lax_B_derivative hg hu]
  unfold hillLaxB hillLaxL
  ring

theorem hill_double_sum_skew_zero {ι : Type*} (s : Finset ι) (d : ι → ι → ℝ)
    (hd : ∀ j k, d k j = -d j k) :
    (∑ j ∈ s, ∑ k ∈ s, d j k)=0 := by
  have h : (∑ j ∈ s, ∑ k ∈ s, d j k) = -(∑ j ∈ s, ∑ k ∈ s, d j k) := by
    calc
      (∑ j ∈ s, ∑ k ∈ s, d j k) = ∑ j ∈ s, ∑ k ∈ s, d k j := Finset.sum_comm
      _ = ∑ j ∈ s, ∑ k ∈ s, -d j k := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        exact hd j k
      _ = -(∑ j ∈ s, ∑ k ∈ s, d j k) := by
        simp only [Finset.sum_neg_distrib]
  linarith only [h]

/-! S246. The full Burchnall–Chaundy square on arbitrary smooth functions,
not an inference from a single eigenspace. -/

theorem hill_lax_square_all_degrees {m : ℕ} {q u : ℝ → ℝ}
    (P G J : ℝ → ℝ[X]) (R : ℝ[X]) (hq : HillSmooth q) (hu : HillSmooth u)
    (hf : ∀ j : ℕ, HillSmooth (fun t => (P t).coeff j))
    (hP : ∀ t, (P t).natDegree ≤ m) (hG : ∀ t, (G t).natDegree ≤ m) (hJ : ∀ t, (J t).natDegree ≤ m)
    (h1 : ∀ E t, HasDerivAt (fun x => (P x).eval E) ((G t).eval E) t)
    (h2 : ∀ E t, HasDerivAt (fun x => (G x).eval E) ((J t).eval E) t)
    (hi : ∀ t, hillSpectralPolynomial (q t) (P t) (G t) (J t)=R)
    (hc : ∀ v : ℝ → ℝ, HillSmooth v → hillLaxL q (hillLaxA m q P v)=hillLaxA m q P (hillLaxL q v)) :
    hillLaxA m q P (hillLaxA m q P u) = (fun t => -hillLaxPolynomial q R u t) := by
  have e1 (j : ℕ) : deriv (fun x => (P x).coeff j) = (fun x => (G x).coeff j) :=
    funext (fun t => (hill_polynomial_coeff_time_derivative P G hP hG h1 j t).deriv)
  have e2 (j : ℕ) : deriv (deriv (fun x => (P x).coeff j)) = (fun x => (J x).coeff j) := by
    rw [e1 j]
    exact funext (fun t => (hill_polynomial_coeff_time_derivative G J hG hJ h2 j t).deriv)
  funext t
  let w : ℕ → ℝ := fun j => hillLaxPower q j u t
  let d : ℕ → ℕ → ℝ := fun j k =>
    ((P t).coeff j*(G t).coeff k-(G t).coeff j*(P t).coeff k)/2*
      deriv (hillLaxPower q (j+k) u) t
  let r : ℕ → ℕ → ℝ := fun j k =>
    (P t).coeff j*(P t).coeff k*w (j+k+1)+
      (q t*(P t).coeff j*(P t).coeff k+(P t).coeff j*(J t).coeff k/2-
        (G t).coeff j*(G t).coeff k/4)*w (j+k)
  rw [hill_lax_A_square_expansion hq hu m P hf hc]
  have hsum : (∑ j ∈ Finset.range (m+1), ∑ k ∈ Finset.range (m+1),
      hillLaxB (fun x => (P x).coeff j)
        (hillLaxB (fun x => (P x).coeff k) (hillLaxPower q (j+k) u)) t)=
      ∑ j ∈ Finset.range (m+1), ∑ k ∈ Finset.range (m+1), (-r j k+d j k) := by
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    rw [hill_lax_B_product (q:=q) (hf k) (hill_lax_power_smooth hq hu (j+k)) t,
      e1 j,e2 k,e1 k]
    change -((P t).coeff j*(P t).coeff k)*w (j+k+1)+d j k+
      (-q t*(P t).coeff j*(P t).coeff k-(P t).coeff j*(J t).coeff k/2+
        (G t).coeff j*(G t).coeff k/4)*w (j+k) = -r j k+d j k
    dsimp [r]
    ring
  have hd : ∀ j k, d k j = -d j k := by
    intro j k
    dsimp [d]
    rw [Nat.add_comm k j]
    ring
  have hz := hill_double_sum_skew_zero (Finset.range (m+1)) d hd
  have hr : (∑ j ∈ Finset.range (m+1), ∑ k ∈ Finset.range (m+1), r j k) =
      hillPolynomialWeight w R := by
    rw [← hi t,hill_weight_spectral_polynomial w (q t) (P t) (G t) (J t) (hP t) (hG t) (hJ t)]
  rw [hsum]
  simp only [Finset.sum_add_distrib,Finset.sum_neg_distrib,hz,add_zero,hr]
  rfl

/-! S247. The combined automatic smoothness, differential commutation and
square relation directly from the half-line in the actual Hill spectrum. -/

theorem hill_gapless_automatic_lax_square {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hb : Ici (0:ℝ) ⊆ hillRealSpectrum hq) :
    HillSmooth q ∧ ∃ (A : Finset ℝ) (m : ℕ) (P : ℝ → ℝ[X]),
      (∀ E, E∈A ↔ HillSimpleEdge hL hq hp E) ∧ A.card=2*m+1 ∧
      (∀ t, (P t).Monic ∧ (P t).natDegree=m) ∧
      (∀ j : ℕ, HillSmooth (fun t => (P t).coeff j)) ∧
      ∀ u : ℝ → ℝ, HillSmooth u →
        HillSmooth (hillLaxA m q P u) ∧
        hillLaxL q (hillLaxA m q P u)=hillLaxA m q P (hillLaxL q u) ∧
        hillLaxA m q P (hillLaxA m q P u) =
          (fun t => -hillLaxPolynomial q (hillEndpointPolynomial A) u t) := by
  obtain ⟨A,m,P,G,J,K,dq,hA,hcard,hm,hqd,hd,h1,h2,h3,hi,htr,hs⟩ :=
    hill_gapless_automatic_stationary hL hq hp hb
  have hP : ∀ t, (P t).natDegree ≤ m := fun t => (hm t).2.le
  have hG : ∀ t, (G t).natDegree ≤ m := fun t => (hd t).1
  have hJ : ∀ t, (J t).natDegree ≤ m := fun t => (hd t).2.1
  have hK : ∀ t, (K t).natDegree ≤ m := fun t => (hd t).2.2
  obtain ⟨hqS,_,hpS,_,_,_⟩ := hill_stationary_smooth_all P G J K (hillEndpointPolynomial A)
    hP hG hqd h1 h2 h3 htr hs
  have hf := hill_smooth_polynomial_coeff P hP hpS
  have hc := hill_lax_commutation_all_degrees P G J K hqS hf (fun t => (hm t).1)
    (fun t => (hm t).2) hG hJ hK hqd h1 h2 h3 hs
  refine ⟨hqS,A,m,P,hA,hcard,hm,hf,?_⟩
  intro u hu
  exact ⟨hill_lax_A_smooth P hqS hu hf,hc u hu,
    hill_lax_square_all_degrees P G J (hillEndpointPolynomial A) hqS hu hf hP hG hJ h1 h2 hi hc⟩

end SAP

#print axioms SAP.hill_smooth_iff_all
#print axioms SAP.hill_contDiff_next_of_jet
#print axioms SAP.hill_contDiff_interpolation_coeff
#print axioms SAP.hill_contDiff_trace_recovery
#print axioms SAP.hill_trace_derivative_formula
#print axioms SAP.hill_contDiff_trace_derivative
#print axioms SAP.hill_stationary_eval_rhs
#print axioms SAP.hill_contDiff_stationary_rhs
#print axioms SAP.hill_stationary_regular_bootstrap
#print axioms SAP.hill_stationary_smooth_all
#print axioms SAP.hill_smooth_polynomial_coeff
#print axioms SAP.hill_gapless_automatic_smooth
#print axioms SAP.hill_smooth_deriv
#print axioms SAP.hill_smooth_hasDerivAt
#print axioms SAP.hill_smooth_const
#print axioms SAP.hill_smooth_add
#print axioms SAP.hill_smooth_sub
#print axioms SAP.hill_smooth_mul
#print axioms SAP.hill_smooth_neg
#print axioms SAP.hill_smooth_half
#print axioms SAP.hill_smooth_sum
#print axioms SAP.hill_lax_L_smooth
#print axioms SAP.hill_lax_B_smooth
#print axioms SAP.hill_lax_power_smooth
#print axioms SAP.hill_lax_A_smooth
#print axioms SAP.hill_lax_power_shift
#print axioms SAP.hill_smooth_sum_derivative
#print axioms SAP.hill_lax_L_sum
#print axioms SAP.hill_lax_B_derivative
#print axioms SAP.hill_lax_B_second_derivative
#print axioms SAP.hill_lax_L_derivative
#print axioms SAP.hill_lax_local_commutator
#print axioms SAP.hill_lax_coefficient_jets
#print axioms SAP.hill_lax_local_coeff_commutator
#print axioms SAP.hill_lax_telescoping
#print axioms SAP.hill_lax_stationary_coefficient_zero
#print axioms SAP.hill_lax_stationary_coefficient_succ
#print axioms SAP.hill_lax_commutation_all_degrees
#print axioms SAP.hill_gapless_automatic_lax
#print axioms SAP.hill_lax_L_const_mul
#print axioms SAP.hill_lax_B_const_mul
#print axioms SAP.hill_lax_power_const_mul
#print axioms SAP.hill_lax_A_const_mul
#print axioms SAP.hill_lax_power_eigen
#print axioms SAP.hill_polynomial_eval_bounded_sum
#print axioms SAP.hill_lax_A_eigen_reduction
#print axioms SAP.hill_lax_B_square_eigen
#print axioms SAP.hill_lax_A_preserves_eigen
#print axioms SAP.hill_lax_spectral_square_on_eigen
#print axioms SAP.hill_weight_zero
#print axioms SAP.hill_weight_add
#print axioms SAP.hill_weight_monomial
#print axioms SAP.hill_weight_sub
#print axioms SAP.hill_weight_finset_sum
#print axioms SAP.hill_weight_range
#print axioms SAP.hill_weight_product
#print axioms SAP.hill_weight_C_mul
#print axioms SAP.hill_weight_X_mul
#print axioms SAP.hill_weight_spectral_polynomial
#print axioms SAP.hill_lax_polynomial_range
#print axioms SAP.hill_lax_polynomial_smooth
#print axioms SAP.hill_lax_power_add
#print axioms SAP.hill_lax_power_commute_A
#print axioms SAP.hill_lax_B_sum
#print axioms SAP.hill_lax_A_square_expansion
#print axioms SAP.hill_lax_B_product
#print axioms SAP.hill_double_sum_skew_zero
#print axioms SAP.hill_lax_square_all_degrees
#print axioms SAP.hill_gapless_automatic_lax_square

namespace SAP
open Polynomial

/-! S248–S258. Inverse spectral classification on the actual real Hill
spectrum. Closed resonances are retained, not treated as open gaps. -/

theorem hill_positive_elliptic_energy_exists {q : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hq : Continuous q) (hp : Function.Periodic q L) :
    ∃ E : ℝ, 0 < E ∧ (hillEnergyTrace q L hL hq hp E)^2 < 4 := by
  have ht := (hill_real_contour_normalized_limits hL hq hp 0).2
  have hr : Tendsto (fun n : ℕ => (hillComplexDiscriminant hL hq hp (hillRealContourEnergy L n:ℂ)).re) atTop (𝓝 (1:ℝ)) := by
    simpa only [Function.comp_def, Complex.one_re] using (Complex.continuous_re.continuousAt (x:=(1:ℂ))).tendsto.comp ht
  have he : ∀ᶠ n : ℕ in atTop,
      0 < (hillComplexDiscriminant hL hq hp (hillRealContourEnergy L n:ℂ)).re :=
    hr (Ioi_mem_nhds (by norm_num : (0:ℝ) < (1:ℂ).re))
  obtain ⟨n,hn⟩ := he.exists
  rw [hill_complex_discriminant_real_restriction,Complex.ofReal_re] at hn
  exact ⟨hillRealContourEnergy L n,hill_real_contour_energy_pos L hL n,by nlinarith only [hn]⟩

theorem hill_closed_resonance_band_neighborhood {q : ℝ → ℝ} {L E : ℝ}
    (hL : 0 < L) (hq : Continuous q) (hp : Function.Periodic q L)
    (he : (hillEnergyTrace q L hL hq hp E)^2=4)
    (hr : HillClosedResonance hL hq hp E) :
    ∀ᶠ B : ℝ in 𝓝 E, (hillEnergyTrace q L hL hq hp B)^2 ≤ 4 := by
  obtain ⟨s,hs,ha,hb,hc,hd⟩ := hr
  have h := hill_scalar_edge_punctured_elliptic hL hq hp hs ha hb hc hd
  have hh := eventually_nhdsWithin_iff.mp h
  filter_upwards [hh] with B hB
  by_cases hEq : B=E
  · rw [hEq,he]
  · exact (hB (show B∈({E}:Set ℝ)ᶜ from hEq)).le

theorem hill_no_positive_simple_edge_band_open {q : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hn : ∀ E : ℝ, 0 < E → ¬ HillSimpleEdge hL hq hp E) :
    IsOpen {E : ℝ | 0 < E ∧ (hillEnergyTrace q L hL hq hp E)^2 ≤ 4} := by
  rw [isOpen_iff_mem_nhds]
  intro E hE
  have hpos : 0 < E := hE.1
  have hb : ∀ᶠ B : ℝ in 𝓝 E, (hillEnergyTrace q L hL hq hp B)^2 ≤ 4 := by
    rcases lt_or_eq_of_le hE.2 with hlt | heq
    · have hh := ((hill_energy_trace_continuous hL hq hp).pow 2).continuousAt
        (Iio_mem_nhds hlt)
      filter_upwards [hh] with B hB
      exact le_of_lt hB
    · rcases hill_real_edge_dichotomy hL hq hp heq with hs | hr
      · exact False.elim (hn E hpos hs)
      · exact hill_closed_resonance_band_neighborhood hL hq hp heq hr
  filter_upwards [Ioi_mem_nhds hpos,hb] with B hB hband
  exact ⟨hB,hband⟩

theorem hill_no_positive_simple_edge_gapless {q : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hn : ∀ E : ℝ, 0 < E → ¬ HillSimpleEdge hL hq hp E) :
    Ici (0:ℝ) ⊆ hillRealSpectrum hq := by
  let D := hillEnergyTrace q L hL hq hp
  let U : Set ℝ := {E | 0 < E ∧ D E^2 ≤ 4}
  let V : Set ℝ := {E | 0 < E ∧ 4 < D E^2}
  have hu : IsOpen U := hill_no_positive_simple_edge_band_open hL hq hp hn
  have hv : IsOpen V := isOpen_Ioi.inter (isOpen_lt continuous_const
    ((hill_energy_trace_continuous hL hq hp).pow 2))
  have hd : Disjoint U V := by
    apply Set.disjoint_left.mpr
    intro E he hf
    exact (not_lt_of_ge he.2) hf.2
  have hcover : Ioi (0:ℝ) ⊆ U∪V := by
    intro E he
    rcases le_or_gt (D E^2) 4 with hb | hg
    · exact Or.inl ⟨he,hb⟩
    · exact Or.inr ⟨he,hg⟩
  obtain ⟨E,hE,htrace⟩ := hill_positive_elliptic_energy_exists hL hq hp
  have hc : Ioi (0:ℝ) ⊆ U := by
    rcases isPreconnected_Ioi.subset_or_subset hu hv hd hcover with h | h
    · exact h
    · exact False.elim ((not_lt_of_ge htrace.le) (h hE).2)
  rw [hill_real_spectrum_eq_discriminant hq hp hL]
  have hclosed : IsClosed {E : ℝ | D E^2 ≤ 4} :=
    isClosed_le ((hill_energy_trace_continuous hL hq hp).pow 2) continuous_const
  have hsub : Ioi (0:ℝ) ⊆ {E : ℝ | D E^2 ≤ 4} := fun _ h => (hc h).2
  have hcl := closure_minimal hsub hclosed
  rw [closure_Ioi] at hcl
  exact hcl

theorem hill_gapless_iff_no_positive_simple_edge {q : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hq : Continuous q) (hp : Function.Periodic q L) :
    Ici (0:ℝ) ⊆ hillRealSpectrum hq ↔
      ∀ E : ℝ, 0 < E → ¬ HillSimpleEdge hL hq hp E := by
  constructor
  · intro hb E hE hs
    have ht := hill_interior_resonance_scalar hL hq hp hs.1 (by
      filter_upwards [Ioi_mem_nhds hE] with B hB
      have hh := hb (show B∈Ici (0:ℝ) from le_of_lt hB)
      rw [hill_real_spectrum_eq_discriminant hq hp hL] at hh
      exact hh)
    rcases ht with ⟨_,hz,hp',_⟩ | ⟨_,hz,hp',_⟩
    · exact hs.2.elim (fun h => h hz) (fun h => h hp')
    · exact hs.2.elim (fun h => h hz) (fun h => h hp')
  · exact hill_no_positive_simple_edge_gapless hL hq hp

theorem hill_gapless_iff_endpoint_certificate {q : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hq : Continuous q) (hp : Function.Periodic q L) :
    Ici (0:ℝ) ⊆ hillRealSpectrum hq ↔
      ∃ A : Finset ℝ, (∀ E, E∈A ↔ HillSimpleEdge hL hq hp E) ∧
        ∀ e∈A, e ≤ 0 := by
  constructor
  · intro hb
    obtain ⟨A,hA,_,_,_⟩ := hill_simple_edge_polynomial_exists hL hq hp hb
    exact ⟨A,hA,fun e he => le_of_not_gt (fun h =>
      (hill_gapless_iff_no_positive_simple_edge hL hq hp).mp hb e h ((hA e).mp he))⟩
  · rintro ⟨A,hA,hn⟩
    apply (hill_gapless_iff_no_positive_simple_edge hL hq hp).mpr
    intro E hE he
    exact (not_lt_of_ge (hn E ((hA E).mpr he))) hE

theorem hill_gapless_iff_positive_endpoint_polynomial {q : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hq : Continuous q) (hp : Function.Periodic q L) :
    Ici (0:ℝ) ⊆ hillRealSpectrum hq ↔
      ∃ R : ℝ[X], R.Monic ∧
        (∀ E : ℝ, R.eval E=0 ↔ HillSimpleEdge hL hq hp E) ∧
        ∀ E : ℝ, 0 < E → 0 < R.eval E := by
  constructor
  · intro hb
    obtain ⟨A,_,hm,hr,hpos⟩ := hill_simple_edge_polynomial_exists hL hq hp hb
    exact ⟨hillEndpointPolynomial A,hm,hr,hpos⟩
  · rintro ⟨R,_,hr,hpos⟩
    apply (hill_gapless_iff_no_positive_simple_edge hL hq hp).mpr
    intro E hE hs
    exact (ne_of_gt (hpos E hE)) ((hr E).mpr hs)

theorem hill_inverse_discriminant_factor {q : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hq : Continuous q) (hp : Function.Periodic q L)
    (R : ℝ[X]) (H : ℝ → ℝ)
    (hR : ∀ E : ℝ, 0 < E → 0 ≤ R.eval E)
    (hD : ∀ E : ℝ, 0 < E → 1-(hillEnergyTrace q L hL hq hp E/2)^2=R.eval E*(H E)^2) :
    Ici (0:ℝ) ⊆ hillRealSpectrum hq := by
  rw [hill_real_spectrum_eq_discriminant hq hp hL]
  have hc : IsClosed {E : ℝ | (hillEnergyTrace q L hL hq hp E)^2 ≤ 4} :=
    isClosed_le ((hill_energy_trace_continuous hL hq hp).pow 2) continuous_const
  have hsub : Ioi (0:ℝ) ⊆ {E : ℝ | (hillEnergyTrace q L hL hq hp E)^2 ≤ 4} := by
    intro E hE
    have hh := mul_nonneg (hR E hE) (sq_nonneg (H E))
    rw [← hD E hE] at hh
    change (hillEnergyTrace q L hL hq hp E)^2 ≤ 4
    nlinarith only [hh]
  have hh := closure_minimal hsub hc
  rw [closure_Ioi] at hh
  exact hh

theorem hill_inverse_endpoint_canonical_pure {q : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hq : Continuous q) (hp : Function.Periodic q L)
    (A : Finset ℝ) (hA : ∀ E, E∈A ↔ HillSimpleEdge hL hq hp E)
    (hn : ∀ e∈A, e ≤ 0) :
    ∀ E : ℝ, 0 < E →
      let F := hillEnergyFrame q L hL hq hp E
      let C := hillCanonicalCovariance hL hq hp E
      QuantumCovariance (F.y L) (F.z L) (F.p L) (F.r L) C.1 C.2.1 C.2.2 ∧
        C.1*C.2.2-C.2.1^2=1/4 := by
  have hb := (hill_gapless_iff_endpoint_certificate hL hq hp).mpr ⟨A,hA,hn⟩
  intro E hE
  exact hill_canonical_positive_pure hL hq hp hb hE

theorem hill_inverse_endpoint_canonical_continuous {q : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hq : Continuous q) (hp : Function.Periodic q L)
    (A : Finset ℝ) (hA : ∀ E, E∈A ↔ HillSimpleEdge hL hq hp E)
    (hn : ∀ e∈A, e ≤ 0) :
    ContinuousOn (hillCanonicalCovariance hL hq hp) (Ioi 0) :=
  hill_canonical_positive_continuous hL hq hp
    ((hill_gapless_iff_endpoint_certificate hL hq hp).mpr ⟨A,hA,hn⟩)

/-! S259 onwards. Finite autonomous polynomial system, using samples of
P,G,J together with q and dq. The augmented system is quadratic. -/

noncomputable def hillTraceNode (m : ℕ) (i : Fin (2*m+1+1)) : ℝ := i.val

noncomputable def hillTraceWeight (m : ℕ) (i : Fin (2*m+1+1)) : ℝ :=
  hillTraceNode m i * (Lagrange.basis Finset.univ (hillTraceNode m) i).coeff (2*m)

theorem hill_trace_sample_square {m : ℕ} (P : ℝ[X]) (hP : P.natDegree ≤ m) :
    (X*P^2).coeff (2*m)=∑ i : Fin (2*m+1+1), hillTraceWeight m i*(P.eval (hillTraceNode m i))^2 := by
  have hv : Function.Injective (hillTraceNode m) := hill_real_interpolation_nodes (2*m+1)
  have hh := congrArg (fun p : ℝ[X] => p.coeff (2*m))
    (hill_interpolation_reproduces (hillTraceNode m) hv (X*P^2) (hill_X_square_polynomial_degree P hP))
  rw [hill_interpolation_coeff_formula] at hh
  rw [hh]
  apply Finset.sum_congr rfl
  intro i _
  simp only [hillTraceWeight,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_pow]
  ring

theorem hill_trace_sample_product {m : ℕ} (P G : ℝ[X]) (hP : P.natDegree ≤ m) (hG : G.natDegree ≤ m) :
    (C 2*X*(P*G)).coeff (2*m)=∑ i : Fin (2*m+1+1),
      2*hillTraceWeight m i*P.eval (hillTraceNode m i)*G.eval (hillTraceNode m i) := by
  have hv : Function.Injective (hillTraceNode m) := hill_real_interpolation_nodes (2*m+1)
  have hh := congrArg (fun p : ℝ[X] => p.coeff (2*m))
    (hill_interpolation_reproduces (hillTraceNode m) hv (C 2*X*(P*G)) (hill_X_square_jet_degree P G hP hG))
  rw [hill_interpolation_coeff_formula] at hh
  rw [hh]
  apply Finset.sum_congr rfl
  intro i _
  simp only [hillTraceWeight,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
  ring

theorem hill_trace_sample_recovery {m : ℕ} {q : ℝ → ℝ} (P : ℝ → ℝ[X]) (R : ℝ[X])
    (hP : ∀ t, (P t).natDegree ≤ m)
    (htr : ∀ t, q t=R.coeff (2*m)-(X*(P t)^2).coeff (2*m)) (t : ℝ) :
    q t=R.coeff (2*m)-∑ i : Fin (2*m+1+1), hillTraceWeight m i*((P t).eval (hillTraceNode m i))^2 := by
  rw [htr t,hill_trace_sample_square (P t) (hP t)]

theorem hill_trace_sample_first_jet {m : ℕ} {q dq : ℝ → ℝ} (P G : ℝ → ℝ[X]) (R : ℝ[X])
    (hP : ∀ t, (P t).natDegree ≤ m) (hG : ∀ t, (G t).natDegree ≤ m)
    (h1 : ∀ E t, HasDerivAt (fun x => (P x).eval E) ((G t).eval E) t)
    (htr : ∀ t, q t=R.coeff (2*m)-(X*(P t)^2).coeff (2*m))
    (hqd : ∀ t, HasDerivAt q (dq t) t) (t : ℝ) :
    dq t= -(∑ i : Fin (2*m+1+1), 2*hillTraceWeight m i*(P t).eval (hillTraceNode m i)*(G t).eval (hillTraceNode m i)) := by
  rw [hill_trace_derivative_formula P G R hP hG h1 htr hqd t,
    hill_trace_sample_product (P t) (G t) (hP t) (hG t)]

theorem hill_trace_sample_second_jet {m : ℕ} {q dq : ℝ → ℝ} (P G J : ℝ → ℝ[X]) (R : ℝ[X])
    (hP : ∀ t, (P t).natDegree ≤ m) (hG : ∀ t, (G t).natDegree ≤ m)
    (h1 : ∀ E t, HasDerivAt (fun x => (P x).eval E) ((G t).eval E) t)
    (h2 : ∀ E t, HasDerivAt (fun x => (G x).eval E) ((J t).eval E) t)
    (htr : ∀ t, q t=R.coeff (2*m)-(X*(P t)^2).coeff (2*m))
    (hqd : ∀ t, HasDerivAt q (dq t) t) (t : ℝ) :
    HasDerivAt dq (-(∑ i : Fin (2*m+1+1), 2*hillTraceWeight m i*
      (((G t).eval (hillTraceNode m i))^2+(P t).eval (hillTraceNode m i)*(J t).eval (hillTraceNode m i)))) t := by
  have he := funext (hill_trace_sample_first_jet P G R hP hG h1 htr hqd)
  rw [he]
  apply HasDerivAt.neg
  apply HasDerivAt.fun_sum
  intro i _
  have hh := ((h1 (hillTraceNode m i) t).const_mul (2*hillTraceWeight m i)).mul (h2 (hillTraceNode m i) t)
  apply hh.congr_deriv
  ring

/-- A finite autonomous quadratic ODE, extracted without assuming any
analyticity.  p,g,j are the samples of the moving polynomial and its jets. -/
theorem hill_gapless_quadratic_ode {q : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hb : Ici (0:ℝ) ⊆ hillRealSpectrum hq) :
    ∃ (m : ℕ) (r : ℝ) (dq : ℝ → ℝ)
      (p g j : ℝ → Fin (2*m+1+1) → ℝ),
      HillSmooth q ∧ HillSmooth dq ∧
      (∀ i, HillSmooth (fun t => p t i) ∧ HillSmooth (fun t => g t i) ∧ HillSmooth (fun t => j t i)) ∧
      (∀ t, q t=r-∑ i, hillTraceWeight m i*(p t i)^2) ∧
      (∀ t, HasDerivAt q (dq t) t) ∧
      (∀ t, HasDerivAt dq (-(∑ i, 2*hillTraceWeight m i*((g t i)^2+p t i*j t i))) t) ∧
      (∀ i t, HasDerivAt (fun x => p x i) (g t i) t) ∧
      (∀ i t, HasDerivAt (fun x => g x i) (j t i) t) ∧
      ∀ i t, HasDerivAt (fun x => j x i)
        (-(4*(hillTraceNode m i+q t)*g t i+2*dq t*p t i)) t := by
  obtain ⟨A,m,P,G,J,K,dq,_,_,hm,hqd,hd,h1,h2,h3,_,htr,hs⟩ :=
    hill_gapless_automatic_stationary hL hq hp hb
  let R := hillEndpointPolynomial A
  have hP : ∀ t, (P t).natDegree ≤ m := fun t => (hm t).2.le
  have hG : ∀ t, (G t).natDegree ≤ m := fun t => (hd t).1
  obtain ⟨hqS,hdqS,hpS,hgS,hjS,_⟩ := hill_stationary_smooth_all P G J K R hP hG hqd h1 h2 h3 htr hs
  refine ⟨m,R.coeff (2*m),dq,fun t i => (P t).eval (hillTraceNode m i),
    fun t i => (G t).eval (hillTraceNode m i),fun t i => (J t).eval (hillTraceNode m i),
    hqS,hdqS,fun i => ⟨hpS _,hgS _,hjS _⟩,
    hill_trace_sample_recovery P R hP htr,hqd,
    hill_trace_sample_second_jet P G J R hP hG h1 h2 htr hqd,
    fun i t => h1 _ t,fun i t => h2 _ t,?_⟩
  intro i t
  rw [← hill_stationary_eval_rhs hs (hillTraceNode m i) t]
  exact h3 _ t

end SAP

namespace SAP
open Polynomial

/-! S266 onwards. Explicit majorant method for quadratic autonomous
systems. The coefficient budget is the sum of the absolute values of
all coefficients in the expression; no analyticity of the solution is
part of the hypotheses. -/
inductive HillQuadraticExpr (ι κ : Type*) where
  | linear : ℝ → ι → HillQuadraticExpr ι κ
  | quadratic : ℝ → ι → ι → HillQuadraticExpr ι κ
  | add : HillQuadraticExpr ι κ → HillQuadraticExpr ι κ → HillQuadraticExpr ι κ
  | sum : (κ → HillQuadraticExpr ι κ) → HillQuadraticExpr ι κ

noncomputable def hillQuadValue {ι κ : Type*} [Fintype κ]
    (u : ι → ℝ → ℝ) : HillQuadraticExpr ι κ → ℝ → ℝ
  | .linear c i => fun t => c*u i t
  | .quadratic c i j => fun t => c*(u i t*u j t)
  | .add a b => fun t => hillQuadValue u a t+hillQuadValue u b t
  | .sum a => fun t => ∑ k, hillQuadValue u (a k) t

noncomputable def hillQuadBudget {ι κ : Type*} [Fintype κ] : HillQuadraticExpr ι κ → ℝ
  | .linear c _ => |c|
  | .quadratic c _ _ => |c|
  | .add a b => hillQuadBudget a+hillQuadBudget b
  | .sum a => ∑ k, hillQuadBudget (a k)

theorem hill_quad_budget_nonnegative {ι κ : Type*} [Fintype κ]
    (e : HillQuadraticExpr ι κ) : 0 ≤ hillQuadBudget e := by
  induction e with
  | linear c i => exact abs_nonneg c
  | quadratic c i j => exact abs_nonneg c
  | add a b ha hb => exact add_nonneg ha hb
  | sum a ha => exact Finset.sum_nonneg (fun k _ => ha k)

theorem hill_quad_value_smooth {ι κ : Type*} [Fintype κ]
    (u : ι → ℝ → ℝ) (hu : ∀ i, HillSmooth (u i)) (e : HillQuadraticExpr ι κ) :
    HillSmooth (hillQuadValue u e) := by
  induction e with
  | linear c i => exact hill_smooth_mul (hill_smooth_const c) (hu i)
  | quadratic c i j => exact hill_smooth_mul (hill_smooth_const c) (hill_smooth_mul (hu i) (hu j))
  | add a b ha hb => exact hill_smooth_add ha hb
  | sum a ha => exact hill_smooth_sum _ _ (fun k _ => ha k)

noncomputable def hillDerivativeMajorant (M D : ℝ) (n : ℕ) : ℝ :=
  (n.factorial:ℝ)*M*D^n

theorem hill_derivative_majorant_nonnegative {M D : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D) (n : ℕ) :
    0 ≤ hillDerivativeMajorant M D n := by
  unfold hillDerivativeMajorant
  positivity

theorem hill_derivative_majorant_convolution {M D : ℝ} (n k : ℕ) (hk : k ≤ n) :
    (n.choose k:ℝ)*hillDerivativeMajorant M D k*hillDerivativeMajorant M D (n-k)=
      (n.factorial:ℝ)*M^2*D^n := by
  have hc : (n.choose k:ℝ)*(k.factorial:ℝ)*((n-k).factorial:ℝ)=(n.factorial:ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hp : D^k*D^(n-k)=D^n := by rw [← pow_add,Nat.add_sub_of_le hk]
  unfold hillDerivativeMajorant
  calc
    _ = ((n.choose k:ℝ)*(k.factorial:ℝ)*((n-k).factorial:ℝ))*M^2*(D^k*D^(n-k)) := by ring
    _ = _ := by rw [hc,hp]

theorem hill_derivative_majorant_successor (M D : ℝ) (n : ℕ) :
    hillDerivativeMajorant M D (n+1) = ((n+1:ℕ):ℝ)*(n.factorial:ℝ)*M*D^n*D := by
  simp only [hillDerivativeMajorant,Nat.factorial_succ,Nat.cast_mul,pow_succ]
  ring

theorem hill_quad_product_derivative_bound {f g : ℝ → ℝ} (hf : HillSmooth f) (hg : HillSmooth g)
    {M D : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D) (n : ℕ) (t : ℝ)
    (h1 : ∀ k ≤ n, |iteratedDeriv k f t| ≤ hillDerivativeMajorant M D k)
    (h2 : ∀ k ≤ n, |iteratedDeriv k g t| ≤ hillDerivativeMajorant M D k) :
    |iteratedDeriv n (fun x => f x*g x) t| ≤ ((n+1:ℕ):ℝ)*(n.factorial:ℝ)*M^2*D^n := by
  rw [iteratedDeriv_fun_mul ((hill_smooth_iff_all f).mp hf n).contDiffAt
    ((hill_smooth_iff_all g).mp hg n).contDiffAt]
  calc
    _ ≤ ∑ k ∈ Finset.range (n+1), |(n.choose k:ℝ)*iteratedDeriv k f t*iteratedDeriv (n-k) g t| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range (n+1), (n.factorial:ℝ)*M^2*D^n := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' : k ≤ n := by have hh := Finset.mem_range.mp hk; omega
      rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (n.choose k:ℝ))]
      calc
        _ ≤ (n.choose k:ℝ)*hillDerivativeMajorant M D k*hillDerivativeMajorant M D (n-k) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left (h1 k hk') (by positivity)
          · exact h2 (n-k) (Nat.sub_le _ _)
          · exact abs_nonneg _
          · exact mul_nonneg (by positivity) (hill_derivative_majorant_nonnegative hM hD k)
        _ = _ := hill_derivative_majorant_convolution n k hk'
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring

theorem hill_quad_linear_majorant {M D : ℝ} (hM : 1 ≤ M) (hD : 0 ≤ D) (n : ℕ) :
    hillDerivativeMajorant M D n ≤ ((n+1:ℕ):ℝ)*(n.factorial:ℝ)*M^2*D^n := by
  have hn : (1:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ n+1 by omega)
  have hm : M ≤ M^2 := by nlinarith only [hM,mul_nonneg (show 0 ≤ M by linarith) (show 0 ≤ M-1 by linarith)]
  have hh : M ≤ ((n+1:ℕ):ℝ)*M^2 := hm.trans (le_mul_of_one_le_left (sq_nonneg M) hn)
  unfold hillDerivativeMajorant
  calc
    _ = M*((n.factorial:ℝ)*D^n) := by ring
    _ ≤ (((n+1:ℕ):ℝ)*M^2)*((n.factorial:ℝ)*D^n) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by ring

theorem hill_quad_expression_derivative_bound {ι κ : Type*} [Fintype κ]
    (u : ι → ℝ → ℝ) (hu : ∀ i, HillSmooth (u i)) (e : HillQuadraticExpr ι κ)
    {M D : ℝ} (hM : 1 ≤ M) (hD : 0 ≤ D) (n : ℕ) (t : ℝ)
    (hb : ∀ i k, k ≤ n → |iteratedDeriv k (u i) t| ≤ hillDerivativeMajorant M D k) :
    |iteratedDeriv n (hillQuadValue u e) t| ≤ hillQuadBudget e*(((n+1:ℕ):ℝ)*(n.factorial:ℝ)*M^2*D^n) := by
  induction e with
  | linear c i =>
    simp only [hillQuadValue,hillQuadBudget,iteratedDeriv_const_mul_field,abs_mul]
    exact mul_le_mul_of_nonneg_left ((hb i n le_rfl).trans (hill_quad_linear_majorant hM hD n)) (abs_nonneg _)
  | quadratic c i j =>
    simp only [hillQuadValue,hillQuadBudget,iteratedDeriv_const_mul_field,abs_mul]
    exact mul_le_mul_of_nonneg_left (hill_quad_product_derivative_bound (hu i) (hu j)
      (by linarith) hD n t (hb i) (hb j)) (abs_nonneg _)
  | add a b ha hb' =>
    simp only [hillQuadValue,hillQuadBudget]
    rw [iteratedDeriv_fun_add ((hill_smooth_iff_all _).mp (hill_quad_value_smooth u hu a) n).contDiffAt
      ((hill_smooth_iff_all _).mp (hill_quad_value_smooth u hu b) n).contDiffAt,add_mul]
    exact (abs_add_le _ _).trans (add_le_add ha hb')
  | sum a ha =>
    simp only [hillQuadValue,hillQuadBudget]
    rw [iteratedDeriv_fun_sum (fun k _ => ((hill_smooth_iff_all _).mp (hill_quad_value_smooth u hu (a k)) n).contDiffAt),Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun k _ => ha k))

theorem hill_quadratic_ode_derivative_majorant {ι κ : Type*} [Fintype κ]
    (u : ι → ℝ → ℝ) (e : ι → HillQuadraticExpr ι κ)
    (hu : ∀ i, HillSmooth (u i)) (he : ∀ i t, HasDerivAt (u i) (hillQuadValue u (e i) t) t)
    {M C D : ℝ} (hM : 1 ≤ M) (hD : 0 ≤ D) (hDC : C*M ≤ D)
    (hbudget : ∀ i, hillQuadBudget (e i) ≤ C) (t : ℝ) (hinit : ∀ i, |u i t| ≤ M) :
    ∀ n i, |iteratedDeriv n (u i) t| ≤ hillDerivativeMajorant M D n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i
    cases n with
    | zero => simpa [hillDerivativeMajorant] using hinit i
    | succ n =>
      have hh : deriv (u i)=hillQuadValue u (e i) := funext (fun x => (he i x).deriv)
      rw [iteratedDeriv_succ',hh]
      have hb := hill_quad_expression_derivative_bound u hu (e i) hM hD n t
        (fun j k hk => ih k (by omega) j)
      apply hb.trans
      have hfactor : 0 ≤ ((n+1:ℕ):ℝ)*(n.factorial:ℝ)*M^2*D^n := by positivity
      calc
        _ ≤ C*(((n+1:ℕ):ℝ)*(n.factorial:ℝ)*M^2*D^n) := mul_le_mul_of_nonneg_right (hbudget i) hfactor
        _ = (((n+1:ℕ):ℝ)*(n.factorial:ℝ)*M*D^n)*(C*M) := by ring
        _ ≤ (((n+1:ℕ):ℝ)*(n.factorial:ℝ)*M*D^n)*D := mul_le_mul_of_nonneg_left hDC (by positivity)
        _ = _ := (hill_derivative_majorant_successor M D n).symm

end SAP

namespace SAP
open Polynomial

/-! Local factorial bounds imply analyticity by Taylor's theorem and
absolute convergence. Both the radius and the bounds are obtained below. -/

theorem hill_taylor_coefficient_bound {f : ℝ → ℝ} {M D t x : ℝ} 
    (n : ℕ) (hb : |iteratedDeriv n f t| ≤ hillDerivativeMajorant M D n) :
    |iteratedDeriv n f t/(n.factorial:ℝ)*(x-t)^n| ≤ M*(D*|x-t|)^n := by
  have hn : (0:ℝ) < (n.factorial:ℝ) := by positivity
  rw [abs_mul,abs_div,abs_of_pos hn,abs_pow,mul_pow]
  have hh : |iteratedDeriv n f t|/(n.factorial:ℝ) ≤ M*D^n := by
    apply (div_le_iff₀ hn).mpr
    unfold hillDerivativeMajorant at hb
    linarith only [hb,show (n.factorial:ℝ)*M*D^n=M*D^n*(n.factorial:ℝ) by ring]
  calc
    _ ≤ M*D^n*|x-t|^n := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by ring

theorem hill_taylor_partial_sum_identity {f : ℝ → ℝ} (hf : HillSmooth f)
    {t x : ℝ} (hne : t≠x) (n : ℕ) :
    taylorWithinEval f n (uIcc t x) t x =
      ∑ k ∈ Finset.range (n+1), iteratedDeriv k f t/(k.factorial:ℝ)*(x-t)^k := by
  rw [taylor_within_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
    ((hill_smooth_iff_all f).mp hf k).contDiffAt (left_mem_uIcc : t∈uIcc t x)]
  simp only [smul_eq_mul,div_eq_mul_inv]
  ring

theorem hill_uIcc_abs_sub_le {t x y : ℝ} (hy : y∈uIcc t x) : |y-t| ≤ |x-t| := by
  change min t x ≤ y ∧ y ≤ max t x at hy
  rcases le_total t x with h | h
  · rw [min_eq_left h,max_eq_right h] at hy
    rw [abs_of_nonneg (sub_nonneg.mpr hy.1),abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [hy.2]
  · rw [min_eq_right h,max_eq_left h] at hy
    rw [abs_of_nonpos (sub_nonpos.mpr hy.2),abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [hy.1]

theorem hill_taylor_factorial_remainder {f : ℝ → ℝ} (hf : HillSmooth f)
    {M D t x : ℝ} (hne : t≠x)
    (hb : ∀ y∈uIcc t x, ∀ n, |iteratedDeriv n f y| ≤ hillDerivativeMajorant M D n) (n : ℕ) :
    |f x-∑ k ∈ Finset.range (n+1), iteratedDeriv k f t/(k.factorial:ℝ)*(x-t)^k| ≤ M*(D*|x-t|)^(n+1) := by
  have hs : ContDiffOn ℝ ((↑n : WithTop ENat)+1) f (uIcc t x) := by
    have hh : ContDiffOn ℝ (↑(n+1):WithTop ENat) f (uIcc t x) :=
      ((hill_smooth_iff_all f).mp hf (n+1)).contDiffOn
    simpa only [Nat.cast_succ] using hh
  obtain ⟨y,hy,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne hs
  rw [← hill_taylor_partial_sum_identity hf hne n,he]
  have hy' : y∈uIcc t x := ⟨hy.1.le,hy.2.le⟩
  have hh := hill_taylor_coefficient_bound (n+1) (hb y hy' (n+1)) (t:=y) (x:=y+(x-t))
  have harg : y+(x-t)-y=x-t := by ring
  rw [harg] at hh
  calc
    _ = |iteratedDeriv (n+1) f y/((n+1).factorial:ℝ)*(x-t)^(n+1)| := by congr 1; ring
    _ ≤ _ := hh

theorem hill_factorial_series_hasSum {f : ℝ → ℝ} (hf : HillSmooth f)
    {M D t x : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D) (hsmall : D*|x-t| < 1)
    (hb : ∀ y∈uIcc t x, ∀ n, |iteratedDeriv n f y| ≤ hillDerivativeMajorant M D n) :
    HasSum (fun n : ℕ => iteratedDeriv n f t/(n.factorial:ℝ)*(x-t)^n) (f x) := by
  let a : ℕ → ℝ := fun n => iteratedDeriv n f t/(n.factorial:ℝ)*(x-t)^n
  have hratio : 0 ≤ D*|x-t| := mul_nonneg hD (abs_nonneg _)
  have hs : Summable a := ((summable_geometric_of_lt_one hratio hsmall).mul_left M).of_norm_bounded (fun n => by
    change ‖iteratedDeriv n f t/(n.factorial:ℝ)*(x-t)^n‖ ≤ M*(D*|x-t|)^n
    rw [Real.norm_eq_abs]
    exact hill_taylor_coefficient_bound n (hb t left_mem_uIcc n))
  apply hs.hasSum_iff_tendsto_nat.mpr
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hlim : Tendsto (fun n : ℕ => M*(D*|x-t|)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hratio hsmall)
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => dist_nonneg)) _ hlim
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  rw [dist_eq_norm,Real.norm_eq_abs,abs_sub_comm]
  by_cases he : t=x
  · subst x
    have hh : ∑ i ∈ Finset.range (k+1), a i = f t := by
      rw [Finset.sum_eq_single 0]
      · simp [a]
      · intro i _ hi
        simp [a,zero_pow hi]
      · simp
    rw [hh,sub_self,abs_zero]
    positivity
  · exact hill_taylor_factorial_remainder hf he hb k

theorem hill_analytic_of_local_factorial_bound {f : ℝ → ℝ} (hf : HillSmooth f)
    (t : ℝ) {M D r : ℝ} (hM : 0 ≤ M) (hD : 0 < D) (hr : 0 < r)
    (hb : ∀ y : ℝ, |y-t| < r → ∀ n, |iteratedDeriv n f y| ≤ hillDerivativeMajorant M D n) :
    AnalyticAt ℝ f t := by
  let p := FormalMultilinearSeries.ofScalars ℝ (fun n => iteratedDeriv n f t/(n.factorial:ℝ))
  refine ⟨p,hasFPowerSeriesAt_iff'.mpr ?_⟩
  have hh : ∀ᶠ x : ℝ in 𝓝 t, x∈Metric.ball t (min r (1/D)) :=
    Metric.ball_mem_nhds _ (lt_min hr (by positivity))
  filter_upwards [hh] with x hx
  have hx' : |x-t| < min r (1/D) := by simpa only [Metric.mem_ball,Real.dist_eq] using hx
  have hxr : |x-t| < r := hx'.trans_le (min_le_left _ _)
  have hxs : D*|x-t| < 1 := by
    have h := (lt_div_iff₀ hD).mp (hx'.trans_le (min_le_right _ _))
    simpa only [mul_comm] using h
  have hseg : ∀ y∈uIcc t x, ∀ n, |iteratedDeriv n f y| ≤ hillDerivativeMajorant M D n :=
    fun y hy => hb y ((hill_uIcc_abs_sub_le hy).trans_lt hxr)
  have hsum := hill_factorial_series_hasSum hf hM hD.le hxs hseg
  simpa only [p,FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul,mul_comm] using hsum

theorem hill_finite_family_local_bound {ι : Type*} [Fintype ι]
    (u : ι → ℝ → ℝ) (hu : ∀ i, Continuous (u i)) (t : ℝ) :
    ∃ M r : ℝ, 1 ≤ M ∧ 0 < r ∧ ∀ y : ℝ, |y-t| < r → ∀ i, |u i y| ≤ M := by
  classical
  let s : ℝ → ℝ := fun y => ∑ i, |u i y|
  have hs : Continuous s := continuous_finsetSum _ (fun i _ => (hu i).abs)
  let M := 1+s t
  have hs0 : 0 ≤ s t := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hM : 1 ≤ M := by dsimp [M]; linarith only [hs0]
  have hh : ∀ᶠ y : ℝ in 𝓝 t, s y < M := hs.continuousAt (Iio_mem_nhds (by dsimp [M]; linarith))
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp hh
  refine ⟨M,r,hM,hr,?_⟩
  intro y hy i
  have hsum : |u i y| ≤ s y := Finset.single_le_sum (fun j _ => abs_nonneg (u j y)) (Finset.mem_univ i)
  exact hsum.trans (le_of_lt (hball (y:=y) (by simpa only [Real.dist_eq] using hy)))

theorem hill_quadratic_ode_analytic {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : ι → ℝ → ℝ) (e : ι → HillQuadraticExpr ι κ)
    (hu : ∀ i, HillSmooth (u i)) (he : ∀ i t, HasDerivAt (u i) (hillQuadValue u (e i) t) t)
    (i : ι) (t : ℝ) : AnalyticAt ℝ (u i) t := by
  classical
  obtain ⟨M,r,hM,hr,hb⟩ := hill_finite_family_local_bound u (fun i => (hu i).continuous) t
  let C := ∑ j, hillQuadBudget (e j)
  have hC : 0 ≤ C := Finset.sum_nonneg (fun j _ => hill_quad_budget_nonnegative (e j))
  let D := 1+C*M
  have hD : 0 < D := by dsimp [D]; nlinarith only [mul_nonneg hC (show 0 ≤ M by linarith)]
  have hDC : C*M ≤ D := by dsimp [D]; linarith
  have hbudget (j : ι) : hillQuadBudget (e j) ≤ C :=
    Finset.single_le_sum (fun k _ => hill_quad_budget_nonnegative (e k)) (Finset.mem_univ j)
  apply hill_analytic_of_local_factorial_bound (hu i) t (show 0 ≤ M by linarith) hD hr
  intro y hy n
  exact hill_quadratic_ode_derivative_majorant u e hu he hM hD.le hDC hbudget y (hb y hy) n i

/-! The concrete sample system is encoded in the quadratic expression
language.  The left indices are q and dq, the right indices are p,g,j. -/
abbrev HillSampleIndex (m : ℕ) := Bool ⊕ (Fin 3 × Fin (2*m+1+1))

noncomputable def hillSampleState {m : ℕ} (q dq : ℝ → ℝ)
    (p g j : ℝ → Fin (2*m+1+1) → ℝ) : HillSampleIndex m → ℝ → ℝ
  | .inl false => q
  | .inl true => dq
  | .inr (k,i) => if k=0 then (fun t => p t i) else if k=1 then (fun t => g t i) else (fun t => j t i)

noncomputable def hillSampleRhs (m : ℕ) : HillSampleIndex m → HillQuadraticExpr (HillSampleIndex m) (Fin (2*m+1+1))
  | .inl false => .linear 1 (.inl true)
  | .inl true => .sum (fun i => .add
      (.quadratic (-2*hillTraceWeight m i) (.inr (1,i)) (.inr (1,i)))
      (.quadratic (-2*hillTraceWeight m i) (.inr (0,i)) (.inr (2,i))))
  | .inr (k,i) => if k=0 then .linear 1 (.inr (1,i)) else if k=1 then .linear 1 (.inr (2,i)) else
      .add (.linear (-4*hillTraceNode m i) (.inr (1,i)))
        (.add (.quadratic (-4) (.inl false) (.inr (1,i)))
          (.quadratic (-2) (.inl true) (.inr (0,i))))

theorem hill_sample_state_smooth {m : ℕ} {q dq : ℝ → ℝ}
    {p g j : ℝ → Fin (2*m+1+1) → ℝ}
    (hq : HillSmooth q) (hdq : HillSmooth dq)
    (hs : ∀ i, HillSmooth (fun t => p t i) ∧ HillSmooth (fun t => g t i) ∧ HillSmooth (fun t => j t i)) :
    ∀ a, HillSmooth (hillSampleState q dq p g j a) := by
  intro a
  rcases a with b | ⟨k,i⟩
  · cases b
    · exact hq
    · exact hdq
  · fin_cases k
    · simpa [hillSampleState] using (hs i).1
    · simpa [hillSampleState] using (hs i).2.1
    · simpa [hillSampleState] using (hs i).2.2

theorem hill_sample_rhs_exact {m : ℕ} {q dq : ℝ → ℝ}
    {p g j : ℝ → Fin (2*m+1+1) → ℝ}
    (hqd : ∀ t, HasDerivAt q (dq t) t)
    (hdqd : ∀ t, HasDerivAt dq (-(∑ i, 2*hillTraceWeight m i*((g t i)^2+p t i*j t i))) t)
    (h1 : ∀ i t, HasDerivAt (fun x => p x i) (g t i) t)
    (h2 : ∀ i t, HasDerivAt (fun x => g x i) (j t i) t)
    (h3 : ∀ i t, HasDerivAt (fun x => j x i) (-(4*(hillTraceNode m i+q t)*g t i+2*dq t*p t i)) t) :
    ∀ a t, HasDerivAt (hillSampleState q dq p g j a)
      (hillQuadValue (hillSampleState q dq p g j) (hillSampleRhs m a) t) t := by
  intro a t
  rcases a with b | ⟨k,i⟩
  · cases b
    · simpa [hillSampleState,hillSampleRhs,hillQuadValue] using hqd t
    · change HasDerivAt dq (hillQuadValue (hillSampleState q dq p g j) (hillSampleRhs m (.inl true)) t) t
      apply (hdqd t).congr_deriv
      simp only [hillSampleRhs,hillQuadValue]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp [hillSampleState]
      ring
  · fin_cases k
    · simpa [hillSampleState,hillSampleRhs,hillQuadValue] using h1 i t
    · simpa [hillSampleState,hillSampleRhs,hillQuadValue] using h2 i t
    · apply (h3 i t).congr_deriv
      simp [hillSampleState,hillSampleRhs,hillQuadValue]
      ring

theorem hill_gapless_automatic_analytic {q : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hb : Ici (0:ℝ) ⊆ hillRealSpectrum hq) : ∀ t, AnalyticAt ℝ q t := by
  obtain ⟨m,_,dq,p,g,j,hqS,hdqS,hS,_,hqd,hdqd,h1,h2,h3⟩ := hill_gapless_quadratic_ode hL hq hp hb
  intro t
  exact hill_quadratic_ode_analytic (hillSampleState q dq p g j) (hillSampleRhs m)
    (hill_sample_state_smooth hqS hdqS hS) (hill_sample_rhs_exact hqd hdqd h1 h2 h3) (.inl false) t

end SAP

#print axioms SAP.hill_positive_elliptic_energy_exists
#print axioms SAP.hill_closed_resonance_band_neighborhood
#print axioms SAP.hill_no_positive_simple_edge_band_open
#print axioms SAP.hill_no_positive_simple_edge_gapless
#print axioms SAP.hill_gapless_iff_no_positive_simple_edge
#print axioms SAP.hill_gapless_iff_endpoint_certificate
#print axioms SAP.hill_gapless_iff_positive_endpoint_polynomial
#print axioms SAP.hill_inverse_discriminant_factor
#print axioms SAP.hill_inverse_endpoint_canonical_pure
#print axioms SAP.hill_inverse_endpoint_canonical_continuous
#print axioms SAP.hill_trace_sample_square
#print axioms SAP.hill_trace_sample_product
#print axioms SAP.hill_trace_sample_recovery
#print axioms SAP.hill_trace_sample_first_jet
#print axioms SAP.hill_trace_sample_second_jet
#print axioms SAP.hill_gapless_quadratic_ode
#print axioms SAP.hill_quad_budget_nonnegative
#print axioms SAP.hill_quad_value_smooth
#print axioms SAP.hill_derivative_majorant_nonnegative
#print axioms SAP.hill_derivative_majorant_convolution
#print axioms SAP.hill_derivative_majorant_successor
#print axioms SAP.hill_quad_product_derivative_bound
#print axioms SAP.hill_quad_linear_majorant
#print axioms SAP.hill_quad_expression_derivative_bound
#print axioms SAP.hill_quadratic_ode_derivative_majorant
#print axioms SAP.hill_taylor_coefficient_bound
#print axioms SAP.hill_taylor_partial_sum_identity
#print axioms SAP.hill_uIcc_abs_sub_le
#print axioms SAP.hill_taylor_factorial_remainder
#print axioms SAP.hill_factorial_series_hasSum
#print axioms SAP.hill_analytic_of_local_factorial_bound
#print axioms SAP.hill_finite_family_local_bound
#print axioms SAP.hill_quadratic_ode_analytic
#print axioms SAP.hill_sample_state_smooth
#print axioms SAP.hill_sample_rhs_exact
#print axioms SAP.hill_gapless_automatic_analytic


namespace SAP
open Polynomial

/-! S284: consolidated admissibility theorem. Every statement concerns
an actual Hill operator, not an abstract assigned spectral curve. -/

def HillSAPCanonicalPure {q : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hq : Continuous q) (hp : Function.Periodic q L) : Prop :=
  ∀ E : ℝ, 0 < E →
    let F := hillEnergyFrame q L hL hq hp E
    let C := hillCanonicalCovariance hL hq hp E
    QuantumCovariance (F.y L) (F.z L) (F.p L) (F.r L) C.1 C.2.1 C.2.2 ∧
      C.1*C.2.2-C.2.1^2=1/4

def HillSAPEndpointData {q : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hq : Continuous q) (hp : Function.Periodic q L) : Prop :=
  ∃ A : Finset ℝ, (∀ E, E∈A ↔ HillSimpleEdge hL hq hp E) ∧ ∀ e∈A, e ≤ 0

def HillSAPPositivePolynomial {q : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hq : Continuous q) (hp : Function.Periodic q L) : Prop :=
  ∃ R : ℝ[X], R.Monic ∧ (∀ E : ℝ, R.eval E=0 ↔ HillSimpleEdge hL hq hp E) ∧
    ∀ E : ℝ, 0 < E → 0 < R.eval E

theorem hill_sap_complex_halfline_iff {q : ℝ → ℝ} (hq : Continuous q) :
    (∀ E : ℝ, 0 ≤ E → (E:ℂ)∈hillComplexSpectrum hq) ↔
      Ici (0:ℝ) ⊆ hillRealSpectrum hq := by
  constructor
  · intro h E hE
    have hh := h E hE
    change ¬ HillComplexResolvent hq (E:ℂ) at hh
    rw [hill_complex_real_resolvent_iff] at hh
    exact hh
  · intro h E hE
    have hh := h (show E∈Ici (0:ℝ) from hE)
    change ¬ HillComplexResolvent hq (E:ℂ)
    rw [hill_complex_real_resolvent_iff]
    exact hh

theorem hill_sap_positive_covariance_iff {q : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hq : Continuous q) (hp : Function.Periodic q L) :
    (∀ E : ℝ, 0 < E →
      let F := hillEnergyFrame q L hL hq hp E
      ∃ U V W : ℝ, QuantumCovariance (F.y L) (F.z L) (F.p L) (F.r L) U V W) ↔
    Ici (0:ℝ) ⊆ hillRealSpectrum hq := by
  constructor
  · intro h
    rw [hill_real_spectrum_eq_discriminant hq hp hL]
    have hc : IsClosed {E : ℝ | (hillEnergyTrace q L hL hq hp E)^2 ≤ 4} :=
      isClosed_le ((hill_energy_trace_continuous hL hq hp).pow 2) continuous_const
    have hh : Ioi (0:ℝ) ⊆ {E : ℝ | (hillEnergyTrace q L hL hq hp E)^2 ≤ 4} := by
      intro E hE
      let F := hillEnergyFrame q L hL hq hp E
      obtain ⟨U,V,W,hC⟩ := h E hE
      change (F.y L+F.r L)^2 ≤ 4
      by_contra! hbad
      solve_by_elim [hill_hyperbolic_no_covariance,hyperbolic_trace_obstruction,hill_frame_det]
    have ht := closure_minimal hh hc
    rw [closure_Ioi] at ht
    exact ht
  · intro hb E hE
    let C := hillCanonicalCovariance hL hq hp E
    exact ⟨C.1,C.2.1,C.2.2,(hill_canonical_positive_pure hL hq hp hb hE).1⟩

theorem hill_sap_canonical_iff {q : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hq : Continuous q) (hp : Function.Periodic q L) :
    HillSAPCanonicalPure hL hq hp ↔ Ici (0:ℝ) ⊆ hillRealSpectrum hq := by
  constructor
  · intro hc
    apply (hill_sap_positive_covariance_iff hL hq hp).mp
    intro E hE
    let C := hillCanonicalCovariance hL hq hp E
    exact ⟨C.1,C.2.1,C.2.2,(hc E hE).1⟩
  · intro hb E hE
    exact hill_canonical_positive_pure hL hq hp hb hE

theorem hill_sap_endpoint_iff {q : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hq : Continuous q) (hp : Function.Periodic q L) :
    HillSAPCanonicalPure hL hq hp ↔ HillSAPEndpointData hL hq hp :=
  (hill_sap_canonical_iff hL hq hp).trans (hill_gapless_iff_endpoint_certificate hL hq hp)

theorem hill_sap_polynomial_iff {q : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hq : Continuous q) (hp : Function.Periodic q L) :
    HillSAPCanonicalPure hL hq hp ↔ HillSAPPositivePolynomial hL hq hp :=
  (hill_sap_canonical_iff hL hq hp).trans (hill_gapless_iff_positive_endpoint_polynomial hL hq hp)

theorem hill_sap_canonical_continuous {q : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hc : HillSAPCanonicalPure hL hq hp) :
    ContinuousOn (hillCanonicalCovariance hL hq hp) (Ioi 0) :=
  hill_canonical_positive_continuous hL hq hp ((hill_sap_canonical_iff hL hq hp).mp hc)

theorem hill_sap_canonical_analytic {q : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hc : HillSAPCanonicalPure hL hq hp) : ∀ t, AnalyticAt ℝ q t :=
  hill_gapless_automatic_analytic hL hq hp ((hill_sap_canonical_iff hL hq hp).mp hc)

theorem hill_sap_canonical_radial {q : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hc : HillSAPCanonicalPure hL hq hp) :
    let C := hillCanonicalCovariance hL hq hp
    ∃ r : ℝ, 0 < r ∧ IntegrableOn (fun k => k^2*(C (k^2)).1) (Ioo 0 r) ∧
      IntegrableOn (fun k => k^2*(C (k^2)).2.1) (Ioo 0 r) ∧
      IntegrableOn (fun k => k^2*(C (k^2)).2.2) (Ioo 0 r) :=
  hill_canonical_infrared_radial_integrable hL hq hp ((hill_sap_canonical_iff hL hq hp).mp hc)

/-- Main equivalence with exact spectral endpoints, including the complex
Hilbert-space realization. The last line is not a Hadamard assertion. -/
theorem hill_sap_main_equivalence {q : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hq : Continuous q) (hp : Function.Periodic q L) :
    (HillSAPCanonicalPure hL hq hp ↔ Ici (0:ℝ) ⊆ hillRealSpectrum hq) ∧
    (HillSAPCanonicalPure hL hq hp ↔ ∀ E : ℝ, 0 ≤ E → (E:ℂ)∈hillComplexSpectrum hq) ∧
    (HillSAPCanonicalPure hL hq hp ↔ HillSAPEndpointData hL hq hp) ∧
    (HillSAPCanonicalPure hL hq hp ↔ HillSAPPositivePolynomial hL hq hp) ∧
    IsSelfAdjoint (hillComplexL2Map hq) := by
  exact ⟨hill_sap_canonical_iff hL hq hp,
    (hill_sap_canonical_iff hL hq hp).trans (hill_sap_complex_halfline_iff hq).symm,
    hill_sap_endpoint_iff hL hq hp,hill_sap_polynomial_iff hL hq hp,
    hill_complex_l2_selfadjoint hq hp hL⟩

/-- Regularity and the full commuting differential expression as conclusions
of the physical certificate, without presupposing differentiability. -/
theorem hill_sap_main_integrability {q : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hc : HillSAPCanonicalPure hL hq hp) :
    (∀ t, AnalyticAt ℝ q t) ∧ HillSmooth q ∧
    ∃ (A : Finset ℝ) (m : ℕ) (P : ℝ → ℝ[X]),
      (∀ E, E∈A ↔ HillSimpleEdge hL hq hp E) ∧ (∀ e∈A, e ≤ 0) ∧
      A.card=2*m+1 ∧ (∀ t, (P t).Monic ∧ (P t).natDegree=m) ∧
      (∀ j : ℕ, HillSmooth (fun t => (P t).coeff j)) ∧
      ∀ u : ℝ → ℝ, HillSmooth u →
        HillSmooth (hillLaxA m q P u) ∧
        hillLaxL q (hillLaxA m q P u)=hillLaxA m q P (hillLaxL q u) ∧
        hillLaxA m q P (hillLaxA m q P u)=
          (fun t => -hillLaxPolynomial q (hillEndpointPolynomial A) u t) := by
  have hb := (hill_sap_canonical_iff hL hq hp).mp hc
  obtain ⟨hs,A,m,P,hA,hcard,hP,hcoeff,hLax⟩ := hill_gapless_automatic_lax_square hL hq hp hb
  refine ⟨hill_gapless_automatic_analytic hL hq hp hb,hs,A,m,P,hA,?_,hcard,hP,hcoeff,hLax⟩
  intro e he
  exact le_of_not_gt (fun h => (hill_gapless_iff_no_positive_simple_edge hL hq hp).mp hb e h ((hA e).mp he))

end SAP

namespace SAP

/-! Actual graph-resolvent calculus. A graph is a submodule of H × H;
no totalization of an unbounded operator is used. -/
section GraphResolvents
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

def HillGraphInverse (G : Submodule ℂ (H × H)) (z : ℂ) (B : H →L[ℂ] H) : Prop :=
  (∀ f, (B f,f+z • B f)∈G) ∧ (∀ p∈G, B (p.2-z • p.1)=p.1)

theorem hill_graph_inverse_unique {G : Submodule ℂ (H × H)} {z : ℂ}
    {B C : H →L[ℂ] H} (hB : HillGraphInverse G z B) (hC : HillGraphInverse G z C) : B=C := by
  ext f
  have h := hB.2 _ (hC.1 f)
  change B (f+z • C f-z • C f)=C f at h
  simpa only [add_sub_cancel_right] using h

theorem hill_graph_inverse_graph_iff {G : Submodule ℂ (H × H)} {z : ℂ}
    {B : H →L[ℂ] H} (hB : HillGraphInverse G z B) (x y : H) :
    (x,y)∈G ↔ B (y-z • x)=x := by
  constructor
  · exact fun h => hB.2 (x,y) h
  · intro h
    have hh := hB.1 (y-z • x)
    rw [h,sub_add_cancel] at hh
    exact hh

theorem hill_graph_inverse_range {G : Submodule ℂ (H × H)} {z : ℂ}
    {B : H →L[ℂ] H} (hB : HillGraphInverse G z B) :
    Set.range B = {x : H | ∃ y : H, (x,y)∈G} := by
  ext x
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨f+z • B f,hB.1 f⟩
  · rintro ⟨y,hy⟩
    exact ⟨y-z • x,hB.2 (x,y) hy⟩

theorem hill_graph_inverse_injective {G : Submodule ℂ (H × H)} {z : ℂ}
    {B : H →L[ℂ] H} (hB : HillGraphInverse G z B)
    (hv : ∀ y : H, ((0:H),y)∈G → y=0) : Function.Injective B := by
  intro f g h
  have hh : (B (f-g),f-g+z • B (f-g))∈G := hB.1 (f-g)
  rw [map_sub,h,sub_self,smul_zero,add_zero] at hh
  exact sub_eq_zero.mp (hv _ hh)

theorem hill_graph_inverse_closed {G : Submodule ℂ (H × H)} {z : ℂ}
    {B : H →L[ℂ] H} (hB : HillGraphInverse G z B) : IsClosed (↑G : Set (H × H)) := by
  have he : (↑G : Set (H × H)) = {p | B (p.2-z • p.1)=p.1} := by
    ext p
    exact hill_graph_inverse_graph_iff hB p.1 p.2
  rw [he]
  exact isClosed_eq (B.continuous.comp (continuous_snd.sub (continuous_fst.const_smul z))) continuous_fst

theorem hill_graph_inverse_difference {G : Submodule ℂ (H × H)} {z w : ℂ}
    {B C : H →L[ℂ] H} (hB : HillGraphInverse G z B) (hC : HillGraphInverse G w C) (f : H) :
    B f-C f=(z-w) • B (C f) := by
  have h := hB.2 _ (hC.1 f)
  change B (f+w • C f-z • C f)=C f at h
  rw [map_sub,map_add,map_smul,map_smul] at h
  calc
    B f-C f = B f-(B f+w • B (C f)-z • B (C f)) := congrArg (fun x => B f-x) h.symm
    _ = (z-w) • B (C f) := by rw [sub_smul]; abel

theorem hill_graph_inverse_commute {G : Submodule ℂ (H × H)} {z w : ℂ}
    {B C : H →L[ℂ] H} (hB : HillGraphInverse G z B) (hC : HillGraphInverse G w C) :
    ∀ f, B (C f)=C (B f) := by
  intro f
  by_cases he : z=w
  · subst w
    rw [hill_graph_inverse_unique hB hC]
  · have h1 := hill_graph_inverse_difference hB hC f
    have h2 := hill_graph_inverse_difference hC hB f
    have h3 : (z-w) • B (C f)=(z-w) • C (B f) := by
      rw [← h1,show z-w= -(w-z) by ring,neg_smul,← h2,neg_sub]
    have h4 := congrArg (fun x : H => (z-w)⁻¹ • x) h3
    simpa only [smul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr he),one_smul] using h4

/-- Commutation of bounded operators with the actual graph is equivalent
 to commutation with one genuine resolvent, not just with a formal expression. -/
theorem hill_graph_preservation_iff_resolvent {G : Submodule ℂ (H × H)} {z : ℂ}
    {B : H →L[ℂ] H} (hB : HillGraphInverse G z B) (T : H →L[ℂ] H) :
    (∀ p∈G, (T p.1,T p.2)∈G) ↔ ∀ f, T (B f)=B (T f) := by
  constructor
  · intro h f
    have hh := hB.2 _ (h (B f,f+z • B f) (hB.1 f))
    change B (T (f+z • B f)-z • T (B f))=T (B f) at hh
    simpa only [map_add,map_smul,add_sub_cancel_right] using hh.symm
  · intro h p hp
    apply (hill_graph_inverse_graph_iff hB _ _).mpr
    rw [← map_smul,← map_sub,← h,hB.2 p hp]

theorem hill_graph_inverse_cross_commute {G K : Submodule ℂ (H × H)} {z w : ℂ}
    {B C : H →L[ℂ] H} (hB : HillGraphInverse G z B) (_hC : HillGraphInverse K w C)
    (h : ∀ p∈G, (C p.1,C p.2)∈G) : ∀ f, B (C f)=C (B f) :=
  fun f => ((hill_graph_preservation_iff_resolvent hB C).mp h f).symm

/-- Resolvent commutation is the strong-commutation criterion for two
selfadjoint realizations. This predicate includes actual two-sided inverses. -/
def HillStrongGraphCommutes (G K : Submodule ℂ (H × H)) : Prop :=
  ∀ z w : ℂ, z.im≠0 → w.im≠0 →
    ∃ B C : H →L[ℂ] H, HillGraphInverse G z B ∧ HillGraphInverse K w C ∧
      ∀ f, B (C f)=C (B f)

theorem hill_strong_graph_commutes_symm {G K : Submodule ℂ (H × H)}
    (h : HillStrongGraphCommutes G K) : HillStrongGraphCommutes K G := by
  intro z w hz hw
  obtain ⟨B,C,hB,hC,hc⟩ := h w z hw hz
  exact ⟨C,B,hC,hB,fun f => (hc f).symm⟩

theorem hill_strong_graph_commutes_self (G : Submodule ℂ (H × H))
    (h : ∀ z : ℂ, z.im≠0 → ∃ B : H →L[ℂ] H, HillGraphInverse G z B) :
    HillStrongGraphCommutes G G := by
  intro z w hz hw
  obtain ⟨B,hB⟩ := h z hz
  obtain ⟨C,hC⟩ := h w hw
  exact ⟨B,C,hB,hC,hill_graph_inverse_commute hB hC⟩

/-- Extend the exact algebraic commutator from the image of the joint
shifted core. The density needed here is strictly stronger than ordinary
core density; it must be independently established for a differential pair. -/
theorem hill_joint_shift_dense_commutes {G K : Submodule ℂ (H × H)}
    (D : Submodule ℂ H) (S T : D →ₗ[ℂ] D) {z w : ℂ}
    {B C : H →L[ℂ] H} (hB : HillGraphInverse G z B) (hC : HillGraphInverse K w C)
    (hS : ∀ x : D, ((x:H),(S x:H))∈G)
    (hT : ∀ x : D, ((x:H),(T x:H))∈K)
    (hc : ∀ x : D, S (T x)=T (S x))
    (hd : Dense (Set.range (fun x : D => ((S (T x-w • x)-z • (T x-w • x):D):H)))) :
    ∀ f, B (C f)=C (B f) := by
  let U : D → D := fun x => S x-z • x
  let V : D → D := fun x => T x-w • x
  have hU (x : D) : B (U x:H)=x := by
    exact hB.2 ((x:H),(S x:H)) (hS x)
  have hV (x : D) : C (V x:H)=x := by
    exact hC.2 ((x:H),(T x:H)) (hT x)
  have hUV (x : D) : U (V x)=V (U x) := by
    simp only [U,V,map_sub,map_smul,hc,smul_sub,smul_smul,mul_comm z w]
    abel
  have he (x : D) : B (C (U (V x):H))=C (B (U (V x):H)) := by
    calc
      _ = B (C (V (U x):H)) := by rw [hUV]
      _ = B (U x:H) := by rw [hV]
      _ = (x:H) := hU x
      _ = C (V x:H) := (hV x).symm
      _ = _ := by rw [hU]
  let F : Set H := {f | B (C f)=C (B f)}
  have hclosed : IsClosed F := isClosed_eq (B.continuous.comp C.continuous) (C.continuous.comp B.continuous)
  have hsubset : Set.range (fun x : D => (U (V x):H)) ⊆ F := by
    rintro _ ⟨x,rfl⟩
    exact he x
  intro f
  exact closure_minimal hsubset hclosed (hd f)

theorem hill_common_core_strong_commutes {G K : Submodule ℂ (H × H)}
    (D : Submodule ℂ H) (S T : D →ₗ[ℂ] D)
    (hS : ∀ x : D, ((x:H),(S x:H))∈G)
    (hT : ∀ x : D, ((x:H),(T x:H))∈K)
    (hc : ∀ x : D, S (T x)=T (S x))
    (hG : ∀ z : ℂ, z.im≠0 → ∃ B : H →L[ℂ] H, HillGraphInverse G z B)
    (hK : ∀ w : ℂ, w.im≠0 → ∃ C : H →L[ℂ] H, HillGraphInverse K w C)
    (hd : ∀ z w : ℂ, z.im≠0 → w.im≠0 →
      Dense (Set.range (fun x : D => ((S (T x-w • x)-z • (T x-w • x):D):H)))) :
    HillStrongGraphCommutes G K := by
  intro z w hz hw
  obtain ⟨B,hB⟩ := hG z hz
  obtain ⟨C,hC⟩ := hK w hw
  exact ⟨B,C,hB,hC,hill_joint_shift_dense_commutes D S T hB hC hS hT hc (hd z w hz hw)⟩

end GraphResolvents

theorem hill_actual_graph_inverse {q : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hq : Continuous q) (hp : Function.Periodic q L)
    (z : ℂ) (hz : z.im≠0) : ∃ B : HillComplexL2 →L[ℂ] HillComplexL2,
      HillGraphInverse (hillComplexL2Graph hq) z B :=
  hill_complex_nonreal_resolvent hq hp hL hz

theorem hill_actual_graph_resolvents_commute {q : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hq : Continuous q) (hp : Function.Periodic q L) :
    HillStrongGraphCommutes (hillComplexL2Graph hq) (hillComplexL2Graph hq) :=
  hill_strong_graph_commutes_self _ (hill_actual_graph_inverse hL hq hp)

/-- Exact remaining interface for a realization of iA on the actual L2
space. Neither a fake totalization nor a replacement operator is used. -/
theorem hill_actual_lax_strong_commutation_criterion {q : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hq : Continuous q) (hp : Function.Periodic q L)
    (K : Submodule ℂ (HillComplexL2 × HillComplexL2))
    (D : Submodule ℂ HillComplexL2) (S T : D →ₗ[ℂ] D)
    (hS : ∀ x : D, ((x:HillComplexL2),(S x:HillComplexL2))∈hillComplexL2Graph hq)
    (hT : ∀ x : D, ((x:HillComplexL2),(T x:HillComplexL2))∈K)
    (hc : ∀ x : D, S (T x)=T (S x))
    (hK : ∀ w : ℂ, w.im≠0 → ∃ C : HillComplexL2 →L[ℂ] HillComplexL2, HillGraphInverse K w C)
    (hd : ∀ z w : ℂ, z.im≠0 → w.im≠0 →
      Dense (Set.range (fun x : D => ((S (T x-w • x)-z • (T x-w • x):D):HillComplexL2)))) :
    HillStrongGraphCommutes (hillComplexL2Graph hq) K :=
  hill_common_core_strong_commutes D S T hS hT hc (hill_actual_graph_inverse hL hq hp) hK hd

end SAP

namespace SAP

/-! S310: closed symmetric graphs. The two nonreal shifted ranges are
sufficient for selfadjointness. We prove the analytic part rather than
adding an axiom of essential selfadjointness. -/
section SymmetricGraph
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def HillGraphSymmetric (G : Submodule ℂ (H × H)) : Prop :=
  ∀ p r : H × H, p∈G → r∈G → inner ℂ p.1 r.2=inner ℂ p.2 r.1

noncomputable def hillGraphShift (G : Submodule ℂ (H × H)) (z : ℂ) : G →L[ℂ] H :=
  ((ContinuousLinearMap.snd ℂ H H)-z • (ContinuousLinearMap.fst ℂ H H)).comp G.subtypeL

omit [CompleteSpace H] in
theorem hill_symmetric_graph_imaginary {G : Submodule ℂ (H × H)}
    (hG : HillGraphSymmetric G) (z : ℂ) (p : G) :
    (inner ℂ p.val.1 (hillGraphShift G z p)).im= -z.im*‖p.val.1‖^2 := by
  have h := hG p.val p.val p.property p.property
  have hc := inner_conj_symm (𝕜:=ℂ) p.val.1 p.val.2
  have he := congrArg Complex.im hc
  have hi : (inner ℂ p.val.1 p.val.2).im=0 := by
    rw [← h] at he
    change -(inner ℂ p.val.1 p.val.2).im=(inner ℂ p.val.1 p.val.2).im at he
    linarith
  change (inner ℂ p.val.1 (p.val.2-z • p.val.1)).im= _
  rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K]
  have hre : ((↑‖p.val.1‖ : ℂ)^2).re = ‖p.val.1‖^2 := by rw [← Complex.ofReal_pow]; rfl
  have him : ((↑‖p.val.1‖ : ℂ)^2).im = 0 := by rw [← Complex.ofReal_pow]; rfl
  simp [Complex.sub_im,Complex.mul_im,hi,hre,him]

omit [CompleteSpace H] in
theorem hill_symmetric_graph_lower {G : Submodule ℂ (H × H)}
    (hG : HillGraphSymmetric G) (z : ℂ) (p : G) :
    |z.im| * ‖p.val.1‖ ≤ ‖hillGraphShift G z p‖ := by
  have h := Complex.abs_im_le_norm (inner ℂ p.val.1 (hillGraphShift G z p))
  rw [hill_symmetric_graph_imaginary hG z p,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg ‖p.val.1‖)] at h
  have hc := h.trans (norm_inner_le_norm p.val.1 (hillGraphShift G z p))
  by_cases hz : ‖p.val.1‖=0
  · simp [hz]
  · have hp : 0 < ‖p.val.1‖ := lt_of_le_of_ne (norm_nonneg _) (fun hzero => hz hzero.symm)
    by_contra hn
    have hlt : ‖hillGraphShift G z p‖ < |z.im| * ‖p.val.1‖ := lt_of_not_ge hn
    have hm := mul_lt_mul_of_pos_left hlt hp
    nlinarith only [hc,hm]

omit [CompleteSpace H] in
theorem hill_symmetric_graph_shift_bound {G : Submodule ℂ (H × H)}
    (hG : HillGraphSymmetric G) {z : ℂ} (hz : z.im≠0) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : G, ‖p‖ ≤ C*‖hillGraphShift G z p‖ := by
  let A := 1/|z.im|
  have hA : 0 < A := one_div_pos.mpr (abs_pos.mpr hz)
  refine ⟨A+1+‖z‖*A,by positivity,?_⟩
  intro p
  have hl := hill_symmetric_graph_lower hG z p
  have hx : ‖p.val.1‖ ≤ A*‖hillGraphShift G z p‖ := by
    dsimp [A]
    rw [one_div_mul_eq_div]
    exact (le_div_iff₀ (abs_pos.mpr hz)).mpr (by simpa only [mul_comm] using hl)
  have he : p.val.2=hillGraphShift G z p+z • p.val.1 := by
    change p.val.2=(p.val.2-z • p.val.1)+z • p.val.1
    abel
  have hy : ‖p.val.2‖ ≤ (1+‖z‖*A)*‖hillGraphShift G z p‖ := by
    calc
      _ = ‖hillGraphShift G z p+z • p.val.1‖ := congrArg norm he
      _ ≤ ‖hillGraphShift G z p‖+‖z • p.val.1‖ := norm_add_le _ _
      _ = ‖hillGraphShift G z p‖+‖z‖*‖p.val.1‖ := by rw [norm_smul]
      _ ≤ ‖hillGraphShift G z p‖+‖z‖*(A*‖hillGraphShift G z p‖) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hx (norm_nonneg _)) _
      _ = _ := by ring
  change max ‖p.val.1‖ ‖p.val.2‖ ≤ _
  apply max_le
  · exact hx.trans (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg (norm_nonneg z) hA.le]) (norm_nonneg _))
  · exact hy.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

omit [CompleteSpace H] in
theorem hill_symmetric_graph_antilipschitz {G : Submodule ℂ (H × H)}
    (hG : HillGraphSymmetric G) {z : ℂ} (hz : z.im≠0) :
    ∃ C : ℝ≥0, AntilipschitzWith C (hillGraphShift G z) := by
  obtain ⟨C,hC,hb⟩ := hill_symmetric_graph_shift_bound hG hz
  refine ⟨⟨C,hC.le⟩,AntilipschitzWith.of_le_mul_dist ?_⟩
  intro x y
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact hb (x-y)

theorem hill_symmetric_graph_closed_range {G : Submodule ℂ (H × H)}
    (hG : HillGraphSymmetric G) (hclosed : IsClosed (↑G : Set (H × H))) {z : ℂ} (hz : z.im≠0) :
    IsClosed (Set.range (hillGraphShift G z)) := by
  let : CompleteSpace G := hclosed.completeSpace_coe
  obtain ⟨C,hC⟩ := hill_symmetric_graph_antilipschitz hG hz
  exact hC.isClosed_range (hillGraphShift G z).uniformContinuous

theorem hill_symmetric_graph_dense_onto {G : Submodule ℂ (H × H)}
    (hG : HillGraphSymmetric G) (hclosed : IsClosed (↑G : Set (H × H))) {z : ℂ} (hz : z.im≠0)
    (hd : Dense (Set.range (hillGraphShift G z))) : Function.Surjective (hillGraphShift G z) := by
  intro y
  have h := hd y
  rw [(hill_symmetric_graph_closed_range hG hclosed hz).closure_eq] at h
  exact h

omit [CompleteSpace H] in
theorem hill_symmetric_graph_onto_inverse {G : Submodule ℂ (H × H)}
    (hG : HillGraphSymmetric G) {z : ℂ} (hz : z.im≠0)
    (ho : Function.Surjective (hillGraphShift G z)) :
    ∃ B : H →L[ℂ] H, HillGraphInverse G z B := by
  obtain ⟨K,_,hb⟩ := hill_symmetric_graph_shift_bound hG hz
  obtain ⟨C,hC⟩ := hill_symmetric_graph_antilipschitz hG hz
  let e : G ≃ₗ[ℂ] H := LinearEquiv.ofBijective (hillGraphShift G z).toLinearMap ⟨hC.injective,ho⟩
  have hbound (f : H) : ‖e.symm f‖ ≤ K*‖f‖ := by
    have hh := hb (e.symm f)
    have he : hillGraphShift G z (e.symm f)=f := e.apply_symm_apply f
    rwa [he] at hh
  let J : H →L[ℂ] G := e.symm.toLinearMap.mkContinuous K hbound
  let B : H →L[ℂ] H := (ContinuousLinearMap.fst ℂ H H).comp (G.subtypeL.comp J)
  refine ⟨B,?_,?_⟩
  · intro f
    have he : (e.symm f).val.2-z • (e.symm f).val.1=f := e.apply_symm_apply f
    have h : f+z • (e.symm f).val.1=(e.symm f).val.2 := by
      calc
        f+z • (e.symm f).val.1 = ((e.symm f).val.2-z • (e.symm f).val.1)+z • (e.symm f).val.1 := congrArg (fun w => w+z • (e.symm f).val.1) he.symm
        _ = _ := sub_add_cancel _ _
    change ((e.symm f).val.1,f+z • (e.symm f).val.1)∈G
    rw [h]
    exact (e.symm f).property
  · intro p hp
    have he : e ⟨p,hp⟩=p.2-z • p.1 := rfl
    change (e.symm (p.2-z • p.1)).val.1=p.1
    rw [← he,e.symm_apply_apply]

theorem hill_symmetric_graph_dense_inverse {G : Submodule ℂ (H × H)}
    (hG : HillGraphSymmetric G) (hclosed : IsClosed (↑G : Set (H × H))) {z : ℂ} (hz : z.im≠0)
    (hd : Dense (Set.range (hillGraphShift G z))) : ∃ B : H →L[ℂ] H, HillGraphInverse G z B :=
  hill_symmetric_graph_onto_inverse hG hz (hill_symmetric_graph_dense_onto hG hclosed hz hd)

omit [CompleteSpace H] in
theorem hill_symmetric_graph_adjoint_le {G : Submodule ℂ (H × H)}
    (hG : HillGraphSymmetric G) : G ≤ G.adjoint := by
  intro p hp
  apply (Submodule.mem_adjoint_iff _ _).2
  intro a b hab
  exact sub_eq_zero.mpr (hG (a,b) p hab hp).symm

omit [CompleteSpace H] in
theorem hill_symmetric_graph_adjoint_eq_of_two_onto {G : Submodule ℂ (H × H)}
    (hG : HillGraphSymmetric G) (z : ℂ)
    (h1 : Function.Surjective (hillGraphShift G z))
    (h2 : Function.Surjective (hillGraphShift G (star z))) : G.adjoint=G := by
  apply le_antisymm _ (hill_symmetric_graph_adjoint_le hG)
  intro p hp
  obtain ⟨x,hx⟩ := h1 (p.2-z • p.1)
  have hx' : x.val.2-z • x.val.1=p.2-z • p.1 := hx
  let d := p.1-x.val.1
  have he : p.2-x.val.2=z • d := by
    dsimp [d]
    apply sub_eq_zero.mp
    rw [smul_sub]
    calc
      _ = (p.2-z • p.1)-(x.val.2-z • x.val.1) := by abel
      _ = 0 := by rw [hx',sub_self]
  have hxa : x.val∈G.adjoint := hill_symmetric_graph_adjoint_le hG x.property
  have hpa : p-x.val∈G.adjoint := G.adjoint.sub_mem hp hxa
  have hd : (d,z • d)∈G.adjoint := by
    change (p.1-x.val.1,z • d)∈G.adjoint
    rw [← he]
    exact hpa
  obtain ⟨u,hu⟩ := h2 d
  have hh := (Submodule.mem_adjoint_iff _ _).1 hd u.val.1 u.val.2 u.property
  have hz0 : inner ℂ (hillGraphShift G (star z) u) d=0 := by
    change inner ℂ (u.val.2-star z • u.val.1) d=0
    rw [inner_sub_left,inner_smul_left]
    change inner ℂ u.val.2 d - star (star z) * inner ℂ u.val.1 d = 0
    rw [star_star,← inner_smul_right]
    exact hh
  rw [hu] at hz0
  have hd0 : d=0 := inner_self_eq_zero.mp hz0
  have hp1 : p.1=x.val.1 := sub_eq_zero.mp hd0
  have hp2 : p.2=x.val.2 := sub_eq_zero.mp (by rw [he,hd0,smul_zero])
  have hp' : p=x.val := Prod.ext hp1 hp2
  rw [hp']
  exact x.property

theorem hill_selfadjoint_graph_shift_onto {G : Submodule ℂ (H × H)}
    (hG : HillGraphSymmetric G) (hclosed : IsClosed (↑G : Set (H × H)))
    (ha : G.adjoint=G) {z : ℂ} (hz : z.im≠0) : Function.Surjective (hillGraphShift G z) := by
  let T := hillGraphShift G z
  let R := T.toLinearMap.range
  have hcl : IsClosed (↑R : Set H) := hill_symmetric_graph_closed_range hG hclosed hz
  have hortho : Rᗮ=⊥ := by
    apply le_antisymm _ bot_le
    intro w hw
    have horth : ∀ p : G, inner ℂ (T p) w=0 := fun p => hw (T p) ⟨p,rfl⟩
    have hg : (w,star z • w)∈G := by
      rw [← ha]
      apply (Submodule.mem_adjoint_iff _ _).2
      intro a b hab
      have h := horth ⟨(a,b),hab⟩
      change inner ℂ (b-z • a) w=0 at h
      rw [inner_sub_left,inner_smul_left] at h
      rw [inner_smul_right]
      exact h
    have hconj : (star z : ℂ).im≠0 := by simpa using hz
    have hl := hill_symmetric_graph_lower hG (star z) ⟨(w,star z • w),hg⟩
    change |(star z : ℂ).im| * ‖w‖ ≤ ‖star z • w-star z • w‖ at hl
    rw [sub_self,norm_zero] at hl
    have hw0 : ‖w‖=0 := by
      by_contra hn
      exact (not_lt_of_ge hl) (mul_pos (abs_pos.mpr hconj) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)))
    rw [norm_eq_zero.mp hw0]
    exact Submodule.zero_mem _
  have htop : R.topologicalClosure=⊤ := Submodule.topologicalClosure_eq_top_iff.mpr hortho
  have hr : R=⊤ := by rw [← htop]; exact hcl.submodule_topologicalClosure_eq.symm
  intro w
  have hw : w∈R := by rw [hr]; trivial
  exact hw

theorem hill_selfadjoint_graph_nonreal_inverse {G : Submodule ℂ (H × H)}
    (hG : HillGraphSymmetric G) (hclosed : IsClosed (↑G : Set (H × H)))
    (ha : G.adjoint=G) (z : ℂ) (hz : z.im≠0) :
    ∃ B : H →L[ℂ] H, HillGraphInverse G z B :=
  hill_symmetric_graph_onto_inverse hG hz (hill_selfadjoint_graph_shift_onto hG hclosed ha hz)

end SymmetricGraph

section CoreCriterion
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

noncomputable def hillSAPCoreGraph (D : Submodule ℂ H) (T : D →ₗ[ℂ] D) : Submodule ℂ (H × H) where
  carrier := {p | ∃ x : D, p=((x:H),(T x:H))}
  zero_mem' := ⟨0,by
    simp only [map_zero,Submodule.coe_zero]
    rfl⟩
  add_mem' := by
    rintro p r ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨x+y,by simp⟩
  smul_mem' := by
    rintro c p ⟨x,rfl⟩
    exact ⟨c • x,by simp⟩

noncomputable def hillSAPClosedCoreGraph (D : Submodule ℂ H) (T : D →ₗ[ℂ] D) : Submodule ℂ (H × H) :=
  (hillSAPCoreGraph D T).topologicalClosure

omit [CompleteSpace H] in
theorem hill_core_graph_mem (D : Submodule ℂ H) (T : D →ₗ[ℂ] D) (x : D) :
    ((x:H),(T x:H))∈hillSAPCoreGraph D T := ⟨x,rfl⟩

omit [CompleteSpace H] in
theorem hill_closed_core_graph_mem (D : Submodule ℂ H) (T : D →ₗ[ℂ] D) (x : D) :
    ((x:H),(T x:H))∈hillSAPClosedCoreGraph D T :=
  subset_closure (hill_core_graph_mem D T x)

omit [CompleteSpace H] in
theorem hill_closed_core_graph_closed (D : Submodule ℂ H) (T : D →ₗ[ℂ] D) :
    IsClosed (↑(hillSAPClosedCoreGraph D T) : Set (H × H)) := isClosed_closure

omit [CompleteSpace H] in
theorem hill_core_graph_symmetric (D : Submodule ℂ H) (T : D →ₗ[ℂ] D)
    (h : ∀ x y : D, inner ℂ (x:H) (T y:H)=inner ℂ (T x:H) (y:H)) :
    HillGraphSymmetric (hillSAPCoreGraph D T) := by
  rintro p r ⟨x,rfl⟩ ⟨y,rfl⟩
  exact h x y

omit [CompleteSpace H] in
theorem hill_graph_closure_symmetric (G : Submodule ℂ (H × H)) (h : HillGraphSymmetric G) :
    HillGraphSymmetric G.topologicalClosure := by
  intro p r hp hr
  have h1 (v : H × H) (hv : v∈G) : inner ℂ p.1 v.2=inner ℂ p.2 v.1 := by
    have hcl : IsClosed {u : H × H | inner ℂ u.1 v.2=inner ℂ u.2 v.1} :=
      isClosed_eq (continuous_fst.inner continuous_const) (continuous_snd.inner continuous_const)
    exact closure_minimal (fun u hu => h u v hu hv) hcl hp
  have hcl : IsClosed {v : H × H | inner ℂ p.1 v.2=inner ℂ p.2 v.1} :=
    isClosed_eq (continuous_const.inner continuous_snd) (continuous_const.inner continuous_fst)
  exact closure_minimal (fun v hv => h1 v hv) hcl hr

omit [CompleteSpace H] in
theorem hill_closed_core_graph_symmetric (D : Submodule ℂ H) (T : D →ₗ[ℂ] D)
    (h : ∀ x y : D, inner ℂ (x:H) (T y:H)=inner ℂ (T x:H) (y:H)) :
    HillGraphSymmetric (hillSAPClosedCoreGraph D T) :=
  hill_graph_closure_symmetric _ (hill_core_graph_symmetric D T h)

omit [CompleteSpace H] in
theorem hill_closed_core_vertical (D : Submodule ℂ H) (T : D →ₗ[ℂ] D)
    (hD : Dense (↑D : Set H))
    (hT : ∀ x y : D, inner ℂ (x:H) (T y:H)=inner ℂ (T x:H) (y:H))
    (p : H × H) (hp : p∈hillSAPClosedCoreGraph D T) (hz : p.1=0) : p.2=0 := by
  have hs := hill_closed_core_graph_symmetric D T hT
  have hc : IsClosed {x : H | inner ℂ x p.2=0} := isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hsub : (↑D : Set H) ⊆ {x : H | inner ℂ x p.2=0} := by
    intro x hx
    have hh := hs (x,(T ⟨x,hx⟩:H)) p (hill_closed_core_graph_mem D T ⟨x,hx⟩) hp
    change inner ℂ x p.2 = 0
    simpa only [hz,inner_zero_right] using hh
  have hzero : inner ℂ p.2 p.2=0 := closure_minimal hsub hc (hD p.2)
  exact inner_self_eq_zero.mp hzero

omit [CompleteSpace H] in
theorem hill_closed_core_shift_dense (D : Submodule ℂ H) (T : D →ₗ[ℂ] D) (w : ℂ)
    (hd : Dense (Set.range (fun x : D => ((T x-w • x:D):H)))) :
    Dense (Set.range (hillGraphShift (hillSAPClosedCoreGraph D T) w)) := by
  apply hd.mono
  rintro y ⟨x,rfl⟩
  exact ⟨⟨((x:H),(T x:H)),hill_closed_core_graph_mem D T x⟩,rfl⟩

theorem hill_closed_core_selfadjoint_graph (D : Submodule ℂ H) (T : D →ₗ[ℂ] D)
    (hT : ∀ x y : D, inner ℂ (x:H) (T y:H)=inner ℂ (T x:H) (y:H))
    (hplus : Dense (Set.range (fun x : D => ((T x-Complex.I • x:D):H))))
    (hminus : Dense (Set.range (fun x : D => ((T x-(-Complex.I) • x:D):H)))) :
    (hillSAPClosedCoreGraph D T).adjoint=hillSAPClosedCoreGraph D T := by
  have hs := hill_closed_core_graph_symmetric D T hT
  have hc := hill_closed_core_graph_closed D T
  apply hill_symmetric_graph_adjoint_eq_of_two_onto hs Complex.I
  · exact hill_symmetric_graph_dense_onto hs hc (by simp) (hill_closed_core_shift_dense D T Complex.I hplus)
  · have hn : (star Complex.I : ℂ)= -Complex.I := by apply Complex.ext <;> simp
    rw [hn]
    exact hill_symmetric_graph_dense_onto hs hc (by simp) (hill_closed_core_shift_dense D T (-Complex.I) hminus)

omit [CompleteSpace H] in
theorem hill_closed_core_map_graph (D : Submodule ℂ H) (T : D →ₗ[ℂ] D)
    (hD : Dense (↑D : Set H))
    (hT : ∀ x y : D, inner ℂ (x:H) (T y:H)=inner ℂ (T x:H) (y:H)) :
    (hillSAPClosedCoreGraph D T).toLinearPMap.graph=hillSAPClosedCoreGraph D T :=
  Submodule.toLinearPMap_graph_eq _ (hill_closed_core_vertical D T hD hT)

end CoreCriterion

/-! S330: one commuting resolvent pair propagates to all nonreal
resolvent pairs. The Burchnall–Chaundy identity reduces the density
problem to a polynomial of the second-order operator. -/
section PolynomialCore
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem hill_one_pair_all_resolvents {G K : Submodule ℂ (H × H)} {z₀ w₀ : ℂ}
    {B₀ C₀ : H →L[ℂ] H} (hB₀ : HillGraphInverse G z₀ B₀) (hC₀ : HillGraphInverse K w₀ C₀)
    (hc : ∀ f, B₀ (C₀ f)=C₀ (B₀ f))
    (hG : ∀ z : ℂ, z.im≠0 → ∃ B : H →L[ℂ] H, HillGraphInverse G z B)
    (hK : ∀ w : ℂ, w.im≠0 → ∃ C : H →L[ℂ] H, HillGraphInverse K w C) :
    HillStrongGraphCommutes G K := by
  intro z w hz hw
  obtain ⟨B,hB⟩ := hG z hz
  obtain ⟨C,hC⟩ := hK w hw
  have hpres : ∀ p∈G, (C₀ p.1,C₀ p.2)∈G :=
    (hill_graph_preservation_iff_resolvent hB₀ C₀).mpr (fun f => (hc f).symm)
  have hc1 := hill_graph_inverse_cross_commute hB hC₀ hpres
  have hpres' : ∀ p∈K, (B p.1,B p.2)∈K :=
    (hill_graph_preservation_iff_resolvent hC₀ B).mpr hc1
  exact ⟨B,C,hB,hC,fun f => (hill_graph_inverse_cross_commute hC hB hpres' f).symm⟩

noncomputable def hillSAPCoreShift (D : Submodule ℂ H) (S : D →ₗ[ℂ] D) (z : ℂ) : D →ₗ[ℂ] D :=
  S-z • LinearMap.id

theorem hill_core_shift_apply (D : Submodule ℂ H) (S : D →ₗ[ℂ] D) (z : ℂ) (x : D) :
    hillSAPCoreShift D S z x=S x-z • x := rfl

theorem hill_core_shifts_commute (D : Submodule ℂ H) (S T : D →ₗ[ℂ] D)
    (h : ∀ x : D, S (T x)=T (S x)) (z w : ℂ) (x : D) :
    hillSAPCoreShift D S z (hillSAPCoreShift D T w x)=hillSAPCoreShift D T w (hillSAPCoreShift D S z x) := by
  simp only [hill_core_shift_apply,map_sub,map_smul,smul_sub,smul_smul,h,mul_comm z w]
  abel

theorem hill_core_conjugate_shift_product (D : Submodule ℂ H) (S : D →ₗ[ℂ] D)
    (z : ℂ) (hz : z*z= -1) (x : D) :
    hillSAPCoreShift D S z (hillSAPCoreShift D S (-z) x)=S (S x)+x := by
  have hz' : z * (-z) = 1 := by rw [mul_neg,hz,neg_neg]
  change S (S x - (-z) • x) - z • (S x - (-z) • x) = S (S x) + x
  rw [map_sub, map_smul, smul_sub, smul_smul, hz', one_smul, neg_smul]
  abel

theorem hill_core_shift_pair_factorization (D : Submodule ℂ H) (S T : D →ₗ[ℂ] D)
    (h : ∀ x : D, S (T x)=T (S x)) (z w : ℂ) (hz : z*z= -1) (hw : w*w= -1) (x : D) :
    hillSAPCoreShift D S z (hillSAPCoreShift D T w
      (hillSAPCoreShift D S (-z) (hillSAPCoreShift D T (-w) x))) =
      S (S (T (T x)+x))+(T (T x)+x) := by
  rw [hill_core_shifts_commute D T S (fun y => (h y).symm) w (-z),
    hill_core_conjugate_shift_product D T w hw,hill_core_conjugate_shift_product D S z hz]

theorem hill_core_polynomial_joint_range_dense (D : Submodule ℂ H) (S T : D →ₗ[ℂ] D)
    (h : ∀ x : D, S (T x)=T (S x)) (z w : ℂ) (hz : z*z= -1) (hw : w*w= -1)
    (hd : Dense (Set.range (fun x : D => ((S (S (T (T x)+x))+(T (T x)+x):D):H)))) :
    Dense (Set.range (fun x : D => ((S (T x-w • x)-z • (T x-w • x):D):H))) := by
  apply hd.mono
  rintro y ⟨x,rfl⟩
  refine ⟨hillSAPCoreShift D S (-z) (hillSAPCoreShift D T (-w) x),?_⟩
  exact congrArg (fun a : D => (a:H)) (hill_core_shift_pair_factorization D S T h z w hz hw x)

theorem hill_core_polynomial_single_range_dense (D : Submodule ℂ H) (S T : D →ₗ[ℂ] D)
    (h : ∀ x : D, S (T x)=T (S x)) (z w : ℂ) (hz : z*z= -1) (hw : w*w= -1)
    (hd : Dense (Set.range (fun x : D => ((S (S (T (T x)+x))+(T (T x)+x):D):H)))) :
    Dense (Set.range (fun x : D => ((T x-w • x:D):H))) := by
  apply (hill_core_polynomial_joint_range_dense D S T h z w hz hw hd).mono
  rintro y ⟨x,rfl⟩
  refine ⟨hillSAPCoreShift D S z x,?_⟩
  exact congrArg (fun a : D => (a:H)) (hill_core_shifts_commute D T S (fun y => (h y).symm) w z x)

/-- The polynomial used in the density criterion is (S²+1)(R(S)+1).
This is the precise algebraic reduction supplied by the square identity. -/
theorem hill_core_square_range_transfer (D : Submodule ℂ H) (S T R : D →ₗ[ℂ] D)
    (hR : ∀ x : D, T (T x)=R x)
    (hd : Dense (Set.range (fun x : D => ((S (S (R x+x))+(R x+x):D):H)))) :
    Dense (Set.range (fun x : D => ((S (S (T (T x)+x))+(T (T x)+x):D):H))) := by
  simpa only [hR] using hd

end PolynomialCore

/-- Actual L2 closure theorem, conditional only on the stated common
core realization, symmetry and polynomial-range density. The abstract
operator R represents the polynomial R(L) on the common core. The
remaining application must construct that core for the actual iA. -/
theorem hill_actual_lax_polynomial_core_closure {q : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hq : Continuous q) (hp : Function.Periodic q L)
    (D : Submodule ℂ HillComplexL2) (S T R : D →ₗ[ℂ] D)
    (hD : Dense (↑D : Set HillComplexL2))
    (hS : ∀ x : D, ((x:HillComplexL2),(S x:HillComplexL2))∈hillComplexL2Graph hq)
    (hT : ∀ x y : D, inner ℂ (x:HillComplexL2) (T y:HillComplexL2)=
      inner ℂ (T x:HillComplexL2) (y:HillComplexL2))
    (hcomm : ∀ x : D, S (T x)=T (S x)) (hR : ∀ x : D, T (T x)=R x)
    (hd : Dense (Set.range (fun x : D => ((S (S (R x+x))+(R x+x):D):HillComplexL2)))) :
    let K := hillSAPClosedCoreGraph D T
    K.adjoint=K ∧ K.toLinearPMap.graph=K ∧ HillStrongGraphCommutes (hillComplexL2Graph hq) K := by
  let K := hillSAPClosedCoreGraph D T
  have hd' := hill_core_square_range_transfer D S T R hR hd
  have hI : Complex.I*Complex.I= -1 := Complex.I_mul_I
  have hNI : (-Complex.I)*(-Complex.I)= -1 := by rw [neg_mul_neg,hI]
  have hplus := hill_core_polynomial_single_range_dense D S T hcomm Complex.I Complex.I hI hI hd'
  have hminus := hill_core_polynomial_single_range_dense D S T hcomm Complex.I (-Complex.I) hI hNI hd'
  have hK : K.adjoint=K := hill_closed_core_selfadjoint_graph D T hT hplus hminus
  have hs : HillGraphSymmetric K := hill_closed_core_graph_symmetric D T hT
  have hcl : IsClosed (↑K : Set (HillComplexL2 × HillComplexL2)) := hill_closed_core_graph_closed D T
  have hres := hill_selfadjoint_graph_nonreal_inverse hs hcl hK
  obtain ⟨B,hB⟩ := hill_actual_graph_inverse hL hq hp Complex.I (by simp)
  obtain ⟨C,hC⟩ := hres Complex.I (by simp)
  have hct := hill_joint_shift_dense_commutes D S T hB hC hS
    (hill_closed_core_graph_mem D T) hcomm
    (hill_core_polynomial_joint_range_dense D S T hcomm Complex.I Complex.I hI hI hd')
  exact ⟨hK,hill_closed_core_map_graph D T hD hT,
    hill_one_pair_all_resolvents hB hC hct (hill_actual_graph_inverse hL hq hp) hres⟩

end SAP

namespace SAP
open Polynomial

/-! Reconstruction preparation: uniqueness of the finite ODE with
polynomial vector field. Global existence from abstract divisor data
is a separate task, not an implicit assumption of this uniqueness result. -/

theorem hill_quad_value_derivatives_equal {ι κ : Type*} [Fintype κ]
    (u v : ι → ℝ → ℝ) (hu : ∀ i, HillSmooth (u i)) (hv : ∀ i, HillSmooth (v i))
    (e : HillQuadraticExpr ι κ) (n : ℕ) (t : ℝ)
    (he : ∀ i k, k ≤ n → iteratedDeriv k (u i) t=iteratedDeriv k (v i) t) :
    iteratedDeriv n (hillQuadValue u e) t=iteratedDeriv n (hillQuadValue v e) t := by
  induction e with
  | linear c i =>
    simp only [hillQuadValue,iteratedDeriv_const_mul_field,he i n le_rfl]
  | quadratic c i j =>
    simp only [hillQuadValue,iteratedDeriv_const_mul_field]
    rw [iteratedDeriv_fun_mul ((hill_smooth_iff_all _).mp (hu i) n).contDiffAt
      ((hill_smooth_iff_all _).mp (hu j) n).contDiffAt,
      iteratedDeriv_fun_mul ((hill_smooth_iff_all _).mp (hv i) n).contDiffAt
      ((hill_smooth_iff_all _).mp (hv j) n).contDiffAt]
    apply congrArg (fun x : ℝ => c*x)
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ n := by have hh := Finset.mem_range.mp hk; omega
    rw [he i k hk',he j (n-k) (Nat.sub_le _ _)]
  | add a b ha hb =>
    simp only [hillQuadValue]
    rw [iteratedDeriv_fun_add ((hill_smooth_iff_all _).mp (hill_quad_value_smooth u hu a) n).contDiffAt
      ((hill_smooth_iff_all _).mp (hill_quad_value_smooth u hu b) n).contDiffAt,
      iteratedDeriv_fun_add ((hill_smooth_iff_all _).mp (hill_quad_value_smooth v hv a) n).contDiffAt
      ((hill_smooth_iff_all _).mp (hill_quad_value_smooth v hv b) n).contDiffAt,ha,hb]
  | sum a ha =>
    simp only [hillQuadValue]
    rw [iteratedDeriv_fun_sum (fun k _ => ((hill_smooth_iff_all _).mp (hill_quad_value_smooth u hu (a k)) n).contDiffAt),
      iteratedDeriv_fun_sum (fun k _ => ((hill_smooth_iff_all _).mp (hill_quad_value_smooth v hv (a k)) n).contDiffAt)]
    exact Finset.sum_congr rfl (fun k _ => ha k)

theorem hill_quadratic_ode_initial_jets_unique {ι κ : Type*} [Fintype κ]
    (u v : ι → ℝ → ℝ) (e : ι → HillQuadraticExpr ι κ)
    (hu : ∀ i, HillSmooth (u i)) (hv : ∀ i, HillSmooth (v i))
    (hU : ∀ i t, HasDerivAt (u i) (hillQuadValue u (e i) t) t)
    (hV : ∀ i t, HasDerivAt (v i) (hillQuadValue v (e i) t) t)
    (t : ℝ) (h0 : ∀ i, u i t=v i t) :
    ∀ n i, iteratedDeriv n (u i) t=iteratedDeriv n (v i) t := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i
    cases n with
    | zero => simpa using h0 i
    | succ n =>
      have h1 : deriv (u i)=hillQuadValue u (e i) := funext (fun x => (hU i x).deriv)
      have h2 : deriv (v i)=hillQuadValue v (e i) := funext (fun x => (hV i x).deriv)
      simp only [iteratedDeriv_succ',h1,h2]
      exact hill_quad_value_derivatives_equal u v hu hv (e i) n t (fun j k hk => ih k (by omega) j)

theorem hill_quadratic_ode_local_taylor {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : ι → ℝ → ℝ) (e : ι → HillQuadraticExpr ι κ)
    (hu : ∀ i, HillSmooth (u i)) (he : ∀ i t, HasDerivAt (u i) (hillQuadValue u (e i) t) t) (t : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : ℝ, |x-t| < r → ∀ i,
      HasSum (fun n : ℕ => iteratedDeriv n (u i) t/(n.factorial:ℝ)*(x-t)^n) (u i x) := by
  classical
  obtain ⟨M,r,hM,hr,hb⟩ := hill_finite_family_local_bound u (fun i => (hu i).continuous) t
  let C := ∑ j, hillQuadBudget (e j)
  have hC : 0 ≤ C := Finset.sum_nonneg (fun j _ => hill_quad_budget_nonnegative (e j))
  let D := 1+C*M
  have hD : 0 < D := by dsimp [D]; nlinarith only [mul_nonneg hC (show 0 ≤ M by linarith)]
  have hDC : C*M ≤ D := by dsimp [D]; linarith
  have hbudget (j : ι) : hillQuadBudget (e j) ≤ C :=
    Finset.single_le_sum (fun k _ => hill_quad_budget_nonnegative (e k)) (Finset.mem_univ j)
  refine ⟨min r (1/D),lt_min hr (by positivity),?_⟩
  intro x hx i
  have hxr : |x-t| < r := hx.trans_le (min_le_left _ _)
  have hxs : D*|x-t| < 1 := by
    have h := (lt_div_iff₀ hD).mp (hx.trans_le (min_le_right _ _))
    simpa only [mul_comm] using h
  apply hill_factorial_series_hasSum (hu i) (show 0 ≤ M by linarith) hD.le hxs
  intro y hy n
  exact hill_quadratic_ode_derivative_majorant u e hu he hM hD.le hDC hbudget y
    (hb y ((hill_uIcc_abs_sub_le hy).trans_lt hxr)) n i

theorem hill_quadratic_ode_local_unique {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u v : ι → ℝ → ℝ) (e : ι → HillQuadraticExpr ι κ)
    (hu : ∀ i, HillSmooth (u i)) (hv : ∀ i, HillSmooth (v i))
    (hU : ∀ i t, HasDerivAt (u i) (hillQuadValue u (e i) t) t)
    (hV : ∀ i t, HasDerivAt (v i) (hillQuadValue v (e i) t) t)
    (t : ℝ) (h0 : ∀ i, u i t=v i t) : ∀ i, u i =ᶠ[𝓝 t] v i := by
  have hj := hill_quadratic_ode_initial_jets_unique u v e hu hv hU hV t h0
  obtain ⟨r,hr,h1⟩ := hill_quadratic_ode_local_taylor u e hu hU t
  obtain ⟨s,hs,h2⟩ := hill_quadratic_ode_local_taylor v e hv hV t
  intro i
  filter_upwards [Metric.ball_mem_nhds t (lt_min hr hs)] with x hx
  have hx' : |x-t| < min r s := by simpa only [Metric.mem_ball,Real.dist_eq] using hx
  have hU' := h1 x (hx'.trans_le (min_le_left _ _)) i
  have hV' := h2 x (hx'.trans_le (min_le_right _ _)) i
  have hser : (fun n : ℕ => iteratedDeriv n (u i) t/(n.factorial:ℝ)*(x-t)^n)=
      (fun n : ℕ => iteratedDeriv n (v i) t/(n.factorial:ℝ)*(x-t)^n) := by
    funext n
    rw [hj n i]
  rw [hser] at hU'
  exact hU'.unique hV'

theorem hill_quadratic_ode_global_unique {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u v : ι → ℝ → ℝ) (e : ι → HillQuadraticExpr ι κ)
    (hu : ∀ i, HillSmooth (u i)) (hv : ∀ i, HillSmooth (v i))
    (hU : ∀ i t, HasDerivAt (u i) (hillQuadValue u (e i) t) t)
    (hV : ∀ i t, HasDerivAt (v i) (hillQuadValue v (e i) t) t)
    (t : ℝ) (h0 : ∀ i, u i t=v i t) : u=v := by
  funext i
  have h1 : AnalyticOnNhd ℝ (u i) Set.univ := fun x _ => hill_quadratic_ode_analytic u e hu hU i x
  have h2 : AnalyticOnNhd ℝ (v i) Set.univ := fun x _ => hill_quadratic_ode_analytic v e hv hV i x
  exact h1.eq_of_eventuallyEq h2 (hill_quadratic_ode_local_unique u v e hu hv hU hV t h0 i)

theorem hill_quad_value_translation {ι κ : Type*} [Fintype κ]
    (u : ι → ℝ → ℝ) (e : HillQuadraticExpr ι κ) (L t : ℝ) :
    hillQuadValue (fun i x => u i (x+L)) e t=hillQuadValue u e (t+L) := by
  induction e with
  | linear c i => rfl
  | quadratic c i j => rfl
  | add a b ha hb => simp only [hillQuadValue,ha,hb]
  | sum a ha => simp only [hillQuadValue,ha]

theorem hill_quadratic_ode_periodic_iff_return {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : ι → ℝ → ℝ) (e : ι → HillQuadraticExpr ι κ)
    (hu : ∀ i, HillSmooth (u i)) (he : ∀ i t, HasDerivAt (u i) (hillQuadValue u (e i) t) t)
    (L t : ℝ) : (∀ i, Function.Periodic (u i) L) ↔ ∀ i, u i (t+L)=u i t := by
  constructor
  · exact fun h i => h i t
  · intro h
    let v : ι → ℝ → ℝ := fun i x => u i (x+L)
    have hv : ∀ i, HillSmooth (v i) := by
      intro i
      exact (hu i).comp (contDiff_id.add contDiff_const)
    have hV : ∀ i x, HasDerivAt (v i) (hillQuadValue v (e i) x) x := by
      intro i x
      change HasDerivAt (fun y => u i (y+L)) (hillQuadValue (fun j y => u j (y+L)) (e i) x) x
      rw [hill_quad_value_translation]
      simpa [Function.comp_def] using (he i (x+L)).comp x ((hasDerivAt_id x).add_const L)
    have hUV := hill_quadratic_ode_global_unique v u e hv hu hV he t h
    intro i x
    exact congrFun (congrFun hUV i) x

/-! Algebraic initial data. The sign convention of the current Hill
operator is L=-d²-q, so the lifted divisor satisfies nu²=-R(mu). -/

theorem hill_divisor_lift_equation (q : ℝ) (P G J R : ℝ[X])
    (hR : hillSpectralPolynomial q P G J=R) {μ : ℝ} (hμ : P.eval μ=0) :
    (G.eval μ/2)^2= -R.eval μ := by
  have h := congrArg (fun p : ℝ[X] => p.eval μ) hR
  rw [hill_spectral_polynomial_eval,hμ] at h
  nlinarith only [h]

theorem hill_divisor_lift_real_allowed (q : ℝ) (P G J R : ℝ[X])
    (hR : hillSpectralPolynomial q P G J=R) {μ : ℝ} (hμ : P.eval μ=0) : R.eval μ ≤ 0 := by
  have h := hill_divisor_lift_equation q P G J R hR hμ
  nlinarith only [h,sq_nonneg (G.eval μ/2)]

theorem hill_initial_second_jet_unique (q : ℝ) (P G J K R : ℝ[X]) (hP : P≠0)
    (hJ : hillSpectralPolynomial q P G J=R) (hK : hillSpectralPolynomial q P G K=R) : J=K := by
  have hh : C (1/2:ℝ)*P*(J-K)=0 := by
    unfold hillSpectralPolynomial at hJ hK
    linear_combination hJ-hK
  have hc : C (1/2:ℝ)≠(0:ℝ[X]) := by simp
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (mul_ne_zero hc hP))

theorem hill_initial_second_jet_divisibility (q : ℝ) (P G J R : ℝ[X])
    (hR : hillSpectralPolynomial q P G J=R) :
    P ∣ R-(X+C q)*P^2+C (1/4)*G^2 := by
  refine ⟨C (1/2)*J,?_⟩
  rw [← hR]
  unfold hillSpectralPolynomial
  ring

theorem hill_initial_trace_unique {m : ℕ} (P G J R : ℝ[X]) (q : ℝ)
    (hP : P.natDegree ≤ m) (hG : G.natDegree ≤ m) (hJ : J.natDegree ≤ m)
    (hp : P.coeff m=1) (hg : G.coeff m=0) (hj : J.coeff m=0)
    (hR : hillSpectralPolynomial q P G J=R) :
    q=R.coeff (2*m)-(X*P^2).coeff (2*m) := by
  have h := hill_spectral_trace_coefficient q P G J hP hG hJ hp hg hj
  rw [hR] at h
  linarith

theorem hill_initial_sample_polynomial_unique {m : ℕ} (P Q : ℝ[X])
    (hP : P.natDegree ≤ m) (hQ : Q.natDegree ≤ m)
    (h : ∀ i : Fin (m+1), P.eval (i.val:ℝ)=Q.eval (i.val:ℝ)) : P=Q := by
  let v : Fin (m+1) → ℝ := fun i => i.val
  have hv : Function.Injective v := hill_real_interpolation_nodes m
  rw [hill_interpolation_reproduces v hv P hP,hill_interpolation_reproduces v hv Q hQ]
  exact congrArg (Lagrange.interpolate Finset.univ v) (funext h)

/-- The finite initial state is fixed by R and the first divisor jet.
This is uniqueness, not existence from arbitrary abstract curve data. -/
theorem hill_initial_state_unique {m : ℕ} (P G J J' R : ℝ[X]) (q q' dq dq' : ℝ)
    (hP : P≠0)
    (h1 : q=R.coeff (2*m)-(X*P^2).coeff (2*m))
    (h2 : q'=R.coeff (2*m)-(X*P^2).coeff (2*m))
    (h3 : dq= -((C 2*X*(P*G)).coeff (2*m)))
    (h4 : dq'= -((C 2*X*(P*G)).coeff (2*m)))
    (hJ : hillSpectralPolynomial q P G J=R)
    (hJ' : hillSpectralPolynomial q' P G J'=R) : q=q' ∧ dq=dq' ∧ J=J' := by
  have hq : q=q' := h1.trans h2.symm
  have hdq : dq=dq' := h3.trans h4.symm
  refine ⟨hq,hdq,hill_initial_second_jet_unique q P G J J' R hP hJ ?_⟩
  rw [hq]
  exact hJ'

end SAP

namespace SAP
open Polynomial

/-! Actual periodic polynomial and jets, needed by the Sobolev-core
application and by the inverse reconstruction. -/
theorem hill_gapless_periodic_stationary_data {q : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hb : Ici (0:ℝ) ⊆ hillRealSpectrum hq) :
    ∃ (A : Finset ℝ) (m : ℕ) (P G J K : ℝ → ℝ[X]) (dq : ℝ → ℝ),
      (∀ E, E∈A ↔ HillSimpleEdge hL hq hp E) ∧
      A.card=2*m+1 ∧ Function.Periodic P L ∧ (∀ t, (P t).Monic ∧ (P t).natDegree=m) ∧
      (∀ t, HasDerivAt q (dq t) t) ∧
      (∀ t, (G t).natDegree ≤ m ∧ (J t).natDegree ≤ m ∧ (K t).natDegree ≤ m) ∧
      (∀ E t, HasDerivAt (fun x => (P x).eval E) ((G t).eval E) t) ∧
      (∀ E t, HasDerivAt (fun x => (G x).eval E) ((J t).eval E) t) ∧
      (∀ E t, HasDerivAt (fun x => (J x).eval E) ((K t).eval E) t) ∧
      (∀ t, hillSpectralPolynomial (q t) (P t) (G t) (J t)=hillEndpointPolynomial A) ∧
      (∀ t, q t=(hillEndpointPolynomial A).coeff (2*m)-(X*(P t)^2).coeff (2*m)) ∧
      ∀ t, K t+C 4*(X+C (q t))*G t+C (2*dq t)*P t=0 := by
  obtain ⟨A,hA,B,H,hH,hcard,hB,hD,hP⟩ := hill_gapless_global_real_factor hL hq hp hb
  let m := (B 0).card
  let P : ℝ → ℝ[X] := fun t => hillEndpointPolynomial (B t)
  have hmon (t : ℝ) : (P t).Monic := hill_endpoint_polynomial_monic _
  have hd (t : ℝ) : (P t).natDegree=m := by
    change (hillEndpointPolynomial (B t)).natDegree=(B 0).card
    rw [hill_real_endpoint_polynomial_natDegree]
    exact hill_moving_divisor_card_constant A B hcard t 0
  obtain ⟨n,hn⟩ := hill_real_contour_uniform_dirichlet_positive hL hq hp
  let E := hillRealContourEnergy L n
  have hE : 0 < E := hill_real_contour_energy_pos L hL n
  have hne : H E≠0 := by
    intro hz
    have hh := hP E 0
    rw [hz,zero_mul, ← hill_moving_dirichlet_quadratic _ hp] at hh
    exact (ne_of_gt (hn 0)) hh
  obtain ⟨a,b,ha,hab,hint⟩ := hill_positive_factor_interval hH hE hne
  obtain ⟨v,hv,hvI⟩ := hill_interval_interpolation_nodes m hab
  have hvH (i : Fin (m+1)) : H (v i)≠0 := hint _ (hvI i)
  obtain ⟨G,J,hG,hJ,h1,h2⟩ := hill_reduced_polynomial_first_two_jets hL hq hp H P
    (fun t => (hd t).le) hP v hv hvH
  have hS : (Ioo a b).Infinite := by
    let : Infinite ↥(Ioo a b) := Set.Ioo.infinite hab
    exact Set.infinite_coe_iff.mp inferInstance
  have hpos (x : ℝ) (hx : x∈Ioo a b) : 0 < x := ha.trans hx.1
  have hi := hill_actual_reduced_spectral_identity hL hq hp A H P G J (Ioo a b) hS hpos hint hD hP h1 h2
  have htr := hill_trace_recovery_from_invariant q P G J (hillEndpointPolynomial A) hmon hd hG hJ h1 h2 hi
  let dq : ℝ → ℝ := fun t => -((C 2*X*(P t*G t)).coeff (2*m))
  have hqd : ∀ t, HasDerivAt q (dq t) t :=
    hill_trace_recovery_hasDerivAt q P G (hillEndpointPolynomial A) (fun t => (hd t).le) hG h1 htr
  obtain ⟨K,hK,h3⟩ := hill_reduced_polynomial_third_jet hL hq hp hqd H P G J hJ hP h1 h2 v hv hvH
  have hstat := hill_reduced_dirichlet_stationary hL hq hp hqd H P G J K (Ioo a b) hS hint hP h1 h2 h3
  exact ⟨A,m,P,G,J,K,dq,hA,hcard 0,hill_moving_polynomial_periodic B (hill_moving_divisor_periodic hL hq hp B hB),fun t => ⟨hmon t,hd t⟩,hqd,
    fun t => ⟨hG t,hJ t,hK t⟩,h1,h2,h3,hi,htr,hstat⟩


theorem hill_real_polynomial_eval_ext (P Q : ℝ[X])
    (h : ∀ E : ℝ, P.eval E=Q.eval E) : P=Q := by
  apply sub_eq_zero.mp
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply (Set.infinite_univ : (Set.univ : Set ℝ).Infinite).mono
  intro E _
  change (P-Q).eval E=0
  rw [Polynomial.eval_sub,h E,sub_self]

theorem hill_periodic_jet {f g : ℝ → ℝ} {L : ℝ} (hp : Function.Periodic f L)
    (h : ∀ t, HasDerivAt f (g t) t) : Function.Periodic g L := by
  intro t
  have hh : HasDerivAt (fun x => f (x+L)) (g (t+L)) t := by
    simpa [Function.comp_def] using (h (t+L)).comp t ((hasDerivAt_id t).add_const L)
  have he : (fun x => f (x+L))=f := funext hp
  rw [he] at hh
  exact hh.unique (h t)

theorem hill_periodic_polynomial_jet {P G : ℝ → ℝ[X]} {L : ℝ}
    (hp : Function.Periodic P L)
    (h : ∀ E t, HasDerivAt (fun x => (P x).eval E) ((G t).eval E) t) : Function.Periodic G L := by
  intro t
  apply hill_real_polynomial_eval_ext
  intro E
  exact hill_periodic_jet (fun x => congrArg (fun p : ℝ[X] => p.eval E) (hp x)) (h E) t

theorem hill_periodic_iterated_derivative {f : ℝ → ℝ} {L : ℝ}
    (hf : HillSmooth f) (hp : Function.Periodic f L) (n : ℕ) :
    Function.Periodic (iteratedDeriv n f) L := by
  induction n generalizing f with
  | zero => simpa using hp
  | succ n ih =>
    rw [iteratedDeriv_succ']
    exact ih (hill_smooth_deriv hf) (hill_periodic_jet hp (hill_smooth_hasDerivAt hf))

theorem hill_smooth_iterated_derivative {f : ℝ → ℝ} (hf : HillSmooth f) (n : ℕ) :
    HillSmooth (iteratedDeriv n f) := by
  induction n generalizing f with
  | zero => simpa using hf
  | succ n ih => rw [iteratedDeriv_succ']; exact ih (hill_smooth_deriv hf)

theorem hill_smooth_periodic_all_derivative_bounds {f : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hf : HillSmooth f) (hp : Function.Periodic f L) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, |iteratedDeriv n f t| ≤ C := by
  obtain ⟨C,hC,hb⟩ := hill_periodic_potential_bound (iteratedDeriv n f) L hL.ne'
    (hill_smooth_iterated_derivative hf n).continuous (hill_periodic_iterated_derivative hf hp n)
  exact ⟨C+1,by linarith,fun t => (hb t).trans (by linarith)⟩

/-- All coefficient derivatives needed for the genuine elliptic
Sobolev-core argument are bounded, with no added regularity hypothesis. -/
theorem hill_gapless_periodic_lax_coefficients {q : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hb : Ici (0:ℝ) ⊆ hillRealSpectrum hq) :
    ∃ (A : Finset ℝ) (m : ℕ) (P : ℝ → ℝ[X]),
      (∀ E, E∈A ↔ HillSimpleEdge hL hq hp E) ∧ A.card=2*m+1 ∧
      (∀ t, (P t).Monic ∧ (P t).natDegree=m) ∧ Function.Periodic P L ∧
      HillSmooth q ∧ (∀ j, HillSmooth (fun t => (P t).coeff j)) ∧
      (∀ n, ∃ C : ℝ, 0 < C ∧ ∀ t, |iteratedDeriv n q t| ≤ C) ∧
      (∀ j n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ t, |iteratedDeriv n (fun x => (P x).coeff j) t| ≤ C) ∧
      ∀ u : ℝ → ℝ, HillSmooth u →
        hillLaxL q (hillLaxA m q P u)=hillLaxA m q P (hillLaxL q u) ∧
        hillLaxA m q P (hillLaxA m q P u)=(fun t => -hillLaxPolynomial q (hillEndpointPolynomial A) u t) := by
  obtain ⟨A,m,P,G,J,K,dq,hA,hcard,hper,hm,hqd,hd,h1,h2,h3,hi,htr,hs⟩ :=
    hill_gapless_periodic_stationary_data hL hq hp hb
  have hP : ∀ t, (P t).natDegree ≤ m := fun t => (hm t).2.le
  have hG : ∀ t, (G t).natDegree ≤ m := fun t => (hd t).1
  have hJ : ∀ t, (J t).natDegree ≤ m := fun t => (hd t).2.1
  have hK : ∀ t, (K t).natDegree ≤ m := fun t => (hd t).2.2
  obtain ⟨hqS,_,hpS,_,_,_⟩ := hill_stationary_smooth_all P G J K (hillEndpointPolynomial A)
    hP hG hqd h1 h2 h3 htr hs
  have hf := hill_smooth_polynomial_coeff P hP hpS
  have hc := hill_lax_commutation_all_degrees P G J K hqS hf (fun t => (hm t).1)
    (fun t => (hm t).2) hG hJ hK hqd h1 h2 h3 hs
  refine ⟨A,m,P,hA,hcard,hm,hper,hqS,hf,hill_smooth_periodic_all_derivative_bounds hL hqS hp,?_,?_⟩
  · intro j
    exact hill_smooth_periodic_all_derivative_bounds hL (hf j)
      (fun t => congrArg (fun p : ℝ[X] => p.coeff j) (hper t))
  · intro u hu
    exact ⟨hc u hu,hill_lax_square_all_degrees P G J (hillEndpointPolynomial A) hqS hu hf hP hG hJ h1 h2 hi hc⟩

end SAP

namespace SAP
open Polynomial

/-- A stationary solution over a *fixed* spectral polynomial. No claim of
existence for arbitrary abstract data is hidden in this structure. -/
structure HillSAPStationarySolution (m : ℕ) (R : ℝ[X]) where
  q : ℝ → ℝ
  dq : ℝ → ℝ
  P : ℝ → ℝ[X]
  G : ℝ → ℝ[X]
  J : ℝ → ℝ[X]
  K : ℝ → ℝ[X]
  monic : ∀ t, (P t).Monic
  degreeP : ∀ t, (P t).natDegree=m
  degreeG : ∀ t, (G t).natDegree ≤ m
  degreeJ : ∀ t, (J t).natDegree ≤ m
  degreeK : ∀ t, (K t).natDegree ≤ m
  qjet : ∀ t, HasDerivAt q (dq t) t
  jetP : ∀ E t, HasDerivAt (fun x => (P x).eval E) ((G t).eval E) t
  jetG : ∀ E t, HasDerivAt (fun x => (G x).eval E) ((J t).eval E) t
  jetJ : ∀ E t, HasDerivAt (fun x => (J x).eval E) ((K t).eval E) t
  invariant : ∀ t, hillSpectralPolynomial (q t) (P t) (G t) (J t)=R
  trace : ∀ t, q t=R.coeff (2*m)-(X*(P t)^2).coeff (2*m)
  stationary : ∀ t, K t+C 4*(X+C (q t))*G t+C (2*dq t)*P t=0

noncomputable def hillSAPStationaryState {m : ℕ} {R : ℝ[X]} (s : HillSAPStationarySolution m R) :
    HillSampleIndex m → ℝ → ℝ :=
  hillSampleState s.q s.dq (fun t i => (s.P t).eval (hillTraceNode m i))
    (fun t i => (s.G t).eval (hillTraceNode m i)) (fun t i => (s.J t).eval (hillTraceNode m i))

theorem hill_stationary_state_smooth {m : ℕ} {R : ℝ[X]} (s : HillSAPStationarySolution m R) :
    ∀ a, HillSmooth (hillSAPStationaryState s a) := by
  obtain ⟨hq,hdq,hP,hG,hJ,_⟩ := hill_stationary_smooth_all s.P s.G s.J s.K R
    (fun t => (s.degreeP t).le) s.degreeG s.qjet s.jetP s.jetG s.jetJ s.trace s.stationary
  exact hill_sample_state_smooth hq hdq (fun i => ⟨hP _,hG _,hJ _⟩)

theorem hill_stationary_state_ode {m : ℕ} {R : ℝ[X]} (s : HillSAPStationarySolution m R) :
    ∀ a t, HasDerivAt (hillSAPStationaryState s a)
      (hillQuadValue (hillSAPStationaryState s) (hillSampleRhs m a) t) t := by
  unfold hillSAPStationaryState
  apply hill_sample_rhs_exact s.qjet
  · exact hill_trace_sample_second_jet s.P s.G s.J R (fun t => (s.degreeP t).le) s.degreeG s.jetP s.jetG s.trace s.qjet
  · exact fun i t => s.jetP _ t
  · exact fun i t => s.jetG _ t
  · intro i t
    rw [← hill_stationary_eval_rhs s.stationary (hillTraceNode m i) t]
    exact s.jetJ _ t

theorem hill_stationary_seed_determines_state {m : ℕ} {R : ℝ[X]} (s v : HillSAPStationarySolution m R)
    (t : ℝ) (hP : s.P t=v.P t) (hG : s.G t=v.G t) :
    ∀ a, hillSAPStationaryState s a t=hillSAPStationaryState v a t := by
  have hq : s.q t=v.q t := by rw [s.trace t,v.trace t,hP]
  have hdq : s.dq t=v.dq t := by
    rw [hill_trace_derivative_formula s.P s.G R (fun x => (s.degreeP x).le) s.degreeG s.jetP s.trace s.qjet t,
      hill_trace_derivative_formula v.P v.G R (fun x => (v.degreeP x).le) v.degreeG v.jetP v.trace v.qjet t,hP,hG]
  have hJ : s.J t=v.J t := by
    apply hill_initial_second_jet_unique (s.q t) (s.P t) (s.G t) (s.J t) (v.J t) R (s.monic t).ne_zero (s.invariant t)
    rw [hq,hP,hG]
    exact v.invariant t
  intro a
  rcases a with b | ⟨k,i⟩
  · cases b
    · exact hq
    · exact hdq
  · fin_cases k <;> simp [hillSAPStationaryState,hillSampleState,hP,hG,hJ]

theorem hill_stationary_seed_global_state_unique {m : ℕ} {R : ℝ[X]} (s v : HillSAPStationarySolution m R)
    (t : ℝ) (hP : s.P t=v.P t) (hG : s.G t=v.G t) :
    hillSAPStationaryState s=hillSAPStationaryState v :=
  hill_quadratic_ode_global_unique _ _ (hillSampleRhs m) (hill_stationary_state_smooth s)
    (hill_stationary_state_smooth v) (hill_stationary_state_ode s) (hill_stationary_state_ode v) t
    (hill_stationary_seed_determines_state s v t hP hG)

theorem hill_stationary_seed_global_potential_unique {m : ℕ} {R : ℝ[X]} (s v : HillSAPStationarySolution m R)
    (t : ℝ) (hP : s.P t=v.P t) (hG : s.G t=v.G t) : s.q=v.q := by
  exact congrFun (hill_stationary_seed_global_state_unique s v t hP hG) (.inl false)

theorem hill_stationary_actual_solution_exists {q : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hb : Ici (0:ℝ) ⊆ hillRealSpectrum hq) :
    ∃ (A : Finset ℝ) (m : ℕ) (s : HillSAPStationarySolution m (hillEndpointPolynomial A)),
      (∀ E, E∈A ↔ HillSimpleEdge hL hq hp E) ∧ A.card=2*m+1 ∧ s.q=q ∧
      Function.Periodic s.P L ∧ Function.Periodic s.G L ∧ Function.Periodic s.J L ∧ Function.Periodic s.K L := by
  obtain ⟨A,m,P,G,J,K,dq,hA,hcard,hper,hm,hqd,hd,h1,h2,h3,hi,htr,hs⟩ :=
    hill_gapless_periodic_stationary_data hL hq hp hb
  let s : HillSAPStationarySolution m (hillEndpointPolynomial A) :=
    ⟨q,dq,P,G,J,K,fun t => (hm t).1,fun t => (hm t).2,fun t => (hd t).1,
      fun t => (hd t).2.1,fun t => (hd t).2.2,hqd,h1,h2,h3,hi,htr,hs⟩
  have hG := hill_periodic_polynomial_jet hper h1
  have hJ := hill_periodic_polynomial_jet hG h2
  have hK := hill_periodic_polynomial_jet hJ h3
  exact ⟨A,m,s,hA,hcard,rfl,hper,hG,hJ,hK⟩

/-- The first divisor jet is uniquely determined by its values at the
m distinct divisor points, including the empty divisor in genus zero. -/
theorem hill_divisor_first_jet_unique {m : ℕ} (μ : Fin m → ℝ) (hμ : Function.Injective μ)
    (G J : ℝ[X]) (hG : G.degree < (m:WithBot ℕ)) (hJ : J.degree < (m:WithBot ℕ))
    (h : ∀ i, G.eval (μ i)=J.eval (μ i)) : G=J := by
  have h1 : G=Lagrange.interpolate Finset.univ μ (fun i => G.eval (μ i)) := by
    apply Lagrange.eq_interpolate (fun i _ j _ he => hμ he)
    simpa using hG
  have h2 : J=Lagrange.interpolate Finset.univ μ (fun i => J.eval (μ i)) := by
    apply Lagrange.eq_interpolate (fun i _ j _ he => hμ he)
    simpa using hJ
  exact h1.trans ((congrArg (Lagrange.interpolate Finset.univ μ) (funext h)).trans h2.symm)

theorem hill_divisor_first_jet_interpolation {m : ℕ} (μ ν : Fin m → ℝ)
    (hμ : Function.Injective μ) :
    ∃ G : ℝ[X], G.degree < (m:WithBot ℕ) ∧ ∀ i, G.eval (μ i)=2*ν i := by
  refine ⟨Lagrange.interpolate Finset.univ μ (fun i => 2*ν i),?_,?_⟩
  · simpa using (Lagrange.degree_interpolate_lt (s:=Finset.univ) (v:=μ) (fun i => 2*ν i) (fun a _ b _ h => hμ h))
  · intro i
    exact Lagrange.eval_interpolate_at_node _ (fun a _ b _ h => hμ h) (Finset.mem_univ i)

end SAP

#print axioms SAP.hill_sap_complex_halfline_iff
#print axioms SAP.hill_sap_positive_covariance_iff
#print axioms SAP.hill_sap_canonical_iff
#print axioms SAP.hill_sap_endpoint_iff
#print axioms SAP.hill_sap_polynomial_iff
#print axioms SAP.hill_sap_canonical_continuous
#print axioms SAP.hill_sap_canonical_analytic
#print axioms SAP.hill_sap_canonical_radial
#print axioms SAP.hill_sap_main_equivalence
#print axioms SAP.hill_sap_main_integrability
#print axioms SAP.hill_graph_inverse_unique
#print axioms SAP.hill_graph_inverse_graph_iff
#print axioms SAP.hill_graph_inverse_range
#print axioms SAP.hill_graph_inverse_injective
#print axioms SAP.hill_graph_inverse_closed
#print axioms SAP.hill_graph_inverse_difference
#print axioms SAP.hill_graph_inverse_commute
#print axioms SAP.hill_graph_preservation_iff_resolvent
#print axioms SAP.hill_graph_inverse_cross_commute
#print axioms SAP.hill_strong_graph_commutes_symm
#print axioms SAP.hill_strong_graph_commutes_self
#print axioms SAP.hill_joint_shift_dense_commutes
#print axioms SAP.hill_common_core_strong_commutes
#print axioms SAP.hill_actual_graph_inverse
#print axioms SAP.hill_actual_graph_resolvents_commute
#print axioms SAP.hill_actual_lax_strong_commutation_criterion
#print axioms SAP.hill_symmetric_graph_imaginary
#print axioms SAP.hill_symmetric_graph_lower
#print axioms SAP.hill_symmetric_graph_shift_bound
#print axioms SAP.hill_symmetric_graph_antilipschitz
#print axioms SAP.hill_symmetric_graph_closed_range
#print axioms SAP.hill_symmetric_graph_dense_onto
#print axioms SAP.hill_symmetric_graph_onto_inverse
#print axioms SAP.hill_symmetric_graph_dense_inverse
#print axioms SAP.hill_symmetric_graph_adjoint_le
#print axioms SAP.hill_symmetric_graph_adjoint_eq_of_two_onto
#print axioms SAP.hill_selfadjoint_graph_shift_onto
#print axioms SAP.hill_selfadjoint_graph_nonreal_inverse
#print axioms SAP.hill_core_graph_mem
#print axioms SAP.hill_closed_core_graph_mem
#print axioms SAP.hill_closed_core_graph_closed
#print axioms SAP.hill_core_graph_symmetric
#print axioms SAP.hill_graph_closure_symmetric
#print axioms SAP.hill_closed_core_graph_symmetric
#print axioms SAP.hill_closed_core_vertical
#print axioms SAP.hill_closed_core_shift_dense
#print axioms SAP.hill_closed_core_selfadjoint_graph
#print axioms SAP.hill_closed_core_map_graph
#print axioms SAP.hill_one_pair_all_resolvents
#print axioms SAP.hill_core_shift_apply
#print axioms SAP.hill_core_shifts_commute
#print axioms SAP.hill_core_conjugate_shift_product
#print axioms SAP.hill_core_shift_pair_factorization
#print axioms SAP.hill_core_polynomial_joint_range_dense
#print axioms SAP.hill_core_polynomial_single_range_dense
#print axioms SAP.hill_core_square_range_transfer
#print axioms SAP.hill_actual_lax_polynomial_core_closure
#print axioms SAP.hill_quad_value_derivatives_equal
#print axioms SAP.hill_quadratic_ode_initial_jets_unique
#print axioms SAP.hill_quadratic_ode_local_taylor
#print axioms SAP.hill_quadratic_ode_local_unique
#print axioms SAP.hill_quadratic_ode_global_unique
#print axioms SAP.hill_quad_value_translation
#print axioms SAP.hill_quadratic_ode_periodic_iff_return
#print axioms SAP.hill_divisor_lift_equation
#print axioms SAP.hill_divisor_lift_real_allowed
#print axioms SAP.hill_initial_second_jet_unique
#print axioms SAP.hill_initial_second_jet_divisibility
#print axioms SAP.hill_initial_trace_unique
#print axioms SAP.hill_initial_sample_polynomial_unique
#print axioms SAP.hill_initial_state_unique
#print axioms SAP.hill_gapless_periodic_stationary_data
#print axioms SAP.hill_real_polynomial_eval_ext
#print axioms SAP.hill_periodic_jet
#print axioms SAP.hill_periodic_polynomial_jet
#print axioms SAP.hill_periodic_iterated_derivative
#print axioms SAP.hill_smooth_iterated_derivative
#print axioms SAP.hill_smooth_periodic_all_derivative_bounds
#print axioms SAP.hill_gapless_periodic_lax_coefficients
#print axioms SAP.hill_stationary_state_smooth
#print axioms SAP.hill_stationary_state_ode
#print axioms SAP.hill_stationary_seed_determines_state
#print axioms SAP.hill_stationary_seed_global_state_unique
#print axioms SAP.hill_stationary_seed_global_potential_unique
#print axioms SAP.hill_stationary_actual_solution_exists
#print axioms SAP.hill_divisor_first_jet_unique
#print axioms SAP.hill_divisor_first_jet_interpolation

namespace SAP
open Polynomial

/-! S285: positivity of the actual Burchnall--Chaundy polynomial on the
whole real spectrum (including negative bands), and the nonvanishing
polynomial required for the genuine Sobolev-core density argument. -/

theorem hill_actual_endpoint_positive_elliptic {q : ℝ → ℝ} {L E : ℝ}
    (hL : 0 < L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hb : Ici (0:ℝ) ⊆ hillRealSpectrum hq) (A : Finset ℝ)
    (hA : ∀ e, e∈A ↔ HillSimpleEdge hL hq hp e)
    (he : (hillEnergyTrace q L hL hq hp E)^2 < 4) :
    0 < (hillEndpointPolynomial A).eval E := by
  obtain ⟨A',hA',B,_,hB,heq⟩ := hill_gapless_global_normalized_square hL hq hp hb
  have hAA : A'=A := by
    ext e
    exact (hA' e).trans (hA e).symm
  subst A'
  have hBne : (hillEndpointPolynomial (B 0)).eval E ≠ 0 := by
    intro hz
    have hm := (hill_endpoint_polynomial_root_iff (B 0) E).mp hz
    have hd := hill_dirichlet_zero_trace_bound (hillEnergyFrame q L hL hq hp E) hp 0
      ((hB 0 E).mp hm).1
    exact (not_le_of_gt he) hd
  have hd := heq 0 (E:ℂ)
  rw [hill_complex_discriminant_real_restriction,hill_complex_endpoint_product_real,
    hill_complex_endpoint_product_real,hill_complex_moving_dirichlet_real_restriction] at hd
  have hr : (1-(hillEnergyTrace q L hL hq hp E/2)^2)*((hillEndpointPolynomial (B 0)).eval E)^2 =
      (hillEndpointPolynomial A).eval E*(hillMovingDirichlet (hillEnergyFrame q L hL hq hp E) L 0)^2 := by
    exact_mod_cast hd
  have hpos : 0 < 1-(hillEnergyTrace q L hL hq hp E/2)^2 := by nlinarith only [he]
  by_contra! hn
  have hleft := mul_pos hpos (sq_pos_of_ne_zero hBne)
  rw [hr] at hleft
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg _))) hleft

theorem hill_actual_endpoint_nonnegative_spectrum {q : ℝ → ℝ} {L E : ℝ}
    (hL : 0 < L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hb : Ici (0:ℝ) ⊆ hillRealSpectrum hq) (A : Finset ℝ)
    (hA : ∀ e, e∈A ↔ HillSimpleEdge hL hq hp e)
    (he : E∈hillRealSpectrum hq) : 0 ≤ (hillEndpointPolynomial A).eval E := by
  rw [hill_real_spectrum_eq_discriminant hq hp hL] at he
  change (hillEnergyTrace q L hL hq hp E)^2 ≤ 4 at he
  rcases lt_or_eq_of_le he with hlt | heq
  · exact (hill_actual_endpoint_positive_elliptic hL hq hp hb A hA hlt).le
  · rcases hill_real_edge_dichotomy hL hq hp heq with hs | hc
    · exact le_of_eq ((hill_endpoint_polynomial_root_iff A E).mpr ((hA E).mpr hs)).symm
    · obtain ⟨s,hs,ha,hb',hc',hd⟩ := hc
      have hpun := hill_scalar_edge_punctured_elliptic hL hq hp hs ha hb' hc' hd
      have hnear := eventually_nhdsWithin_iff.mp hpun
      by_contra! hn
      have hneg : ∀ᶠ x : ℝ in 𝓝 E, (hillEndpointPolynomial A).eval x < 0 :=
        (hillEndpointPolynomial A).continuousAt (Iio_mem_nhds hn)
      have hh : ∀ᶠ x : ℝ in 𝓝 E, x ≠ E → (hillEnergyTrace q L hL hq hp x)^2 < 4 := by
        filter_upwards [hnear] with x hx hne
        exact hx (show x∈({E}:Set ℝ)ᶜ from hne)
      obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp (hh.and hneg)
      have hmem : dist (E+r/2) E < r := by
        rw [Real.dist_eq,show E+r/2-E=r/2 by ring,abs_of_pos (by linarith : 0<r/2)]
        linarith
      have hx := hball (y:=E+r/2) hmem
      exact (not_lt_of_ge (hill_actual_endpoint_positive_elliptic hL hq hp hb A hA
        (hx.1 (by linarith))).le) hx.2

noncomputable def hillJointDensityPolynomial (A : Finset ℝ) : ℝ[X] :=
  (X^2+1)*(hillEndpointPolynomial A+1)

theorem hill_joint_density_polynomial_eval (A : Finset ℝ) (E : ℝ) :
    (hillJointDensityPolynomial A).eval E=(E^2+1)*((hillEndpointPolynomial A).eval E+1) := by
  simp [hillJointDensityPolynomial]

theorem hill_joint_density_polynomial_lower {q : ℝ → ℝ} {L E : ℝ}
    (hL : 0 < L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hb : Ici (0:ℝ) ⊆ hillRealSpectrum hq) (A : Finset ℝ)
    (hA : ∀ e, e∈A ↔ HillSimpleEdge hL hq hp e)
    (he : E∈hillRealSpectrum hq) : 1 ≤ (hillJointDensityPolynomial A).eval E := by
  rw [hill_joint_density_polynomial_eval]
  have hn := hill_actual_endpoint_nonnegative_spectrum hL hq hp hb A hA he
  nlinarith only [sq_nonneg E,hn,mul_nonneg (sq_nonneg E) hn]

/-! A bounded inverse which preserves an invariant dense core gives actual
range density of the shifted core, not merely density of the domain. -/
section CoreRange
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem hill_core_range_dense_of_right_inverse (D : Submodule ℂ H)
    (S : D →ₗ[ℂ] D) (hD : Dense (↑D : Set H))
    (honto : ∀ x : D, ∃ y : D, S y=x) :
    Dense (Set.range (fun x : D => (S x:H))) := by
  apply hD.mono
  intro x hx
  obtain ⟨y,hy⟩ := honto ⟨x,hx⟩
  exact ⟨y,congrArg (fun a : D => (a:H)) hy⟩

theorem hill_core_composition_surjective (D : Submodule ℂ H)
    (S T : D →ₗ[ℂ] D) (hs : Function.Surjective S) (ht : Function.Surjective T) :
    Function.Surjective (S.comp T) := by
  intro x
  obtain ⟨y,hy⟩ := hs x
  obtain ⟨z,hz⟩ := ht y
  exact ⟨z,by change S (T z)=x; rw [hz,hy]⟩

theorem hill_core_shift_surjective_of_inverse_preserves {G : Submodule ℂ (H × H)}
    {z : ℂ} {B : H →L[ℂ] H} (hB : HillGraphInverse G z B)
    (D : Submodule ℂ H) (S : D →ₗ[ℂ] D)
    (hS : ∀ x : D, ((x:H),(S x:H))∈G)
    (hv : ∀ y : H, ((0:H),y)∈G → y=0)
    (hBpres : ∀ x : D, B (x:H)∈D) :
    Function.Surjective (hillSAPCoreShift D S z) := by
  intro x
  let y : D := ⟨B (x:H),hBpres x⟩
  have hp := G.sub_mem (hS y) (hB.1 (x:H))
  change ((y:H)-B (x:H),(S y:H)-((x:H)+z • B (x:H)))∈G at hp
  have he : ((0:H),(S y:H)-((x:H)+z • B (x:H)))∈G := by
    simpa only [show (y:H)=B (x:H) from rfl,sub_self] using hp
  have hy := sub_eq_zero.mp (hv _ he)
  refine ⟨y,Subtype.ext ?_⟩
  change (S y:H)-z • B (x:H)=(x:H)
  rw [hy,add_sub_cancel_right]

end CoreRange
end SAP

#print axioms SAP.hill_actual_endpoint_positive_elliptic
#print axioms SAP.hill_actual_endpoint_nonnegative_spectrum
#print axioms SAP.hill_joint_density_polynomial_eval
#print axioms SAP.hill_joint_density_polynomial_lower
#print axioms SAP.hill_core_range_dense_of_right_inverse
#print axioms SAP.hill_core_composition_surjective
#print axioms SAP.hill_core_shift_surjective_of_inverse_preserves

namespace SAP
open Polynomial

/-- Every complex root of the polynomial needed for joint core density
lies in the actual resolvent of the already constructed Hill operator. -/
theorem hill_joint_density_complex_roots_resolvent {q : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hb : Ici (0:ℝ) ⊆ hillRealSpectrum hq) (A : Finset ℝ)
    (hA : ∀ e, e∈A ↔ HillSimpleEdge hL hq hp e) (z : ℂ)
    (hroot : (z^2+1)*(hillComplexEndpointProduct A z+1)=0) :
    HillComplexResolvent hq z := by
  by_contra hn
  have hz : z∈hillComplexSpectrum hq := hn
  rw [hill_complex_spectrum_identification hq hp hL] at hz
  change z.im=0 ∧ (hillEnergyTrace q L hL hq hp z.re)^2 ≤ 4 at hz
  have he : z.re∈hillRealSpectrum hq := by
    rw [hill_real_spectrum_eq_discriminant hq hp hL]
    exact hz.2
  have hlow := hill_joint_density_polynomial_lower hL hq hp hb A hA he
  rw [hill_joint_density_polynomial_eval] at hlow
  have hreal : (z.re:ℂ)=z := hill_complex_real_energy_of_im_zero z hz.1
  have hroot' : ((z.re:ℂ)^2+1)*(hillComplexEndpointProduct A (z.re:ℂ)+1)=0 := by
    rw [hreal]
    exact hroot
  rw [hill_complex_endpoint_product_real] at hroot'
  have hzero : (z.re^2+1)*((hillEndpointPolynomial A).eval z.re+1)=0 := by
    exact_mod_cast hroot'
  linarith only [hlow,hzero]

end SAP
#print axioms SAP.hill_joint_density_complex_roots_resolvent

namespace SAP
open Polynomial

/-! S286: concrete skew symmetry, using a Green concomitant rather than
an abstract formal-adjoint hypothesis. The tail commutator is exactly
what cancels the non-skew first-order summands. -/

noncomputable def hillLaxTail (q : ℝ → ℝ) (f : ℕ → ℝ → ℝ) : ℕ → ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0,j,u => hillLaxB (f j) u
  | n+1,j,u => fun t => hillLaxB (f j) u t + hillLaxTail q f n (j+1) (hillLaxL q u) t

theorem hill_lax_tail_smooth {q : ℝ → ℝ} {f : ℕ → ℝ → ℝ}
    (hq : HillSmooth q) (hf : ∀ j, HillSmooth (f j)) (n j : ℕ)
    {u : ℝ → ℝ} (hu : HillSmooth u) : HillSmooth (hillLaxTail q f n j u) := by
  induction n generalizing j u with
  | zero => exact hill_lax_B_smooth (hf j) hu
  | succ n ih =>
    exact hill_smooth_add (hill_lax_B_smooth (hf j) hu)
      (ih (j+1) (hill_lax_L_smooth hq hu))

theorem hill_lax_tail_sum (q : ℝ → ℝ) (f : ℕ → ℝ → ℝ) (n j : ℕ) (u : ℝ → ℝ) (t : ℝ) :
    hillLaxTail q f n j u t = ∑ k ∈ Finset.range (n+1), hillLaxB (f (j+k)) (hillLaxPower q k u) t := by
  induction n generalizing j u with
  | zero => simp [hillLaxTail,hillLaxPower]
  | succ n ih =>
    rw [hillLaxTail,Finset.sum_range_succ' (fun k => hillLaxB (f (j+k)) (hillLaxPower q k u) t) (n+1)]
    dsimp only
    rw [ih]
    rw [add_comm (hillLaxB (f j) u t)]
    have he : hillLaxB (f (j+0)) (hillLaxPower q 0 u) t=hillLaxB (f j) u t := rfl
    rw [he]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [hill_lax_power_shift,show j+1+k=j+(k+1) by omega]

theorem hill_lax_tail_actual (m : ℕ) (q : ℝ → ℝ) (P : ℝ → ℝ[X]) (u : ℝ → ℝ) :
    hillLaxTail q (fun j t => (P t).coeff j) m 0 u = hillLaxA m q P u := by
  funext t
  rw [hill_lax_tail_sum]
  simp only [Nat.zero_add,hillLaxA]

theorem hill_lax_L_add_smooth (q : ℝ → ℝ) {u v : ℝ → ℝ}
    (hu : HillSmooth u) (hv : HillSmooth v) :
    hillLaxL q (fun t => u t+v t) = (fun t => hillLaxL q u t+hillLaxL q v t) := by
  have h1 : deriv (fun t => u t+v t) = (fun t => deriv u t+deriv v t) :=
    funext (fun t => ((hill_smooth_hasDerivAt hu t).add (hill_smooth_hasDerivAt hv t)).deriv)
  have h2 : deriv (fun t => deriv u t+deriv v t) = (fun t => deriv (deriv u) t+deriv (deriv v) t) :=
    funext (fun t => ((hill_smooth_hasDerivAt (hill_smooth_deriv hu) t).add
      (hill_smooth_hasDerivAt (hill_smooth_deriv hv) t)).deriv)
  unfold hillLaxL
  rw [h1,h2]
  funext t
  ring

/-- Local stationary recurrence written without a negative natural index. -/
def HillTailStationary (q : ℝ → ℝ) (f c : ℕ → ℝ → ℝ) : Prop :=
  (∀ j t, c (j+1) t = deriv (f j) t) ∧
  (∀ j t, deriv (deriv (deriv (f j))) t / 2 + 2*q t*deriv (f j) t + deriv q t*f j t = -2*c j t)

theorem hill_lax_tail_commutator {q : ℝ → ℝ} {f c : ℕ → ℝ → ℝ}
    (hq : HillSmooth q) (hf : ∀ j, HillSmooth (f j)) (hs : HillTailStationary q f c)
    (n j : ℕ) (htop : ∀ t, deriv (f (j+n)) t=0) {u : ℝ → ℝ} (hu : HillSmooth u) (t : ℝ) :
    hillLaxL q (hillLaxTail q f n j u) t - hillLaxTail q f n j (hillLaxL q u) t = -2*c j t*u t := by
  induction n generalizing j u with
  | zero =>
    simp only [hillLaxTail]
    rw [hill_lax_local_commutator hq (hf j) hu,hs.2 j t]
    rw [show deriv (f j) t=0 by simpa only [Nat.add_zero] using htop t]
    ring
  | succ n ih =>
    have ht : ∀ x, deriv (f (j+1+n)) x=0 := by
      intro x
      rw [show j+1+n=j+(n+1) by omega]
      exact htop x
    have hnext := ih (j+1) ht (hill_lax_L_smooth hq hu)
    rw [hs.1 j t] at hnext
    have hlocal := hill_lax_local_commutator hq (hf j) hu t
    rw [hs.2 j t] at hlocal
    simp only [hillLaxTail]
    rw [hill_lax_L_add_smooth q (hill_lax_B_smooth (hf j) hu)
      (hill_lax_tail_smooth hq hf n (j+1) (hill_lax_L_smooth hq hu))]
    dsimp only
    nlinarith only [hlocal,hnext]

noncomputable def hillLaxGreen (u v : ℝ → ℝ) : ℝ → ℝ :=
  fun t => u t*deriv v t-deriv u t*v t

theorem hill_lax_green_derivative {q u v : ℝ → ℝ} (hu : HillSmooth u) (hv : HillSmooth v) (t : ℝ) :
    HasDerivAt (hillLaxGreen u v) (hillLaxL q u t*v t-u t*hillLaxL q v t) t := by
  have h := ((hill_smooth_hasDerivAt hu t).mul (hill_smooth_hasDerivAt (hill_smooth_deriv hv) t)).sub
    ((hill_smooth_hasDerivAt (hill_smooth_deriv hu) t).mul (hill_smooth_hasDerivAt hv t))
  change HasDerivAt (hillLaxGreen u v) _ t at h
  convert h using 1
  unfold hillLaxL
  ring

theorem hill_lax_B_pair_derivative {f u v : ℝ → ℝ}
    (hf : HillSmooth f) (hu : HillSmooth u) (hv : HillSmooth v) (t : ℝ) :
    HasDerivAt (fun x => f x*u x*v x)
      (u t*hillLaxB f v t+hillLaxB f u t*v t+2*deriv f t*u t*v t) t := by
  have h := ((hill_smooth_hasDerivAt hf t).mul (hill_smooth_hasDerivAt hu t)).mul
    (hill_smooth_hasDerivAt hv t)
  convert h using 1
  unfold hillLaxB
  change _ = (deriv f t * u t + f t * deriv u t) * v t + (f t * u t) * deriv v t
  ring

noncomputable def hillLaxConcomitant (q : ℝ → ℝ) (f : ℕ → ℝ → ℝ) : ℕ → ℕ → (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ)
  | 0,j,u,v => fun t => f j t*u t*v t
  | n+1,j,u,v => fun t => f j t*u t*v t +
    hillLaxConcomitant q f n (j+1) u (hillLaxL q v) t +
    hillLaxGreen (hillLaxTail q f n (j+1) u) v t

/-- Actual pointwise Green identity for the odd-order Lax expression.
The top coefficient is constant; no formal-adjoint equality is assumed. -/
theorem hill_lax_concomitant_derivative {q : ℝ → ℝ} {f c : ℕ → ℝ → ℝ}
    (hq : HillSmooth q) (hf : ∀ j, HillSmooth (f j)) (hs : HillTailStationary q f c)
    (n j : ℕ) (htop : ∀ t, deriv (f (j+n)) t=0) {u v : ℝ → ℝ}
    (hu : HillSmooth u) (hv : HillSmooth v) (t : ℝ) :
    HasDerivAt (hillLaxConcomitant q f n j u v)
      (u t*hillLaxTail q f n j v t+hillLaxTail q f n j u t*v t) t := by
  induction n generalizing j u v with
  | zero =>
    have h := hill_lax_B_pair_derivative (hf j) hu hv t
    rw [show deriv (f j) t=0 by simpa only [Nat.add_zero] using htop t] at h
    simpa [hillLaxConcomitant,hillLaxTail] using h
  | succ n ih =>
    have ht : ∀ x, deriv (f (j+1+n)) x=0 := by
      intro x
      rw [show j+1+n=j+(n+1) by omega]
      exact htop x
    have hcomm := hill_lax_tail_commutator hq hf hs n (j+1) ht hu t
    rw [hs.1 j t] at hcomm
    have h := ((hill_lax_B_pair_derivative (hf j) hu hv t).add
      (ih (j+1) ht hu (hill_lax_L_smooth hq hv))).add
      (hill_lax_green_derivative (q:=q) (hill_lax_tail_smooth hq hf n (j+1) hu) hv t)
    have he : hillLaxL q (hillLaxTail q f n (j+1) u) t =
        hillLaxTail q f n (j+1) (hillLaxL q u) t-2*deriv (f j) t*u t := by linarith only [hcomm]
    rw [he] at h
    change HasDerivAt (hillLaxConcomitant q f (n+1) j u v) _ t at h
    convert h using 1
    simp only [hillLaxTail]
    ring

theorem hill_lax_L_compact_support (q : ℝ → ℝ) {u : ℝ → ℝ} (hu : HasCompactSupport u) :
    HasCompactSupport (hillLaxL q u) := by
  exact hu.deriv.deriv.neg.sub (hu.mul_left (f:=q))

theorem hill_lax_B_compact_support (f : ℝ → ℝ) {u : ℝ → ℝ} (hu : HasCompactSupport u) :
    HasCompactSupport (hillLaxB f u) := by
  have h1 : HasCompactSupport (fun t => f t*deriv u t) := hu.deriv.mul_left
  have h2 : HasCompactSupport (fun t => deriv f t*u t) := hu.mul_left
  have h3 : HasCompactSupport (fun t => deriv f t*u t/2) := by
    have h := h2.mul_right (f':=fun _ : ℝ => (2:ℝ)⁻¹)
    change HasCompactSupport (fun t => deriv f t*u t*(2:ℝ)⁻¹) at h
    simpa only [div_eq_mul_inv] using h
  exact h1.sub h3

theorem hill_lax_tail_compact_support (q : ℝ → ℝ) (f : ℕ → ℝ → ℝ) (n j : ℕ)
    {u : ℝ → ℝ} (hu : HasCompactSupport u) : HasCompactSupport (hillLaxTail q f n j u) := by
  induction n generalizing j u with
  | zero => exact hill_lax_B_compact_support (f j) hu
  | succ n ih =>
    exact (hill_lax_B_compact_support (f j) hu).add
      (ih (j+1) (hill_lax_L_compact_support q hu))

theorem hill_lax_green_compact_support {u : ℝ → ℝ} (v : ℝ → ℝ) (hu : HasCompactSupport u) :
    HasCompactSupport (hillLaxGreen u v) := by
  exact (hu.mul_right (f':=deriv v)).sub (hu.deriv.mul_right (f':=v))

theorem hill_lax_concomitant_compact_support (q : ℝ → ℝ) (f : ℕ → ℝ → ℝ) (n j : ℕ)
    {u : ℝ → ℝ} (v : ℝ → ℝ) (hu : HasCompactSupport u) :
    HasCompactSupport (hillLaxConcomitant q f n j u v) := by
  induction n generalizing j v with
  | zero => exact (hu.mul_left (f:=f j)).mul_right (f':=v)
  | succ n ih =>
    exact (((hu.mul_left (f:=f j)).mul_right (f':=v)).add
      (ih (j+1) (hillLaxL q v))).add
      (hill_lax_green_compact_support v (hill_lax_tail_compact_support q f n (j+1) hu))

/-- Integration of the concrete Green identity over the whole line. -/
theorem hill_lax_tail_real_skew {q : ℝ → ℝ} {f c : ℕ → ℝ → ℝ}
    (hq : HillSmooth q) (hf : ∀ j, HillSmooth (f j)) (hs : HillTailStationary q f c)
    (n j : ℕ) (htop : ∀ t, deriv (f (j+n)) t=0) {u v : ℝ → ℝ}
    (hu : HillSmooth u) (hv : HillSmooth v) (hcu : HasCompactSupport u) :
    (∫ t : ℝ, u t*hillLaxTail q f n j v t) = -(∫ t : ℝ, hillLaxTail q f n j u t*v t) := by
  have hder := hill_lax_concomitant_derivative hq hf hs n j htop hu hv
  have hc := hill_lax_concomitant_compact_support q f n j v hcu
  have h1 : Integrable (fun t => u t*hillLaxTail q f n j v t) volume :=
    (hu.continuous.mul (hill_lax_tail_smooth hq hf n j hv).continuous).integrable_of_hasCompactSupport hcu.mul_right
  have h2 : Integrable (fun t => hillLaxTail q f n j u t*v t) volume :=
    ((hill_lax_tail_smooth hq hf n j hu).continuous.mul hv.continuous).integrable_of_hasCompactSupport
      (hill_lax_tail_compact_support q f n j hcu).mul_right
  have h0 := MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable hder (h1.add h2)
    ((continuous_iff_continuousAt.mpr (fun t => (hder t).continuousAt)).integrable_of_hasCompactSupport hc)
  rw [integral_add h1 h2] at h0
  linarith only [h0]

/-- The stationary coefficient equations supply the recurrence of S286. -/
theorem hill_stationary_tail_recurrence {m : ℕ} {q dq : ℝ → ℝ} (P G J K : ℝ → ℝ[X])
    (hP : ∀ t, (P t).natDegree ≤ m) (hG : ∀ t, (G t).natDegree ≤ m)
    (hJ : ∀ t, (J t).natDegree ≤ m) (hK : ∀ t, (K t).natDegree ≤ m)
    (hqd : ∀ t, HasDerivAt q (dq t) t)
    (h1 : ∀ E t, HasDerivAt (fun x => (P x).eval E) ((G t).eval E) t)
    (h2 : ∀ E t, HasDerivAt (fun x => (G x).eval E) ((J t).eval E) t)
    (h3 : ∀ E t, HasDerivAt (fun x => (J x).eval E) ((K t).eval E) t)
    (hs : ∀ t, K t+C 4*(X+C (q t))*G t+C (2*dq t)*P t=0) :
    HillTailStationary q (fun j t => (P t).coeff j)
      (fun j t => match j with | 0 => 0 | k+1 => (G t).coeff k) := by
  have hj := hill_lax_coefficient_jets P G J K hP hG hJ hK h1 h2 h3
  constructor
  · intro j t
    rw [(hj j).1]
  · intro j t
    rw [(hj j).2.2,(hj j).1,(hqd t).deriv]
    cases j with
    | zero => simpa using hill_lax_stationary_coefficient_zero (q t) (dq t) (P t) (G t) (K t) (hs t)
    | succ j =>
      change (K t).coeff (j+1)/2+2*q t*(G t).coeff (j+1)+dq t*(P t).coeff (j+1) = -2*(G t).coeff j
      linarith only [hill_lax_stationary_coefficient_succ (q t) (dq t) (P t) (G t) (K t) (hs t) j]

/-- Concrete real skew symmetry for the actual stationary Lax expression,
with no assumed symmetry of the differential operator. -/
theorem hill_stationary_actual_lax_real_skew {m : ℕ} {q dq : ℝ → ℝ}
    (P G J K : ℝ → ℝ[X]) (hq : HillSmooth q)
    (hf : ∀ j, HillSmooth (fun t => (P t).coeff j))
    (hm : ∀ t, (P t).Monic ∧ (P t).natDegree=m)
    (hG : ∀ t, (G t).natDegree ≤ m) (hJ : ∀ t, (J t).natDegree ≤ m)
    (hK : ∀ t, (K t).natDegree ≤ m) (hqd : ∀ t, HasDerivAt q (dq t) t)
    (h1 : ∀ E t, HasDerivAt (fun x => (P x).eval E) ((G t).eval E) t)
    (h2 : ∀ E t, HasDerivAt (fun x => (G x).eval E) ((J t).eval E) t)
    (h3 : ∀ E t, HasDerivAt (fun x => (J x).eval E) ((K t).eval E) t)
    (hs : ∀ t, K t+C 4*(X+C (q t))*G t+C (2*dq t)*P t=0)
    {u v : ℝ → ℝ} (hu : HillSmooth u) (hv : HillSmooth v) (hcu : HasCompactSupport u) :
    (∫ t : ℝ, u t*hillLaxA m q P v t) = -(∫ t : ℝ, hillLaxA m q P u t*v t) := by
  have ht : ∀ t, deriv (fun x => (P x).coeff (0+m)) t=0 := by
    intro t
    have he : (fun x => (P x).coeff (0+m))=(fun _ : ℝ => (1:ℝ)) := by
      funext x
      simpa only [Nat.zero_add] using hill_monic_top_coeff (P x) (hm x).1 (hm x).2
    rw [he,deriv_const]
  have hr := hill_stationary_tail_recurrence P G J K (fun t => (hm t).2.le) hG hJ hK hqd h1 h2 h3 hs
  have hh := hill_lax_tail_real_skew hq hf hr m 0 ht hu hv hcu
  rw [hill_lax_tail_actual m q P u,hill_lax_tail_actual m q P v] at hh
  exact hh

end SAP

#print axioms SAP.hill_lax_tail_smooth
#print axioms SAP.hill_lax_tail_sum
#print axioms SAP.hill_lax_tail_actual
#print axioms SAP.hill_lax_L_add_smooth
#print axioms SAP.hill_lax_tail_commutator
#print axioms SAP.hill_lax_green_derivative
#print axioms SAP.hill_lax_B_pair_derivative
#print axioms SAP.hill_lax_concomitant_derivative
#print axioms SAP.hill_lax_L_compact_support
#print axioms SAP.hill_lax_B_compact_support
#print axioms SAP.hill_lax_tail_compact_support
#print axioms SAP.hill_lax_green_compact_support
#print axioms SAP.hill_lax_concomitant_compact_support
#print axioms SAP.hill_lax_tail_real_skew
#print axioms SAP.hill_stationary_tail_recurrence
#print axioms SAP.hill_stationary_actual_lax_real_skew

namespace SAP
open Polynomial

/-! S287: concrete compact smooth test functions and complexification.
The differential identities below use actual representatives, not arbitrary
abstract operators. The higher graph-norm density obligation is separate. -/

def HillTest (u : ℝ → ℝ) : Prop := HillSmooth u ∧ HasCompactSupport u

theorem hill_test_zero : HillTest (fun _ : ℝ => (0:ℝ)) := by
  refine ⟨hill_smooth_const 0, ?_⟩
  change IsCompact (closure (Function.support (fun _ : ℝ => (0 : ℝ))))
  have he : Function.support (fun _ : ℝ => (0 : ℝ)) = ∅ := by
    ext t
    simp [Function.support]
  rw [he, closure_empty]
  exact isCompact_empty

theorem hill_test_add {u v : ℝ → ℝ} (hu : HillTest u) (hv : HillTest v) :
    HillTest (fun t => u t+v t) := ⟨hill_smooth_add hu.1 hv.1,hu.2.add hv.2⟩

theorem hill_test_neg {u : ℝ → ℝ} (hu : HillTest u) :
    HillTest (fun t => -u t) := ⟨hill_smooth_neg hu.1,hu.2.neg⟩

theorem hill_test_scale {u : ℝ → ℝ} (hu : HillTest u) (c : ℝ) :
    HillTest (fun t => c*u t) := ⟨hill_smooth_mul (hill_smooth_const c) hu.1,hu.2.mul_left⟩

theorem hill_test_deriv {u : ℝ → ℝ} (hu : HillTest u) : HillTest (deriv u) :=
  ⟨hill_smooth_deriv hu.1,hu.2.deriv⟩

theorem hill_test_iteratedDeriv {u : ℝ → ℝ} (hu : HillTest u) (n : ℕ) :
    HillTest (iteratedDeriv n u) := by
  induction n with
  | zero => simpa using hu
  | succ n ih => rw [iteratedDeriv_succ]; exact hill_test_deriv ih

theorem hill_test_mul {u f : ℝ → ℝ} (hu : HillTest u) (hf : HillSmooth f) :
    HillTest (fun t => f t*u t) := ⟨hill_smooth_mul hf hu.1,hu.2.mul_left⟩

theorem hill_test_L {q u : ℝ → ℝ} (hq : HillSmooth q) (hu : HillTest u) :
    HillTest (hillLaxL q u) := ⟨hill_lax_L_smooth hq hu.1,hill_lax_L_compact_support q hu.2⟩

theorem hill_test_B {f u : ℝ → ℝ} (hf : HillSmooth f) (hu : HillTest u) :
    HillTest (hillLaxB f u) := ⟨hill_lax_B_smooth hf hu.1,hill_lax_B_compact_support f hu.2⟩

theorem hill_test_power {q u : ℝ → ℝ} (hq : HillSmooth q) (hu : HillTest u) (n : ℕ) :
    HillTest (hillLaxPower q n u) := by
  induction n with
  | zero => exact hu
  | succ n ih => exact hill_test_L hq ih

theorem hill_test_A {q u : ℝ → ℝ} (hq : HillSmooth q) (hu : HillTest u)
    (m : ℕ) (P : ℝ → ℝ[X]) (hf : ∀ j, HillSmooth (fun t => (P t).coeff j)) :
    HillTest (hillLaxA m q P u) := by
  refine ⟨hill_lax_A_smooth P hq hu.1 hf,?_⟩
  rw [← hill_lax_tail_actual m q P u]
  exact hill_lax_tail_compact_support q (fun j t => (P t).coeff j) m 0 hu.2

theorem hill_test_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ j ∈ s, HillTest (f j)) : HillTest (fun t => ∑ j ∈ s, f j t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hill_test_zero
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert ha] using hill_test_add h1 h2

theorem hill_test_polynomial {q u : ℝ → ℝ} (hq : HillSmooth q) (hu : HillTest u) (R : ℝ[X]) :
    HillTest (hillLaxPolynomial q R u) := by
  rw [show hillLaxPolynomial q R u = (fun t => ∑ j ∈ Finset.range (R.natDegree+1),
      R.coeff j*hillLaxPower q j u t) from funext (hill_lax_polynomial_range q u R le_rfl)]
  exact hill_test_sum _ _ (fun j _ => hill_test_scale (hill_test_power hq hu j) (R.coeff j))

theorem hill_test_integrable {u : ℝ → ℝ} (hu : HillTest u) : Integrable u volume :=
  hu.1.continuous.integrable_of_hasCompactSupport hu.2

theorem hill_test_product_integrable {u v : ℝ → ℝ} (hu : HillTest u) (hv : HillSmooth v) :
    Integrable (fun t => u t*v t) volume :=
  (hu.1.continuous.mul hv.continuous).integrable_of_hasCompactSupport hu.2.mul_right

theorem hill_test_square_integrable {u : ℝ → ℝ} (hu : HillTest u) :
    Integrable (fun t => u t^2) volume := by
  simpa only [pow_two] using hill_test_product_integrable hu hu.1

theorem hill_test_memLp {u : ℝ → ℝ} (hu : HillTest u) : MemLp u 2 volume :=
  hu.1.continuous.memLp_of_hasCompactSupport hu.2

noncomputable def hillTestL2 (u : ℝ → ℝ) (hu : HillTest u) : HillL2 :=
  (hill_test_memLp hu).toLp u

theorem hill_test_l2_ae (u : ℝ → ℝ) (hu : HillTest u) :
    ∀ᵐ t ∂(volume : Measure ℝ), hillTestL2 u hu t=u t :=
  (hill_test_memLp hu).coeFn_toLp

theorem hill_test_l2_inner {u v : ℝ → ℝ} (hu : HillTest u) (hv : HillTest v) :
    inner ℝ (hillTestL2 u hu) (hillTestL2 v hv)=∫ t, u t*v t := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hill_test_l2_ae u hu,hill_test_l2_ae v hv] with t h1 h2
  rw [h1,h2,Real.inner_apply]

theorem hill_test_l2_add {u v : ℝ → ℝ} (hu : HillTest u) (hv : HillTest v) :
    hillTestL2 (fun t => u t+v t) (hill_test_add hu hv)=hillTestL2 u hu+hillTestL2 v hv := by
  apply Lp.ext
  filter_upwards [hill_test_l2_ae _ (hill_test_add hu hv),hill_test_l2_ae u hu,
    hill_test_l2_ae v hv,Lp.coeFn_add (hillTestL2 u hu) (hillTestL2 v hv)] with t h1 h2 h3 h4
  simp only [h1,h4,Pi.add_apply,h2,h3]

theorem hill_test_l2_scale {u : ℝ → ℝ} (hu : HillTest u) (c : ℝ) :
    hillTestL2 (fun t => c*u t) (hill_test_scale hu c)=c • hillTestL2 u hu := by
  apply Lp.ext
  filter_upwards [hill_test_l2_ae _ (hill_test_scale hu c),hill_test_l2_ae u hu,
    Lp.coeFn_smul c (hillTestL2 u hu)] with t h1 h2 h3
  simp only [h1,h3,Pi.smul_apply,h2,smul_eq_mul]

theorem hill_test_l2_neg {u : ℝ → ℝ} (hu : HillTest u) :
    hillTestL2 (fun t => -u t) (hill_test_neg hu)= -hillTestL2 u hu := by
  apply Lp.ext
  filter_upwards [hill_test_l2_ae _ (hill_test_neg hu),hill_test_l2_ae u hu,
    Lp.coeFn_neg (hillTestL2 u hu)] with t h1 h2 h3
  simp only [h1,h3,Pi.neg_apply,h2]

/-- Real and imaginary representatives of the complex compact smooth core. -/
noncomputable def hillTestComplexL2 (u v : ℝ → ℝ) (hu : HillTest u) (hv : HillTest v) : HillComplexL2 :=
  hillL2Assemble (hillTestL2 u hu,hillTestL2 v hv)

theorem hill_test_complex_coordinates {u v : ℝ → ℝ} (hu : HillTest u) (hv : HillTest v) :
    hillL2Coordinates (hillTestComplexL2 u v hu hv)=(hillTestL2 u hu,hillTestL2 v hv) :=
  hill_l2_coordinates_assemble _

theorem hill_test_complex_ae {u v : ℝ → ℝ} (hu : HillTest u) (hv : HillTest v) :
    ∀ᵐ t ∂(volume : Measure ℝ), hillTestComplexL2 u v hu hv t=⟨u t,v t⟩ := by
  filter_upwards [hill_l2_assemble_ae (hillTestL2 u hu,hillTestL2 v hv),
    hill_test_l2_ae u hu,hill_test_l2_ae v hv] with t h1 h2 h3
  rw [hillTestComplexL2,h1,h2,h3]

theorem hill_test_complex_add {u v a b : ℝ → ℝ} (hu : HillTest u) (hv : HillTest v)
    (ha : HillTest a) (hb : HillTest b) :
    hillTestComplexL2 (fun t => u t+a t) (fun t => v t+b t) (hill_test_add hu ha) (hill_test_add hv hb)=
      hillTestComplexL2 u v hu hv+hillTestComplexL2 a b ha hb := by
  apply hill_l2_coordinates_injective
  rw [map_add,hill_test_complex_coordinates,hill_test_complex_coordinates,hill_test_complex_coordinates,
    hill_test_l2_add hu ha,hill_test_l2_add hv hb]
  exact Prod.ext rfl rfl

theorem hill_test_complex_I {u v : ℝ → ℝ} (hu : HillTest u) (hv : HillTest v) :
    hillTestComplexL2 (fun t => -v t) u (hill_test_neg hv) hu=Complex.I • hillTestComplexL2 u v hu hv := by
  apply hill_l2_coordinates_injective
  rw [hill_test_complex_coordinates,hill_l2_coordinates_smul,hill_test_complex_coordinates,hill_test_l2_neg hv]
  simp [hillComplexScalar,hillComplexRotate]

/-- Hermitian symmetry of the actual complexified differential expression
on concrete compact smooth L2 representatives. -/
theorem hill_test_complex_symmetry (F : (ℝ → ℝ) → (ℝ → ℝ))
    (hF : ∀ u, HillTest u → HillTest (F u))
    (hskew : ∀ u v, HillTest u → HillTest v →
      (∫ t, u t*F v t)= -(∫ t, F u t*v t))
    (u v a b : ℝ → ℝ) (hu : HillTest u) (hv : HillTest v) (ha : HillTest a) (hb : HillTest b) :
    inner ℂ (hillTestComplexL2 u v hu hv)
      (hillTestComplexL2 (fun t => -F b t) (F a) (hill_test_neg (hF b hb)) (hF a ha)) =
    inner ℂ (hillTestComplexL2 (fun t => -F v t) (F u) (hill_test_neg (hF v hv)) (hF u hu))
      (hillTestComplexL2 a b ha hb) := by
  rw [hill_complex_l2_inner_coordinates,hill_complex_l2_inner_coordinates]
  simp only [hill_test_complex_coordinates]
  apply Complex.ext
  · change inner ℝ (hillTestL2 u hu) (-hillTestL2 (F b) (hF b hb))+
      inner ℝ (hillTestL2 v hv) (hillTestL2 (F a) (hF a ha)) =
      inner ℝ (-hillTestL2 (F v) (hF v hv)) (hillTestL2 a ha)+
      inner ℝ (hillTestL2 (F u) (hF u hu)) (hillTestL2 b hb)
    rw [inner_neg_right,inner_neg_left]
    simp only [hill_test_l2_inner]
    rw [hskew u b hu hb,hskew v a hv ha]
    ring
  · change inner ℝ (hillTestL2 u hu) (hillTestL2 (F a) (hF a ha))-
      inner ℝ (hillTestL2 v hv) (-hillTestL2 (F b) (hF b hb)) =
      inner ℝ (-hillTestL2 (F v) (hF v hv)) (hillTestL2 b hb)-
      inner ℝ (hillTestL2 (F u) (hF u hu)) (hillTestL2 a ha)
    rw [inner_neg_right,inner_neg_left]
    simp only [hill_test_l2_inner]
    rw [hskew u a hu ha,hskew v b hv hb]
    ring

end SAP

#print axioms SAP.hill_test_zero
#print axioms SAP.hill_test_add
#print axioms SAP.hill_test_neg
#print axioms SAP.hill_test_scale
#print axioms SAP.hill_test_deriv
#print axioms SAP.hill_test_iteratedDeriv
#print axioms SAP.hill_test_mul
#print axioms SAP.hill_test_L
#print axioms SAP.hill_test_B
#print axioms SAP.hill_test_power
#print axioms SAP.hill_test_A
#print axioms SAP.hill_test_sum
#print axioms SAP.hill_test_polynomial
#print axioms SAP.hill_test_integrable
#print axioms SAP.hill_test_product_integrable
#print axioms SAP.hill_test_square_integrable
#print axioms SAP.hill_test_memLp
#print axioms SAP.hill_test_l2_ae
#print axioms SAP.hill_test_l2_inner
#print axioms SAP.hill_test_l2_add
#print axioms SAP.hill_test_l2_scale
#print axioms SAP.hill_test_l2_neg
#print axioms SAP.hill_test_complex_coordinates
#print axioms SAP.hill_test_complex_ae
#print axioms SAP.hill_test_complex_add
#print axioms SAP.hill_test_complex_I
#print axioms SAP.hill_test_complex_symmetry


namespace SAP
open Polynomial

/-! S287 continuation. Actual dense complex common domain, well-defined
complex-linear endomorphisms, and their differential identities. -/

theorem hill_test_l2_injective {u v : ℝ → ℝ} (hu : HillTest u) (hv : HillTest v)
    (h : hillTestL2 u hu = hillTestL2 v hv) : u = v := by
  apply hill_continuous_ae_unique hu.1.continuous hv.1.continuous
  have ha := hill_test_l2_ae u hu
  have hb := hill_test_l2_ae v hv
  rw [h] at ha
  filter_upwards [ha,hb] with t h1 h2
  exact h1.symm.trans h2

theorem hill_test_l2_zero : hillTestL2 (fun _ : ℝ => (0:ℝ)) hill_test_zero = 0 := by
  apply Lp.ext
  filter_upwards [hill_test_l2_ae _ hill_test_zero,Lp.coeFn_zero (E := ℝ) (p := 2) (μ := (volume : Measure ℝ))] with t h1 h2
  rw [h1,h2]
  rfl

theorem hill_test_real_dense : Dense {x : HillL2 | ∃ u : ℝ → ℝ, ∃ hu : HillTest u, hillTestL2 u hu=x} := by
  have hd := Lp.dense_hasCompactSupport_contDiff (E := ℝ) (F := ℝ)
    (μ := (volume : Measure ℝ)) (p := 2) (by norm_num)
  apply hd.mono
  rintro x ⟨g,hg,hs,hc⟩
  have ht : HillTest g := ⟨hc,hs⟩
  refine ⟨g,ht,?_⟩
  apply Lp.ext
  exact Filter.EventuallyEq.trans (hill_test_l2_ae g ht) hg.symm

/-- Representatives are unique as continuous functions, not just a.e. -/
structure HillTestRep where
  re : ℝ → ℝ
  im : ℝ → ℝ
  hre : HillTest re
  him : HillTest im

noncomputable def hillTestRepL2 (p : HillTestRep) : HillComplexL2 :=
  hillTestComplexL2 p.re p.im p.hre p.him

theorem hill_test_rep_ext {p r : HillTestRep} (hr : p.re=r.re) (hi : p.im=r.im) : p=r := by
  cases p
  cases r
  cases hr
  cases hi
  rfl

theorem hill_test_rep_injective : Function.Injective hillTestRepL2 := by
  intro p r h
  have he := congrArg hillL2Coordinates h
  change hillL2Coordinates (hillTestComplexL2 p.re p.im p.hre p.him)=
    hillL2Coordinates (hillTestComplexL2 r.re r.im r.hre r.him) at he
  rw [hill_test_complex_coordinates,hill_test_complex_coordinates] at he
  exact hill_test_rep_ext (hill_test_l2_injective p.hre r.hre (congrArg Prod.fst he))
    (hill_test_l2_injective p.him r.him (congrArg Prod.snd he))

noncomputable def hillTestRepZero : HillTestRep := ⟨fun _ => 0,fun _ => 0,hill_test_zero,hill_test_zero⟩

noncomputable def hillTestRepAdd (p r : HillTestRep) : HillTestRep :=
  ⟨fun t => p.re t+r.re t,fun t => p.im t+r.im t,
    hill_test_add p.hre r.hre,hill_test_add p.him r.him⟩

noncomputable def hillTestRepSmul (z : ℂ) (p : HillTestRep) : HillTestRep :=
  ⟨fun t => z.re*p.re t+z.im*(-p.im t),fun t => z.re*p.im t+z.im*p.re t,
    hill_test_add (hill_test_scale p.hre z.re) (hill_test_scale (hill_test_neg p.him) z.im),
    hill_test_add (hill_test_scale p.him z.re) (hill_test_scale p.hre z.im)⟩

noncomputable def hillTestRepRotate (p : HillTestRep) : HillTestRep :=
  ⟨fun t => -p.im t,p.re,hill_test_neg p.him,p.hre⟩

theorem hill_test_rep_zero_l2 : hillTestRepL2 hillTestRepZero=0 := by
  apply hill_l2_coordinates_injective
  change hillL2Coordinates (hillTestComplexL2 _ _ hill_test_zero hill_test_zero)=hillL2Coordinates 0
  rw [hill_test_complex_coordinates,hill_test_l2_zero,map_zero]
  rfl

theorem hill_test_rep_add_l2 (p r : HillTestRep) :
    hillTestRepL2 (hillTestRepAdd p r)=hillTestRepL2 p+hillTestRepL2 r :=
  hill_test_complex_add p.hre p.him r.hre r.him

theorem hill_test_rep_smul_l2 (z : ℂ) (p : HillTestRep) :
    hillTestRepL2 (hillTestRepSmul z p)=z • hillTestRepL2 p := by
  apply hill_l2_coordinates_injective
  unfold hillTestRepL2
  rw [hill_test_complex_coordinates,hill_l2_coordinates_smul,hill_test_complex_coordinates]
  apply Prod.ext
  · change hillTestL2 (fun t => z.re*p.re t+z.im*(-p.im t))
      (hill_test_add (hill_test_scale p.hre z.re) (hill_test_scale (hill_test_neg p.him) z.im)) =
      z.re • hillTestL2 p.re p.hre + z.im • (-hillTestL2 p.im p.him)
    calc
      _ = hillTestL2 (fun t => z.re*p.re t) (hill_test_scale p.hre z.re) +
          hillTestL2 (fun t => z.im*(-p.im t)) (hill_test_scale (hill_test_neg p.him) z.im) :=
        hill_test_l2_add (hill_test_scale p.hre z.re) (hill_test_scale (hill_test_neg p.him) z.im)
      _ = _ := by
        rw [hill_test_l2_scale p.hre z.re, hill_test_l2_scale (hill_test_neg p.him) z.im, hill_test_l2_neg p.him]
  · change hillTestL2 (fun t => z.re*p.im t+z.im*p.re t)
      (hill_test_add (hill_test_scale p.him z.re) (hill_test_scale p.hre z.im)) =
      z.re • hillTestL2 p.im p.him + z.im • hillTestL2 p.re p.hre
    calc
      _ = hillTestL2 (fun t => z.re*p.im t) (hill_test_scale p.him z.re) +
          hillTestL2 (fun t => z.im*p.re t) (hill_test_scale p.hre z.im) :=
        hill_test_l2_add (hill_test_scale p.him z.re) (hill_test_scale p.hre z.im)
      _ = _ := by rw [hill_test_l2_scale p.him z.re, hill_test_l2_scale p.hre z.im]

theorem hill_test_rep_rotate_l2 (p : HillTestRep) :
    hillTestRepL2 (hillTestRepRotate p)=Complex.I • hillTestRepL2 p :=
  hill_test_complex_I p.hre p.him

noncomputable def hillTestComplexCore : Submodule ℂ HillComplexL2 where
  carrier := Set.range hillTestRepL2
  zero_mem' := ⟨hillTestRepZero,hill_test_rep_zero_l2⟩
  add_mem' := by
    rintro x y ⟨p,rfl⟩ ⟨r,rfl⟩
    exact ⟨hillTestRepAdd p r,hill_test_rep_add_l2 p r⟩
  smul_mem' := by
    rintro z x ⟨p,rfl⟩
    exact ⟨hillTestRepSmul z p,hill_test_rep_smul_l2 z p⟩

theorem hill_test_complex_core_dense : Dense (↑hillTestComplexCore : Set HillComplexL2) := by
  let U : Set HillL2 := {x | ∃ u : ℝ → ℝ, ∃ hu : HillTest u, hillTestL2 u hu=x}
  have hU : Dense U := hill_test_real_dense
  have hp : Dense (U ×ˢ U) := hU.prod hU
  have hsur : Function.Surjective hillL2Assemble := fun x => ⟨hillL2Coordinates x,hill_l2_assemble_coordinates x⟩
  have hd : Dense (hillL2Assemble '' (U ×ˢ U)) := by
    intro x
    obtain ⟨p,rfl⟩ := hsur x
    exact closure_minimal (s := U ×ˢ U)
      (t := hillL2Assemble ⁻¹' closure (hillL2Assemble '' (U ×ˢ U)))
      (fun y hy => subset_closure ⟨y,hy,rfl⟩)
      (isClosed_closure.preimage hill_l2_assemble_continuous) (hp p)
  apply hd.mono
  rintro x ⟨p,hp,rfl⟩
  obtain ⟨u,hu,he⟩ := hp.1
  obtain ⟨v,hv,hf⟩ := hp.2
  refine ⟨⟨u,v,hu,hv⟩,?_⟩
  change hillL2Assemble (hillTestL2 u hu,hillTestL2 v hv)=hillL2Assemble p
  rw [he,hf]

noncomputable def hillTestCoreRep (x : hillTestComplexCore) : HillTestRep :=
  Classical.choose x.property

theorem hill_test_core_rep_l2 (x : hillTestComplexCore) : hillTestRepL2 (hillTestCoreRep x)=(x:HillComplexL2) :=
  Classical.choose_spec x.property

noncomputable def hillTestCoreElement (p : HillTestRep) : hillTestComplexCore :=
  ⟨hillTestRepL2 p,⟨p,rfl⟩⟩

theorem hill_test_core_rep_element (p : HillTestRep) : hillTestCoreRep (hillTestCoreElement p)=p :=
  hill_test_rep_injective (hill_test_core_rep_l2 (hillTestCoreElement p))

theorem hill_test_core_element_rep (x : hillTestComplexCore) : hillTestCoreElement (hillTestCoreRep x)=x :=
  Subtype.ext (hill_test_core_rep_l2 x)

theorem hill_test_core_rep_add (x y : hillTestComplexCore) :
    hillTestCoreRep (x+y)=hillTestRepAdd (hillTestCoreRep x) (hillTestCoreRep y) := by
  apply hill_test_rep_injective
  rw [hill_test_core_rep_l2,hill_test_rep_add_l2,hill_test_core_rep_l2,hill_test_core_rep_l2]
  rfl

theorem hill_test_core_rep_smul (z : ℂ) (x : hillTestComplexCore) :
    hillTestCoreRep (z • x)=hillTestRepSmul z (hillTestCoreRep x) := by
  apply hill_test_rep_injective
  rw [hill_test_core_rep_l2,hill_test_rep_smul_l2,hill_test_core_rep_l2]
  rfl

/-- A real differential expression restricted to compact smooth functions. -/
structure HillTestEnd where
  act : (ℝ → ℝ) → (ℝ → ℝ)
  maps : ∀ u, HillTest u → HillTest (act u)
  adds : ∀ u v, HillTest u → HillTest v → act (fun t => u t+v t)=(fun t => act u t+act v t)
  scales : ∀ u, HillTest u → ∀ c : ℝ, act (fun t => c*u t)=(fun t => c*act u t)

theorem hill_test_end_neg (F : HillTestEnd) {u : ℝ → ℝ} (hu : HillTest u) :
    F.act (fun t => -u t)=(fun t => -F.act u t) := by
  simpa only [neg_one_mul] using F.scales u hu (-1)

noncomputable def hillTestRepApply (F : HillTestEnd) (p : HillTestRep) : HillTestRep :=
  ⟨F.act p.re,F.act p.im,F.maps _ p.hre,F.maps _ p.him⟩

theorem hill_test_rep_apply_add (F : HillTestEnd) (p r : HillTestRep) :
    hillTestRepApply F (hillTestRepAdd p r)=hillTestRepAdd (hillTestRepApply F p) (hillTestRepApply F r) := by
  apply hill_test_rep_ext
  · exact F.adds _ _ p.hre r.hre
  · exact F.adds _ _ p.him r.him

theorem hill_test_rep_apply_smul (F : HillTestEnd) (z : ℂ) (p : HillTestRep) :
    hillTestRepApply F (hillTestRepSmul z p)=hillTestRepSmul z (hillTestRepApply F p) := by
  apply hill_test_rep_ext
  · change F.act (fun t => z.re*p.re t+z.im*(-p.im t))=
      (fun t => z.re*F.act p.re t+z.im*(-F.act p.im t))
    rw [F.adds _ _ (hill_test_scale p.hre _) (hill_test_scale (hill_test_neg p.him) _),
      F.scales _ p.hre _,F.scales _ (hill_test_neg p.him) _,hill_test_end_neg F p.him]
  · change F.act (fun t => z.re*p.im t+z.im*p.re t)=
      (fun t => z.re*F.act p.im t+z.im*F.act p.re t)
    rw [F.adds _ _ (hill_test_scale p.him _) (hill_test_scale p.hre _),F.scales _ p.him _,F.scales _ p.hre _]

theorem hill_test_rep_apply_rotate (F : HillTestEnd) (p : HillTestRep) :
    hillTestRepApply F (hillTestRepRotate p)=hillTestRepRotate (hillTestRepApply F p) :=
  hill_test_rep_ext (hill_test_end_neg F p.him) rfl

noncomputable def hillTestComplexify (F : HillTestEnd) : hillTestComplexCore →ₗ[ℂ] hillTestComplexCore where
  toFun x := hillTestCoreElement (hillTestRepApply F (hillTestCoreRep x))
  map_add' x y := by
    apply Subtype.ext
    change hillTestRepL2 (hillTestRepApply F (hillTestCoreRep (x+y)))=
      hillTestRepL2 (hillTestRepApply F (hillTestCoreRep x))+hillTestRepL2 (hillTestRepApply F (hillTestCoreRep y))
    rw [hill_test_core_rep_add,hill_test_rep_apply_add,hill_test_rep_add_l2]
  map_smul' z x := by
    apply Subtype.ext
    change hillTestRepL2 (hillTestRepApply F (hillTestCoreRep (z • x)))=
      z • hillTestRepL2 (hillTestRepApply F (hillTestCoreRep x))
    rw [hill_test_core_rep_smul,hill_test_rep_apply_smul,hill_test_rep_smul_l2]

theorem hill_test_complexify_element (F : HillTestEnd) (p : HillTestRep) :
    hillTestComplexify F (hillTestCoreElement p)=hillTestCoreElement (hillTestRepApply F p) := by
  change hillTestCoreElement (hillTestRepApply F (hillTestCoreRep (hillTestCoreElement p)))=_
  rw [hill_test_core_rep_element]

theorem hill_test_core_element_rotate (p : HillTestRep) :
    hillTestCoreElement (hillTestRepRotate p)=Complex.I • hillTestCoreElement p :=
  Subtype.ext (hill_test_rep_rotate_l2 p)

noncomputable def hillTestHermitianLax (F : HillTestEnd) : hillTestComplexCore →ₗ[ℂ] hillTestComplexCore :=
  Complex.I • hillTestComplexify F

theorem hill_test_hermitian_lax_element (F : HillTestEnd) (p : HillTestRep) :
    hillTestHermitianLax F (hillTestCoreElement p)=hillTestCoreElement (hillTestRepRotate (hillTestRepApply F p)) := by
  change Complex.I • hillTestComplexify F (hillTestCoreElement p)=_
  rw [hill_test_complexify_element,hill_test_core_element_rotate]

theorem hill_test_hermitian_lax_symmetry (F : HillTestEnd)
    (hs : ∀ u v, HillTest u → HillTest v → (∫ t, u t*F.act v t)= -(∫ t, F.act u t*v t))
    (x y : hillTestComplexCore) :
    inner ℂ (x:HillComplexL2) (hillTestHermitianLax F y:HillComplexL2)=
      inner ℂ (hillTestHermitianLax F x:HillComplexL2) (y:HillComplexL2) := by
  obtain ⟨p,rfl⟩ : ∃ p : HillTestRep, hillTestCoreElement p=x := ⟨_,hill_test_core_element_rep x⟩
  obtain ⟨r,rfl⟩ : ∃ r : HillTestRep, hillTestCoreElement r=y := ⟨_,hill_test_core_element_rep y⟩
  rw [hill_test_hermitian_lax_element,hill_test_hermitian_lax_element]
  exact hill_test_complex_symmetry F.act F.maps hs p.re p.im r.re r.im p.hre p.him r.hre r.him

theorem hill_test_complexify_commute (F G : HillTestEnd)
    (h : ∀ u, HillTest u → F.act (G.act u)=G.act (F.act u)) (x : hillTestComplexCore) :
    hillTestComplexify F (hillTestComplexify G x)=hillTestComplexify G (hillTestComplexify F x) := by
  obtain ⟨p,rfl⟩ : ∃ p : HillTestRep, hillTestCoreElement p=x := ⟨_,hill_test_core_element_rep x⟩
  rw [hill_test_complexify_element,hill_test_complexify_element,hill_test_complexify_element,hill_test_complexify_element]
  apply congrArg hillTestCoreElement
  exact hill_test_rep_ext (h p.re p.hre) (h p.im p.him)

theorem hill_test_hermitian_lax_commute (F G : HillTestEnd)
    (h : ∀ u, HillTest u → F.act (G.act u)=G.act (F.act u)) (x : hillTestComplexCore) :
    hillTestComplexify F (hillTestHermitianLax G x)=hillTestHermitianLax G (hillTestComplexify F x) := by
  change hillTestComplexify F (Complex.I • hillTestComplexify G x)=Complex.I • hillTestComplexify G (hillTestComplexify F x)
  rw [map_smul,hill_test_complexify_commute F G h x]

theorem hill_test_hermitian_lax_square (F R : HillTestEnd)
    (h : ∀ u, HillTest u → F.act (F.act u)=(fun t => -R.act u t)) (x : hillTestComplexCore) :
    hillTestHermitianLax F (hillTestHermitianLax F x)=hillTestComplexify R x := by
  obtain ⟨p,rfl⟩ : ∃ p : HillTestRep, hillTestCoreElement p=x := ⟨_,hill_test_core_element_rep x⟩
  rw [hill_test_hermitian_lax_element,hill_test_hermitian_lax_element,hill_test_complexify_element]
  rw [hill_test_rep_apply_rotate]
  apply congrArg hillTestCoreElement
  apply hill_test_rep_ext
  · change (fun t => -F.act (F.act p.re) t)=R.act p.re
    rw [h p.re p.hre]
    funext t
    exact neg_neg _
  · change (fun t => -F.act (F.act p.im) t)=R.act p.im
    rw [h p.im p.him]
    funext t
    exact neg_neg _

/-! Concrete differential operators on this common invariant domain. -/

theorem hill_lax_B_add_smooth (f : ℝ → ℝ) {u v : ℝ → ℝ} (hu : HillSmooth u) (hv : HillSmooth v) :
    hillLaxB f (fun t => u t+v t)=(fun t => hillLaxB f u t+hillLaxB f v t) := by
  have he : deriv (fun t => u t+v t)=(fun t => deriv u t+deriv v t) :=
    funext (fun t => ((hill_smooth_hasDerivAt hu t).add (hill_smooth_hasDerivAt hv t)).deriv)
  unfold hillLaxB
  rw [he]
  funext t
  ring

theorem hill_lax_power_add_smooth {q u v : ℝ → ℝ} (hq : HillSmooth q) (hu : HillSmooth u) (hv : HillSmooth v) (n : ℕ) :
    hillLaxPower q n (fun t => u t+v t)=(fun t => hillLaxPower q n u t+hillLaxPower q n v t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change hillLaxL q (hillLaxPower q n (fun t => u t+v t))=
      (fun t => hillLaxL q (hillLaxPower q n u) t+hillLaxL q (hillLaxPower q n v) t)
    rw [ih,hill_lax_L_add_smooth q (hill_lax_power_smooth hq hu n) (hill_lax_power_smooth hq hv n)]

theorem hill_lax_A_add_smooth {q u v : ℝ → ℝ} (hq : HillSmooth q) (hu : HillSmooth u) (hv : HillSmooth v)
    (m : ℕ) (P : ℝ → ℝ[X]) :
    hillLaxA m q P (fun t => u t+v t)=(fun t => hillLaxA m q P u t+hillLaxA m q P v t) := by
  funext t
  unfold hillLaxA
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [hill_lax_power_add_smooth hq hu hv j,hill_lax_B_add_smooth _ (hill_lax_power_smooth hq hu j) (hill_lax_power_smooth hq hv j)]

theorem hill_lax_polynomial_add_smooth {q u v : ℝ → ℝ} (hq : HillSmooth q) (hu : HillSmooth u) (hv : HillSmooth v)
    (R : ℝ[X]) : hillLaxPolynomial q R (fun t => u t+v t)=(fun t => hillLaxPolynomial q R u t+hillLaxPolynomial q R v t) := by
  funext t
  rw [hill_lax_polynomial_range q _ R le_rfl,hill_lax_polynomial_range q u R le_rfl,
    hill_lax_polynomial_range q v R le_rfl,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [hill_lax_power_add_smooth hq hu hv j]
  ring

theorem hill_lax_polynomial_scale_smooth {q u : ℝ → ℝ} (hq : HillSmooth q) (hu : HillSmooth u) (R : ℝ[X]) (c : ℝ) :
    hillLaxPolynomial q R (fun t => c*u t)=(fun t => c*hillLaxPolynomial q R u t) := by
  funext t
  rw [hill_lax_polynomial_range q _ R le_rfl,hill_lax_polynomial_range q u R le_rfl,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hill_lax_power_const_mul hq hu c j]
  ring

noncomputable def hillTestHillEnd (q : ℝ → ℝ) (hq : HillSmooth q) : HillTestEnd where
  act := hillLaxL q
  maps := fun _ h => hill_test_L hq h
  adds := fun _ _ h g => hill_lax_L_add_smooth q h.1 g.1
  scales := fun _ h c => hill_lax_L_const_mul q h.1 c

noncomputable def hillTestLaxEnd (m : ℕ) (q : ℝ → ℝ) (P : ℝ → ℝ[X]) (hq : HillSmooth q)
    (hf : ∀ j, HillSmooth (fun t => (P t).coeff j)) : HillTestEnd where
  act := hillLaxA m q P
  maps := fun _ h => hill_test_A hq h m P hf
  adds := fun _ _ h g => hill_lax_A_add_smooth hq h.1 g.1 m P
  scales := fun _ h c => hill_lax_A_const_mul hq h.1 m P c

noncomputable def hillTestPolyEnd (q : ℝ → ℝ) (hq : HillSmooth q) (R : ℝ[X]) : HillTestEnd where
  act := hillLaxPolynomial q R
  maps := fun _ h => hill_test_polynomial hq h R
  adds := fun _ _ h g => hill_lax_polynomial_add_smooth hq h.1 g.1 R
  scales := fun _ h c => hill_lax_polynomial_scale_smooth hq h.1 R c

theorem hill_test_real_actual_graph {q u : ℝ → ℝ} (hq : HillSmooth q) (hu : HillTest u) :
    (hillTestL2 u hu,hillTestL2 (hillLaxL q u) (hill_test_L hq hu))∈hillL2ClosedGraph q hq.continuous := by
  apply hill_l2_graph_le_closed q hq.continuous
  apply (hill_l2_graph_exact q hq.continuous _).mpr
  have hc : HillCore u := hill_smooth_compact_core hu.2 ((hill_smooth_iff_all u).mp hu.1 2)
  refine ⟨u,hc,?_,?_⟩
  · apply Lp.ext
    exact Filter.EventuallyEq.trans (hill_test_l2_ae u hu) ((hill_core_memLp hc hq.continuous).1.coeFn_toLp.symm)
  · apply Lp.ext
    exact Filter.EventuallyEq.trans (hill_test_l2_ae (hillLaxL q u) (hill_test_L hq hu)) ((hill_core_memLp hc hq.continuous).2.coeFn_toLp.symm)

theorem hill_test_complex_actual_graph {q : ℝ → ℝ} (hq : HillSmooth q) (x : hillTestComplexCore) :
    ((x:HillComplexL2),(hillTestComplexify (hillTestHillEnd q hq) x:HillComplexL2))∈hillComplexL2Graph hq.continuous := by
  obtain ⟨p,rfl⟩ : ∃ p : HillTestRep, hillTestCoreElement p=x := ⟨_,hill_test_core_element_rep x⟩
  rw [hill_test_complexify_element]
  change HillComplexGraphPair hq.continuous
    (hillL2Coordinates (hillTestComplexL2 p.re p.im p.hre p.him))
    (hillL2Coordinates (hillTestComplexL2 (hillLaxL q p.re) (hillLaxL q p.im)
      (hill_test_L hq p.hre) (hill_test_L hq p.him)))
  rw [hill_test_complex_coordinates,hill_test_complex_coordinates]
  exact ⟨hill_test_real_actual_graph hq p.hre,hill_test_real_actual_graph hq p.him⟩

end SAP

namespace SAP
open Polynomial

/-! Higher order regularity from the already established real Green
inversion. Only classical L2 derivatives are needed; no weak Sobolev
embedding theorem or higher graph-domain identification is assumed. -/

def HillL2Jets (u : ℝ → ℝ) : Prop :=
  HillSmooth u ∧ ∀ n : ℕ, MemLp (iteratedDeriv n u) 2 volume

def HillBoundedJets (a : ℝ → ℝ) : Prop :=
  HillSmooth a ∧ ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ t, |iteratedDeriv n a t| ≤ C

theorem hill_test_l2_jets {u : ℝ → ℝ} (hu : HillTest u) : HillL2Jets u :=
  ⟨hu.1,fun n => hill_test_memLp (hill_test_iteratedDeriv hu n)⟩

theorem hill_l2_bounded_product {a u : ℝ → ℝ} (ha : Continuous a) (hu : MemLp u 2 volume)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ t, |a t| ≤ C) : MemLp (fun t => a t*u t) 2 volume := by
  apply (hu.const_smul C).mono (ha.aestronglyMeasurable.mul hu.aestronglyMeasurable)
  filter_upwards [] with t
  change |a t*u t|≤|C*u t|
  rw [abs_mul,abs_mul,abs_of_nonneg hC]
  exact mul_le_mul_of_nonneg_right (hb t) (abs_nonneg _)

theorem hill_l2_bounded_product_norm {a u : ℝ → ℝ} (hu : MemLp u 2 volume)
    (hv : MemLp (fun t => a t*u t) 2 volume) {C : ℝ} (hb : ∀ t, |a t|≤C) :
    ‖hv.toLp (fun t => a t*u t)‖≤C*‖hu.toLp u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hu.coeFn_toLp,hv.coeFn_toLp] with t h1 h2
  rw [h1,h2,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right (hb t) (abs_nonneg _)

theorem hill_l2_sum_mem {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, MemLp (f i) 2 volume) : MemLp (fun t => ∑ i ∈ s, f i t) 2 volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem hill_l2_sum_toLp {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i, MemLp (f i) 2 volume) :
    (hill_l2_sum_mem s f (fun i _ => hf i)).toLp (fun t => ∑ i ∈ s, f i t)=∑ i ∈ s, (hf i).toLp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    apply Lp.ext
    filter_upwards [(hill_l2_sum_mem ∅ f (fun i _ => hf i)).coeFn_toLp,Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with t h1 h2
    simpa only [Finset.sum_empty,Pi.zero_apply] using h1.trans h2.symm
  | @insert i s hi ih =>
    have h1 := (hf i).toLp_add (hill_l2_sum_mem s f (fun j _ => hf j))
    change ((hf i).add (hill_l2_sum_mem s f (fun j _ => hf j))).toLp
      (fun t => f i t+∑ j ∈ s, f j t)=(hf i).toLp (f i)+_ at h1
    simp only [Finset.sum_insert hi]
    rw [← ih]
    exact h1

theorem hill_l2_jet_mul_mem {a u : ℝ → ℝ} (ha : HillBoundedJets a) (hu : HillSmooth u)
    (n : ℕ) (hmem : ∀ j ≤ n, MemLp (iteratedDeriv j u) 2 volume) :
    MemLp (iteratedDeriv n (fun t => a t*u t)) 2 volume := by
  have he : iteratedDeriv n (fun t => a t*u t)=(fun t => ∑ j ∈ Finset.range (n+1),
      (n.choose j:ℝ)*iteratedDeriv j a t*iteratedDeriv (n-j) u t) :=
    funext (fun t => iteratedDeriv_fun_mul ((hill_smooth_iff_all _).mp ha.1 n).contDiffAt
      ((hill_smooth_iff_all _).mp hu n).contDiffAt)
  rw [he]
  apply hill_l2_sum_mem
  intro j _
  obtain ⟨C,hC,hb⟩ := ha.2 j
  apply hill_l2_bounded_product (C := (n.choose j:ℝ)*C)
  · exact continuous_const.mul (hill_smooth_iterated_derivative ha.1 j).continuous
  · exact hmem _ (Nat.sub_le _ _)
  · positivity
  · intro t
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤(n.choose j:ℝ))]
    exact mul_le_mul_of_nonneg_left (hb t) (by positivity)

theorem hill_l2_jets_mul {a u : ℝ → ℝ} (ha : HillBoundedJets a) (hu : HillL2Jets u) :
    HillL2Jets (fun t => a t*u t) :=
  ⟨hill_smooth_mul ha.1 hu.1,fun n => hill_l2_jet_mul_mem ha hu.1 n (fun j _ => hu.2 j)⟩

theorem hill_l2_jets_deriv {u : ℝ → ℝ} (hu : HillL2Jets u) : HillL2Jets (deriv u) := by
  refine ⟨hill_smooth_deriv hu.1,?_⟩
  intro n
  rw [← iteratedDeriv_succ']
  exact hu.2 (n+1)

theorem hill_l2_jets_sub {u v : ℝ → ℝ} (hu : HillL2Jets u) (hv : HillL2Jets v) :
    HillL2Jets (fun t => u t-v t) := by
  refine ⟨hill_smooth_sub hu.1 hv.1,?_⟩
  intro n
  rw [show iteratedDeriv n (fun t => u t-v t)=(fun t => iteratedDeriv n u t-iteratedDeriv n v t) from
    funext (fun t => iteratedDeriv_fun_sub ((hill_smooth_iff_all _).mp hu.1 n).contDiffAt
      ((hill_smooth_iff_all _).mp hv.1 n).contDiffAt)]
  exact (hu.2 n).sub (hv.2 n)

theorem hill_l2_jets_neg {u : ℝ → ℝ} (hu : HillL2Jets u) : HillL2Jets (fun t => -u t) := by
  refine ⟨hill_smooth_neg hu.1,?_⟩
  intro n
  rw [show iteratedDeriv n (fun t => -u t)=(fun t => -iteratedDeriv n u t) from
    funext (fun t => iteratedDeriv_fun_neg n u t)]
  exact (hu.2 n).neg

theorem hill_l2_jets_scale {u : ℝ → ℝ} (hu : HillL2Jets u) (c : ℝ) : HillL2Jets (fun t => c*u t) := by
  refine ⟨hill_smooth_mul (hill_smooth_const c) hu.1,?_⟩
  intro n
  rw [show iteratedDeriv n (fun t => c*u t)=(fun t => c*iteratedDeriv n u t) from
    funext (fun t => iteratedDeriv_const_mul_field c u)]
  exact (hu.2 n).const_smul c

theorem hill_l2_jets_add {u v : ℝ → ℝ} (hu : HillL2Jets u) (hv : HillL2Jets v) :
    HillL2Jets (fun t => u t+v t) := by
  refine ⟨hill_smooth_add hu.1 hv.1,?_⟩
  intro n
  rw [show iteratedDeriv n (fun t => u t+v t)=(fun t => iteratedDeriv n u t+iteratedDeriv n v t) from
    funext (fun t => iteratedDeriv_fun_add ((hill_smooth_iff_all _).mp hu.1 n).contDiffAt
      ((hill_smooth_iff_all _).mp hv.1 n).contDiffAt)]
  exact (hu.2 n).add (hv.2 n)

theorem hill_bounded_jets_periodic {q : ℝ → ℝ} {L : ℝ} (hq : HillSmooth q)
    (hp : Function.Periodic q L) (hL : 0<L) : HillBoundedJets q :=
  ⟨hq,hill_smooth_periodic_all_derivative_bounds hL hq hp⟩

theorem hill_bounded_jets_shift {q : ℝ → ℝ} (hq : HillBoundedJets q) (E : ℝ) :
    HillBoundedJets (fun t => E+q t) := by
  refine ⟨hill_smooth_add (hill_smooth_const E) hq.1,?_⟩
  intro n
  obtain ⟨C,hC,hb⟩ := hq.2 n
  cases n with
  | zero =>
    refine ⟨|E|+C,by linarith [abs_nonneg E],?_⟩
    intro t
    simp only [iteratedDeriv_zero] at hb ⊢
    exact (abs_add_le E (q t)).trans (by linarith [hb t])
  | succ n =>
    refine ⟨C,hC,?_⟩
    intro t
    rw [iteratedDeriv_const_add (by omega : 0<n+1) E]
    exact hb t

theorem hill_green_smooth_bootstrap {q f Y V : ℝ → ℝ} {E : ℝ}
    (hq : HillSmooth q) (hf : HillSmooth f)
    (hY : ∀ t, HasDerivAt Y (V t) t)
    (hV : ∀ t, HasDerivAt V (-(E+q t)*Y t-f t) t) : HillSmooth Y ∧ HillSmooth V := by
  have h : ∀ n : ℕ, ContDiff ℝ (↑n) Y ∧ ContDiff ℝ (↑n) V := by
    intro n
    induction n with
    | zero => exact ⟨contDiff_zero.mpr (continuous_iff_continuousAt.mpr (fun t => (hY t).continuousAt)),
        contDiff_zero.mpr (continuous_iff_continuousAt.mpr (fun t => (hV t).continuousAt))⟩
    | succ n ih =>
      refine ⟨hill_contDiff_next_of_jet hY ih.2,hill_contDiff_next_of_jet hV ?_⟩
      exact (((contDiff_const.add ((hill_smooth_iff_all _).mp hq n)).neg.mul ih.1).sub
        ((hill_smooth_iff_all _).mp hf n))
  exact ⟨(hill_smooth_iff_all _).mpr (fun n => (h n).1),(hill_smooth_iff_all _).mpr (fun n => (h n).2)⟩

theorem hill_iteratedDeriv_two (u : ℝ → ℝ) (n : ℕ) :
    iteratedDeriv (n+2) u = iteratedDeriv n (deriv (deriv u)) := by
  rw [show n+2=(n+1)+1 by omega,iteratedDeriv_succ',iteratedDeriv_succ']

/-- Actual Green solutions of smooth compact sources have L2 derivatives
of every order. The two base derivatives are the previously proved Green estimates. -/
theorem hill_green_all_l2_derivatives {q f Y V : ℝ → ℝ} {E : ℝ}
    (hq : HillBoundedJets q) (hf : HillL2Jets f)
    (hY : ∀ t, HasDerivAt Y (V t) t)
    (hV : ∀ t, HasDerivAt V (-(E+q t)*Y t-f t) t)
    (h0 : Integrable (fun t => Y t^2)) (h1 : Integrable (fun t => V t^2)) :
    HillL2Jets Y := by
  obtain ⟨hYs,hVs⟩ := hill_green_smooth_bootstrap hq.1 hf.1 hY hV
  have hdy : deriv Y=V := funext (fun t => (hY t).deriv)
  have hdd : deriv (deriv Y)=(fun t => -(E+q t)*Y t-f t) := by
    rw [hdy]
    exact funext (fun t => (hV t).deriv)
  refine ⟨hYs,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · rw [iteratedDeriv_zero]
      exact (memLp_two_iff_integrable_sq hYs.continuous.aestronglyMeasurable).mpr h0
    · rw [iteratedDeriv_succ',iteratedDeriv_zero,hdy]
      exact (memLp_two_iff_integrable_sq hVs.continuous.aestronglyMeasurable).mpr h1
    · rw [hill_iteratedDeriv_two,hdd]
      have ha := hill_bounded_jets_shift hq E
      have hp := hill_l2_jet_mul_mem ha hYs n (fun j hj => ih j (by omega))
      have hprod : HillSmooth (fun t => (E+q t)*Y t) := hill_smooth_mul ha.1 hYs
      have he : (fun t => -(E+q t)*Y t-f t)=(fun t => -((E+q t)*Y t)-f t) := by funext t; ring
      rw [he,show iteratedDeriv n (fun t => -((E+q t)*Y t)-f t)=
          (fun t => -iteratedDeriv n (fun s => (E+q s)*Y s) t-iteratedDeriv n f t) from by
        funext t
        rw [iteratedDeriv_fun_sub ((hill_smooth_iff_all _).mp (hill_smooth_neg hprod) n).contDiffAt
          ((hill_smooth_iff_all _).mp hf.1 n).contDiffAt,iteratedDeriv_fun_neg]]
      exact hp.neg.sub (hf.2 n)

theorem hill_green_smooth_l2_solution {q f : ℝ → ℝ} {E L : ℝ}
    (F : HillFrame q E) (hq : HillBoundedJets q) (hp : Function.Periodic q L) (hL : 0<L)
    (hgap : 4<(F.y L+F.r L)^2) (hf : HillTest f) :
    ∃ Y : ℝ → ℝ, HillL2Jets Y ∧ (fun t => hillLaxL q Y t-E*Y t)=f := by
  obtain ⟨R,hR,hcut⟩ := hf.2.exists_pos_le_norm
  obtain ⟨Y,V,hY,hV,h0,h1⟩ := hill_gap_forced_l2_jet F hp hL hgap hf.1.continuous hR
    (fun t ht => hcut t (by simpa [Real.norm_eq_abs] using ht))
  refine ⟨Y,hill_green_all_l2_derivatives hq (hill_test_l2_jets hf) hY hV h0 h1,?_⟩
  have hdy : deriv Y=V := funext (fun t => (hY t).deriv)
  funext t
  unfold hillLaxL
  rw [hdy,(hV t).deriv]
  ring

noncomputable def hillJetL2 (u : ℝ → ℝ) (hu : HillL2Jets u) (n : ℕ) : HillL2 :=
  (hu.2 n).toLp (iteratedDeriv n u)

theorem hill_jet_l2_ae (u : ℝ → ℝ) (hu : HillL2Jets u) (n : ℕ) :
    ∀ᵐ t ∂(volume : Measure ℝ), hillJetL2 u hu n t=iteratedDeriv n u t := (hu.2 n).coeFn_toLp

theorem hill_jet_l2_test_zero {u : ℝ → ℝ} (hu : HillTest u) :
    hillJetL2 u (hill_test_l2_jets hu) 0=hillTestL2 u hu := by
  apply Lp.ext
  filter_upwards [hill_jet_l2_ae u (hill_test_l2_jets hu) 0,hill_test_l2_ae u hu] with t h1 h2
  simp only [iteratedDeriv_zero,h1,h2]

theorem hill_jet_l2_sub {u v : ℝ → ℝ} (hu : HillL2Jets u) (hv : HillL2Jets v) (n : ℕ) :
    hillJetL2 (fun t => u t-v t) (hill_l2_jets_sub hu hv) n=hillJetL2 u hu n-hillJetL2 v hv n := by
  apply Lp.ext
  filter_upwards [hill_jet_l2_ae _ (hill_l2_jets_sub hu hv) n,hill_jet_l2_ae u hu n,hill_jet_l2_ae v hv n,
    Lp.coeFn_sub (hillJetL2 u hu n) (hillJetL2 v hv n)] with t h1 h2 h3 h4
  rw [h1,h4,Pi.sub_apply,h2,h3]
  exact iteratedDeriv_fun_sub ((hill_smooth_iff_all _).mp hu.1 n).contDiffAt
    ((hill_smooth_iff_all _).mp hv.1 n).contDiffAt

theorem hill_jet_l2_add {u v : ℝ → ℝ} (hu : HillL2Jets u) (hv : HillL2Jets v) (n : ℕ) :
    hillJetL2 (fun t => u t+v t) (hill_l2_jets_add hu hv) n=hillJetL2 u hu n+hillJetL2 v hv n := by
  apply Lp.ext
  filter_upwards [hill_jet_l2_ae _ (hill_l2_jets_add hu hv) n,hill_jet_l2_ae u hu n,hill_jet_l2_ae v hv n,
    Lp.coeFn_add (hillJetL2 u hu n) (hillJetL2 v hv n)] with t h1 h2 h3 h4
  rw [h1,h4,Pi.add_apply,h2,h3]
  exact iteratedDeriv_fun_add ((hill_smooth_iff_all _).mp hu.1 n).contDiffAt
    ((hill_smooth_iff_all _).mp hv.1 n).contDiffAt

theorem hill_jet_l2_neg {u : ℝ → ℝ} (hu : HillL2Jets u) (n : ℕ) :
    hillJetL2 (fun t => -u t) (hill_l2_jets_neg hu) n= -hillJetL2 u hu n := by
  apply Lp.ext
  filter_upwards [hill_jet_l2_ae _ (hill_l2_jets_neg hu) n,hill_jet_l2_ae u hu n,
    Lp.coeFn_neg (hillJetL2 u hu n)] with t h1 h2 h3
  rw [h1,h3,Pi.neg_apply,h2,iteratedDeriv_fun_neg]

theorem hill_jet_l2_deriv {u : ℝ → ℝ} (hu : HillL2Jets u) (n : ℕ) :
    hillJetL2 (deriv u) (hill_l2_jets_deriv hu) n=hillJetL2 u hu (n+1) := by
  apply Lp.ext
  filter_upwards [hill_jet_l2_ae _ (hill_l2_jets_deriv hu) n,hill_jet_l2_ae u hu (n+1)] with t h1 h2
  rw [h1,h2,iteratedDeriv_succ']

theorem hill_jet_l2_scale {u : ℝ → ℝ} (hu : HillL2Jets u) (c : ℝ) (n : ℕ) :
    hillJetL2 (fun t => c*u t) (hill_l2_jets_scale hu c) n=c • hillJetL2 u hu n := by
  apply Lp.ext
  filter_upwards [hill_jet_l2_ae _ (hill_l2_jets_scale hu c) n,hill_jet_l2_ae u hu n,
    Lp.coeFn_smul c (hillJetL2 u hu n)] with t h1 h2 h3
  rw [h1,h3,Pi.smul_apply,h2,smul_eq_mul,iteratedDeriv_const_mul_field]

/-! A fixed bounded coefficient acts continuously on the actual real L2. -/
theorem hillL2MultiplierMem (a : ℝ → ℝ) (ha : Continuous a) (C : ℝ) (hC : 0≤C)
    (hb : ∀ t, |a t|≤C) (x : HillL2) : MemLp (fun t => a t*x t) 2 volume :=
  hill_l2_bounded_product ha (Lp.memLp x) hC hb

noncomputable def hillL2Multiplier (a : ℝ → ℝ) (ha : Continuous a) (C : ℝ) (hC : 0≤C)
    (hb : ∀ t, |a t|≤C) : HillL2 →L[ℝ] HillL2 := by
  let F : HillL2 →ₗ[ℝ] HillL2 := {
    toFun := fun x => (hillL2MultiplierMem a ha C hC hb x).toLp (fun t => a t*x t)
    map_add' := by
      intro x y
      apply Lp.ext
      filter_upwards [(hillL2MultiplierMem a ha C hC hb (x+y)).coeFn_toLp,
        (hillL2MultiplierMem a ha C hC hb x).coeFn_toLp,(hillL2MultiplierMem a ha C hC hb y).coeFn_toLp,
        Lp.coeFn_add x y,Lp.coeFn_add ((hillL2MultiplierMem a ha C hC hb x).toLp _) ((hillL2MultiplierMem a ha C hC hb y).toLp _)] with t h1 h2 h3 h4 h5
      rw [h1,h5,Pi.add_apply,h2,h3,h4,Pi.add_apply,mul_add]
    map_smul' := by
      intro c x
      apply Lp.ext
      filter_upwards [(hillL2MultiplierMem a ha C hC hb (c • x)).coeFn_toLp,
        (hillL2MultiplierMem a ha C hC hb x).coeFn_toLp,Lp.coeFn_smul c x,
        Lp.coeFn_smul c ((hillL2MultiplierMem a ha C hC hb x).toLp _)] with t h1 h2 h3 h4
      change ((hillL2MultiplierMem a ha C hC hb (c • x)).toLp _) t = (c • (hillL2MultiplierMem a ha C hC hb x).toLp _) t
      rw [h1,h4,Pi.smul_apply,h2,h3,Pi.smul_apply]
      change a t*(c*x t)=c*(a t*x t)
      ring }
  refine F.mkContinuous C ?_
  intro x
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(hillL2MultiplierMem a ha C hC hb x).coeFn_toLp] with t ht
  change ‖((hillL2MultiplierMem a ha C hC hb x).toLp _) t‖≤C*‖x t‖
  rw [ht,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right (hb t) (abs_nonneg _)

theorem hill_l2_multiplier_ae (a : ℝ → ℝ) (ha : Continuous a) (C : ℝ) (hC : 0≤C)
    (hb : ∀ t, |a t|≤C) (x : HillL2) :
    ∀ᵐ t ∂(volume : Measure ℝ), hillL2Multiplier a ha C hC hb x t=a t*x t :=
  (hillL2MultiplierMem a ha C hC hb x).coeFn_toLp

noncomputable def hillJetMultiplier (a : ℝ → ℝ) (ha : HillBoundedJets a) (k : ℕ) : HillL2 →L[ℝ] HillL2 :=
  hillL2Multiplier (iteratedDeriv k a) (hill_smooth_iterated_derivative ha.1 k).continuous
    (Classical.choose (ha.2 k)) (Classical.choose_spec (ha.2 k)).1.le (Classical.choose_spec (ha.2 k)).2

theorem hill_jet_multiplier_ae (a : ℝ → ℝ) (ha : HillBoundedJets a) (k : ℕ) (x : HillL2) :
    ∀ᵐ t ∂(volume : Measure ℝ), hillJetMultiplier a ha k x t=iteratedDeriv k a t*x t :=
  hill_l2_multiplier_ae _ _ _ _ _ _

noncomputable def hillJetProductMap (a : ℝ → ℝ) (ha : HillBoundedJets a) (x : ℕ → HillL2) (n : ℕ) : HillL2 :=
  ∑ j ∈ Finset.range (n+1), (n.choose j:ℝ) • hillJetMultiplier a ha j (x (n-j))

theorem hill_jet_product_map_continuous (a : ℝ → ℝ) (ha : HillBoundedJets a) :
    Continuous (hillJetProductMap a ha) := by
  apply continuous_pi
  intro n
  unfold hillJetProductMap
  apply continuous_finsetSum
  intro j _
  have hc : Continuous (fun x : ℕ → HillL2 => hillJetMultiplier a ha j (x (n-j))) :=
    (hillJetMultiplier a ha j).continuous.comp (continuous_apply (n-j))
  exact hc.const_smul (n.choose j : ℝ)

theorem hill_jet_product_map_actual {a u : ℝ → ℝ} (ha : HillBoundedJets a) (hu : HillL2Jets u) :
    hillJetProductMap a ha (hillJetL2 u hu)=hillJetL2 (fun t => a t*u t) (hill_l2_jets_mul ha hu) := by
  funext n
  apply Lp.ext
  let F : ℕ → HillL2 := fun j => (n.choose j:ℝ) • hillJetMultiplier a ha j (hillJetL2 u hu (n-j))
  have hF (j : ℕ) : ∀ᵐ t ∂(volume : Measure ℝ), F j t=(n.choose j:ℝ)*iteratedDeriv j a t*iteratedDeriv (n-j) u t := by
    filter_upwards [Lp.coeFn_smul (n.choose j:ℝ) (hillJetMultiplier a ha j (hillJetL2 u hu (n-j))),
      hill_jet_multiplier_ae a ha j (hillJetL2 u hu (n-j)),hill_jet_l2_ae u hu (n-j)] with t h1 h2 h3
    change ((n.choose j:ℝ) • hillJetMultiplier a ha j (hillJetL2 u hu (n-j))) t=_
    rw [h1,Pi.smul_apply,h2,h3,smul_eq_mul]
    ring
  have hall : ∀ᵐ t ∂(volume : Measure ℝ), ∀ j ∈ Finset.range (n+1),
      F j t=(n.choose j:ℝ)*iteratedDeriv j a t*iteratedDeriv (n-j) u t := by
    exact (Filter.eventually_all_finset _).2 (fun j _ => hF j)
  filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range (n+1)) F,hall,
    hill_jet_l2_ae _ (hill_l2_jets_mul ha hu) n] with t h1 h2 h3
  change (∑ j ∈ Finset.range (n+1), F j) t=_
  rw [h1,h3,iteratedDeriv_fun_mul ((hill_smooth_iff_all _).mp ha.1 n).contDiffAt
    ((hill_smooth_iff_all _).mp hu.1 n).contDiffAt]
  exact Finset.sum_congr rfl h2

noncomputable def hillRealShift (q : ℝ → ℝ) (E : ℝ) (u : ℝ → ℝ) : ℝ → ℝ :=
  fun t => -deriv (deriv u) t-(E+q t)*u t

theorem hill_real_shift_eq (q : ℝ → ℝ) (E : ℝ) (u : ℝ → ℝ) :
    hillRealShift q E u=(fun t => hillLaxL q u t-E*u t) := by
  funext t
  unfold hillRealShift hillLaxL
  ring

theorem hill_real_shift_test {q u : ℝ → ℝ} (hq : HillSmooth q) (hu : HillTest u) (E : ℝ) :
    HillTest (hillRealShift q E u) := by
  rw [hill_real_shift_eq]
  have h := hill_test_add (hill_test_L hq hu) (hill_test_neg (hill_test_scale hu E))
  simpa only [sub_eq_add_neg] using h

theorem hill_real_shift_l2_jets {q u : ℝ → ℝ} (hq : HillBoundedJets q) (hu : HillL2Jets u) (E : ℝ) :
    HillL2Jets (hillRealShift q E u) :=
  hill_l2_jets_sub (hill_l2_jets_neg (hill_l2_jets_deriv (hill_l2_jets_deriv hu)))
    (hill_l2_jets_mul (hill_bounded_jets_shift hq E) hu)

noncomputable def hillRealShiftJet (q : ℝ → ℝ) (hq : HillBoundedJets q) (E : ℝ)
    (x : ℕ → HillL2) (n : ℕ) : HillL2 :=
  -x (n+2)-hillJetProductMap (fun t => E+q t) (hill_bounded_jets_shift hq E) x n

theorem hill_real_shift_jet_continuous (q : ℝ → ℝ) (hq : HillBoundedJets q) (E : ℝ) :
    Continuous (hillRealShiftJet q hq E) := by
  apply continuous_pi
  intro n
  unfold hillRealShiftJet
  exact (continuous_apply (n+2)).neg.sub ((continuous_apply n).comp (hill_jet_product_map_continuous _ _))

theorem hill_real_shift_jet_actual {q u : ℝ → ℝ} (hq : HillBoundedJets q) (hu : HillL2Jets u) (E : ℝ) :
    hillRealShiftJet q hq E (hillJetL2 u hu)=hillJetL2 (hillRealShift q E u) (hill_real_shift_l2_jets hq hu E) := by
  funext n
  unfold hillRealShiftJet
  rw [hill_jet_product_map_actual]
  change -hillJetL2 u hu (n+2)-_=
    hillJetL2 (fun t => -deriv (deriv u) t-(E+q t)*u t)
      (hill_l2_jets_sub (hill_l2_jets_neg (hill_l2_jets_deriv (hill_l2_jets_deriv hu)))
        (hill_l2_jets_mul (hill_bounded_jets_shift hq E) hu)) n
  rw [hill_jet_l2_sub (hill_l2_jets_neg (hill_l2_jets_deriv (hill_l2_jets_deriv hu))) (hill_l2_jets_mul (hill_bounded_jets_shift hq E) hu),
    hill_jet_l2_neg (hill_l2_jets_deriv (hill_l2_jets_deriv hu)),
    hill_jet_l2_deriv (hill_l2_jets_deriv hu),hill_jet_l2_deriv hu]

end SAP

#print axioms SAP.hill_test_l2_injective
#print axioms SAP.hill_test_l2_zero
#print axioms SAP.hill_test_real_dense
#print axioms SAP.hill_test_rep_ext
#print axioms SAP.hill_test_rep_injective
#print axioms SAP.hill_test_rep_zero_l2
#print axioms SAP.hill_test_rep_add_l2
#print axioms SAP.hill_test_rep_smul_l2
#print axioms SAP.hill_test_rep_rotate_l2
#print axioms SAP.hill_test_complex_core_dense
#print axioms SAP.hill_test_core_rep_l2
#print axioms SAP.hill_test_core_rep_element
#print axioms SAP.hill_test_core_element_rep
#print axioms SAP.hill_test_core_rep_add
#print axioms SAP.hill_test_core_rep_smul
#print axioms SAP.hill_test_end_neg
#print axioms SAP.hill_test_rep_apply_add
#print axioms SAP.hill_test_rep_apply_smul
#print axioms SAP.hill_test_rep_apply_rotate
#print axioms SAP.hill_test_complexify_element
#print axioms SAP.hill_test_core_element_rotate
#print axioms SAP.hill_test_hermitian_lax_element
#print axioms SAP.hill_test_hermitian_lax_symmetry
#print axioms SAP.hill_test_complexify_commute
#print axioms SAP.hill_test_hermitian_lax_commute
#print axioms SAP.hill_test_hermitian_lax_square
#print axioms SAP.hill_lax_B_add_smooth
#print axioms SAP.hill_lax_power_add_smooth
#print axioms SAP.hill_lax_A_add_smooth
#print axioms SAP.hill_lax_polynomial_add_smooth
#print axioms SAP.hill_lax_polynomial_scale_smooth
#print axioms SAP.hill_test_real_actual_graph
#print axioms SAP.hill_test_complex_actual_graph
#print axioms SAP.hill_test_l2_jets
#print axioms SAP.hill_l2_bounded_product
#print axioms SAP.hill_l2_bounded_product_norm
#print axioms SAP.hill_l2_sum_mem
#print axioms SAP.hill_l2_sum_toLp
#print axioms SAP.hill_l2_jet_mul_mem
#print axioms SAP.hill_l2_jets_mul
#print axioms SAP.hill_l2_jets_deriv
#print axioms SAP.hill_l2_jets_sub
#print axioms SAP.hill_l2_jets_neg
#print axioms SAP.hill_l2_jets_scale
#print axioms SAP.hill_l2_jets_add
#print axioms SAP.hill_bounded_jets_periodic
#print axioms SAP.hill_bounded_jets_shift
#print axioms SAP.hill_green_smooth_bootstrap
#print axioms SAP.hill_iteratedDeriv_two
#print axioms SAP.hill_green_all_l2_derivatives
#print axioms SAP.hill_green_smooth_l2_solution
#print axioms SAP.hill_jet_l2_ae
#print axioms SAP.hill_jet_l2_test_zero
#print axioms SAP.hill_jet_l2_sub
#print axioms SAP.hill_jet_l2_add
#print axioms SAP.hill_jet_l2_neg
#print axioms SAP.hill_jet_l2_deriv
#print axioms SAP.hill_jet_l2_scale
#print axioms SAP.hillL2MultiplierMem
#print axioms SAP.hill_l2_multiplier_ae
#print axioms SAP.hill_jet_multiplier_ae
#print axioms SAP.hill_jet_product_map_continuous
#print axioms SAP.hill_jet_product_map_actual
#print axioms SAP.hill_real_shift_eq
#print axioms SAP.hill_real_shift_test
#print axioms SAP.hill_real_shift_l2_jets
#print axioms SAP.hill_real_shift_jet_continuous
#print axioms SAP.hill_real_shift_jet_actual

namespace SAP
open Polynomial

/-! S288: simultaneous approximation of all classical L2 jets. -/
noncomputable def hillGraphBump (N : ℕ) : ContDiffBump (0 : ℝ) :=
  by
  have hn : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
  refine ⟨(N:ℝ)+1,2*((N:ℝ)+1),?_,?_⟩ <;> linarith

noncomputable def hillGraphCut (N : ℕ) (t : ℝ) : ℝ := hillGraphBump N t

theorem hill_graph_cut_test (N : ℕ) : HillTest (hillGraphCut N) :=
  ⟨(hillGraphBump N).contDiff,(hillGraphBump N).hasCompactSupport⟩

theorem hill_graph_cut_rescale (N : ℕ) : hillGraphCut N =
    fun t => hillGraphCut 0 (((N:ℝ)+1)⁻¹*t) := by
  funext t
  unfold hillGraphCut
  rw [ContDiffBump.apply,ContDiffBump.apply]
  simp [hillGraphBump,smul_eq_mul]
  have h : (N:ℝ)+1 ≠ 0 := by positivity
  field_simp

theorem hill_graph_cut_deriv_scale (N k : ℕ) :
    iteratedDeriv k (hillGraphCut N) = fun t => (((N:ℝ)+1)⁻¹)^k *
      iteratedDeriv k (hillGraphCut 0) (((N:ℝ)+1)⁻¹*t) := by
  rw [hill_graph_cut_rescale]
  exact iteratedDeriv_comp_const_mul ((hill_smooth_iff_all _).mp (hill_graph_cut_test 0).1 k) _

theorem hill_graph_cut_uniform (k : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ N t, |iteratedDeriv k (hillGraphCut N) t| ≤ C := by
  have ht := hill_test_iteratedDeriv (hill_graph_cut_test 0) k
  have hb : BddAbove (Set.range (fun t => |iteratedDeriv k (hillGraphCut 0) t|)) := by
    have hc : IsCompact (tsupport (iteratedDeriv k (hillGraphCut 0))) := ht.2
    have hi := (hc.image ht.1.continuous.abs).bddAbove
    obtain ⟨B,hB⟩ := hi
    refine ⟨max B 0,?_⟩
    rintro _ ⟨t,rfl⟩
    by_cases hm : t ∈ tsupport (iteratedDeriv k (hillGraphCut 0))
    · exact (hB ⟨t,hm,rfl⟩).trans (le_max_left _ _)
    · have hz : iteratedDeriv k (hillGraphCut 0) t=0 := by
        by_contra hn
        exact hm (subset_closure (show t ∈ Function.support (iteratedDeriv k (hillGraphCut 0)) from hn))
      change |iteratedDeriv k (hillGraphCut 0) t| ≤ max B 0
      rw [hz,abs_zero]
      exact le_max_right _ _
  obtain ⟨B,hB⟩ := hb
  refine ⟨max B 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro N t
  rw [hill_graph_cut_deriv_scale,abs_mul,abs_pow]
  have hpos : 0< (N:ℝ)+1 := by positivity
  have hinv : |((N:ℝ)+1)⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr hpos)]
    exact inv_le_one_of_one_le₀ (by have hn : 0 ≤ (N:ℝ) := Nat.cast_nonneg N; linarith)
  have hpow : |((N:ℝ)+1)⁻¹|^k ≤ 1 := pow_le_one₀ (abs_nonneg _) hinv
  exact (mul_le_mul_of_nonneg_right hpow (abs_nonneg _)).trans
    (by simpa only [one_mul] using (hB ⟨_,rfl⟩).trans (le_max_left B 1))

theorem hill_graph_cut_local_one (t : ℝ) : ∀ᶠ N : ℕ in atTop,
    hillGraphCut N =ᶠ[𝓝 t] (fun _ : ℝ => (1:ℝ)) := by
  obtain ⟨M,hM⟩ := exists_nat_gt |t|
  filter_upwards [eventually_ge_atTop M] with N hN
  have ht : t ∈ Metric.ball (0:ℝ) (hillGraphBump N).rIn := by
    change dist t 0 < (N:ℝ)+1
    rw [Real.dist_eq,sub_zero]
    exact lt_of_lt_of_le hM (by exact_mod_cast (show M≤N+1 by omega))
  exact (hillGraphBump N).eventuallyEq_one_of_mem_ball ht

theorem hill_graph_cut_jet_limit (k : ℕ) (t : ℝ) :
    Tendsto (fun N => iteratedDeriv k (hillGraphCut N) t) atTop
      (𝓝 (iteratedDeriv k (fun _ : ℝ => (1:ℝ)) t)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [hill_graph_cut_local_one t] with N hN
  exact (Filter.EventuallyEq.iteratedDeriv_eq k hN).symm

theorem hill_graph_cut_product_test {u : ℝ → ℝ} (hu : HillL2Jets u) (N : ℕ) :
    HillTest (fun t => hillGraphCut N t*u t) :=
  ⟨hill_smooth_mul (hill_graph_cut_test N).1 hu.1,(hill_graph_cut_test N).2.mul_right⟩

/-! Dominated convergence in the real L2 norm, using actual representatives. -/
theorem hill_l2_dominated_zero {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ N, MemLp (f N) 2 volume) (hg : Integrable g)
    (hb : ∀ N t, (f N t)^2≤g t)
    (ht : ∀ t, Tendsto (fun N => f N t) atTop (𝓝 0)) :
    Tendsto (fun N => (hf N).toLp (f N)) atTop (𝓝 (0:HillL2)) := by
  have hi : Tendsto (fun N => ∫ t : ℝ, (f N t)^2) atTop (𝓝 (0:ℝ)) := by
    simpa using (tendsto_integral_of_dominated_convergence (μ := (volume : Measure ℝ)) g
      (fun N => (hf N).aestronglyMeasurable.pow 2) hg
      (fun N => Filter.Eventually.of_forall (fun t => by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact hb N t))
      (Filter.Eventually.of_forall (fun t => (ht t).pow 2)))
  have he (N : ℕ) : ‖(hf N).toLp (f N)‖^2 = ∫ t : ℝ, (f N t)^2 := by
    exact hill_l2_norm_square (hf N)
  have hs : Tendsto (fun N => ‖(hf N).toLp (f N)‖^2) atTop (𝓝 (0:ℝ)) := by
    simpa only [he] using hi
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  have hsq := Real.continuous_sqrt.continuousAt.tendsto.comp hs
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hsq

/-! Each term of the differentiated cutoff product converges in L2. -/
theorem hill_graph_cut_product_term {u : ℝ → ℝ} (hu : HillL2Jets u) (k j : ℕ) :
    ∃ hm : ∀ N, MemLp (fun t => (iteratedDeriv j (hillGraphCut N) t-
      iteratedDeriv j (fun _ : ℝ => (1:ℝ)) t)*iteratedDeriv k u t) 2 volume,
    Tendsto (fun N => (hm N).toLp _) atTop (𝓝 (0:HillL2)) := by
  obtain ⟨C,hC,hb⟩ := hill_graph_cut_uniform j
  let a := fun N t => iteratedDeriv j (hillGraphCut N) t-iteratedDeriv j (fun _ : ℝ => (1:ℝ)) t
  have hconst : ∀ t : ℝ, |iteratedDeriv j (fun _ : ℝ => (1:ℝ)) t| ≤ 1 := by
    intro t
    cases j with
    | zero => simp
    | succ j => simp [iteratedDeriv_succ']
  have hab : ∀ N t, |a N t|≤C+1 := by
    intro N t
    exact (abs_sub _ _).trans (add_le_add (hb N t) (hconst t))
  have hm (N : ℕ) : MemLp (fun t => a N t*iteratedDeriv k u t) 2 volume :=
    hill_l2_bounded_product ((hill_smooth_iterated_derivative (hill_graph_cut_test N).1 j).continuous.sub
      (hill_smooth_iterated_derivative (hill_smooth_const 1) j).continuous) (hu.2 k) (by linarith) (hab N)
  refine ⟨hm,?_⟩
  apply hill_l2_dominated_zero hm (g := fun t => (C+1)^2*(iteratedDeriv k u t)^2)
  · exact ((memLp_two_iff_integrable_sq (hu.2 k).aestronglyMeasurable).mp (hu.2 k)).const_mul _
  · intro N t
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    nlinarith [hab N t,abs_nonneg (a N t),sq_abs (a N t)]
  · intro t
    have h := (hill_graph_cut_jet_limit j t).sub
      (tendsto_const_nhds (x := iteratedDeriv j (fun _ : ℝ => (1:ℝ)) t))
    simpa [a] using h.mul (tendsto_const_nhds (x := iteratedDeriv k u t))

/-! The closure of compact test jets contains the full smooth L2 jet space. -/
theorem hill_graph_cut_all_jets {u : ℝ → ℝ} (hu : HillL2Jets u) :
    Tendsto (fun N => hillJetL2 (fun t => hillGraphCut N t*u t)
      (hill_test_l2_jets (hill_graph_cut_product_test hu N))) atTop (𝓝 (hillJetL2 u hu)) := by
  apply tendsto_pi_nhds.mpr
  intro k
  let v := fun N t => hillGraphCut N t*u t
  have hv (N : ℕ) : HillL2Jets (v N) := hill_test_l2_jets (hill_graph_cut_product_test hu N)
  let w := fun N t => v N t-u t
  have hw (N : ℕ) : HillL2Jets (w N) := hill_l2_jets_sub (hv N) hu
  have hterm : ∀ j : ℕ, ∃ hm : ∀ N, MemLp (fun t =>
      (iteratedDeriv j (hillGraphCut N) t-iteratedDeriv j (fun _ : ℝ => (1:ℝ)) t)*
        iteratedDeriv (k-j) u t) 2 volume,
      Tendsto (fun N => (hm N).toLp _) atTop (𝓝 (0:HillL2)) :=
    fun j => hill_graph_cut_product_term hu (k-j) j
  choose hm ht using hterm
  let F := fun N j => (k.choose j:ℝ) • (hm j N).toLp _
  have hF : Tendsto (fun N => ∑ j ∈ Finset.range (k+1), F N j) atTop (𝓝 (0:HillL2)) := by
    have h := tendsto_finsetSum (Finset.range (k+1)) (fun j _ => (ht j).const_smul (k.choose j:ℝ))
    simpa [F] using h
  have he (N : ℕ) : hillJetL2 (w N) (hw N) k = ∑ j ∈ Finset.range (k+1), F N j := by
    apply Lp.ext
    have ha (j : ℕ) : ∀ᵐ t ∂(volume : Measure ℝ), F N j t = (k.choose j:ℝ)*
        ((iteratedDeriv j (hillGraphCut N) t-iteratedDeriv j (fun _ : ℝ => (1:ℝ)) t)*iteratedDeriv (k-j) u t) := by
      filter_upwards [Lp.coeFn_smul (k.choose j:ℝ) ((hm j N).toLp _),(hm j N).coeFn_toLp] with t h1 h2
      change ((k.choose j:ℝ) • (hm j N).toLp _) t = _
      rw [h1,Pi.smul_apply,h2,smul_eq_mul]
    have hall := (Filter.eventually_all_finset (Finset.range (k+1))).2 (fun j _ => ha j)
    filter_upwards [hill_jet_l2_ae (w N) (hw N) k,Lp.coeFn_fun_finsetSum (Finset.range (k+1)) (F N),hall] with t h1 h2 h3
    rw [h1,h2]
    have hfun : w N = fun t => (hillGraphCut N t-1)*u t := by funext t; dsimp [w,v]; ring
    rw [hfun,iteratedDeriv_fun_mul ((hill_smooth_iff_all _).mp (hill_smooth_sub (hill_graph_cut_test N).1 (hill_smooth_const 1)) k).contDiffAt ((hill_smooth_iff_all _).mp hu.1 k).contDiffAt]
    apply Finset.sum_congr rfl
    intro j hj
    rw [h3 j hj,iteratedDeriv_fun_sub ((hill_smooth_iff_all _).mp (hill_graph_cut_test N).1 j).contDiffAt ((hill_smooth_iff_all _).mp (hill_smooth_const 1) j).contDiffAt]
    ring
  have hdiff : Tendsto (fun N => hillJetL2 (w N) (hw N) k) atTop (𝓝 0) := hF.congr' (Filter.Eventually.of_forall (fun N => (he N).symm))
  have hadd := hdiff.add (tendsto_const_nhds (x := hillJetL2 u hu k))
  simpa only [hill_jet_l2_sub (hv _) hu,sub_add_cancel,zero_add,w,v,hv,hw] using hadd

/-! The product topology of all jets makes every finite iterate of a
real shifted Hill operator continuous. -/
theorem hill_graph_shift_iterate_continuous {q : ℝ → ℝ} (hq : HillBoundedJets q) (E : ℝ) (n : ℕ) :
    Continuous ((hillRealShiftJet q hq E)^[n]) :=
  (hill_real_shift_jet_continuous q hq E).iterate n

theorem hill_graph_shift_iterate_regular {q u : ℝ → ℝ} (hq : HillBoundedJets q) (hu : HillL2Jets u)
    (E : ℝ) (n : ℕ) : HillL2Jets ((hillRealShift q E)^[n] u) := by
  induction n with
  | zero => exact hu
  | succ n ih => rw [Function.iterate_succ_apply']; exact hill_real_shift_l2_jets hq ih E

theorem hill_graph_shift_iterate_actual {q u : ℝ → ℝ} (hq : HillBoundedJets q) (hu : HillL2Jets u)
    (E : ℝ) (n : ℕ) : (hillRealShiftJet q hq E)^[n] (hillJetL2 u hu) =
      hillJetL2 ((hillRealShift q E)^[n] u) (hill_graph_shift_iterate_regular hq hu E n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    refine (hill_real_shift_jet_actual hq (hill_graph_shift_iterate_regular hq hu E n) E).trans ?_
    have hh (v w : ℝ → ℝ) (hv : HillL2Jets v) (hw : HillL2Jets w) (he : v=w) :
        hillJetL2 v hv=hillJetL2 w hw := by subst w; rfl
    apply hh
    exact (Function.iterate_succ_apply' (hillRealShift q E) n u).symm

theorem hill_graph_shift_iterate_approximation {q u : ℝ → ℝ} (hq : HillBoundedJets q) (hu : HillL2Jets u)
    (E : ℝ) (n : ℕ) : Tendsto (fun N => hillJetL2 ((hillRealShift q E)^[n] (fun t => hillGraphCut N t*u t))
      (hill_graph_shift_iterate_regular hq (hill_test_l2_jets (hill_graph_cut_product_test hu N)) E n)) atTop
      (𝓝 (hillJetL2 ((hillRealShift q E)^[n] u) (hill_graph_shift_iterate_regular hq hu E n))) := by
  have h := (hill_graph_shift_iterate_continuous hq E n).continuousAt.tendsto.comp (hill_graph_cut_all_jets hu)
  simpa only [Function.comp_def,hill_graph_shift_iterate_actual] using h

end SAP

namespace SAP
open Polynomial

noncomputable def hillCompactJetSet : Set (ℕ → HillL2) :=
  Set.range (fun u : {u : ℝ → ℝ // HillTest u} => hillJetL2 u.1 (hill_test_l2_jets u.2))

theorem hill_graph_cut_mem_closure {u : ℝ → ℝ} (hu : HillL2Jets u) :
    hillJetL2 u hu ∈ closure hillCompactJetSet := by
  apply isClosed_closure.mem_of_tendsto (hill_graph_cut_all_jets hu)
  exact Filter.Eventually.of_forall (fun N => subset_closure
    ⟨⟨_,hill_graph_cut_product_test hu N⟩,rfl⟩)

theorem hill_graph_shift_jet_range {q : ℝ → ℝ} {E L : ℝ}
    (F : HillFrame q E) (hq : HillBoundedJets q) (hp : Function.Periodic q L) (hL : 0<L)
    (hgap : 4<(F.y L+F.r L)^2) :
    hillCompactJetSet ⊆ closure (hillRealShiftJet q hq E '' hillCompactJetSet) := by
  rintro x ⟨f,rfl⟩
  obtain ⟨Y,hY,he⟩ := hill_green_smooth_l2_solution F hq hp hL hgap f.2
  have hmap : hillRealShiftJet q hq E (hillJetL2 Y hY) ∈ closure (hillRealShiftJet q hq E '' hillCompactJetSet) :=
    closure_minimal (t := hillRealShiftJet q hq E ⁻¹' closure (hillRealShiftJet q hq E '' hillCompactJetSet))
      (fun y hy => subset_closure ⟨y,hy,rfl⟩)
      (isClosed_closure.preimage (hill_real_shift_jet_continuous q hq E)) (hill_graph_cut_mem_closure hY)
  rw [hill_real_shift_jet_actual] at hmap
  have hEq : hillRealShift q E Y=f.1 := (hill_real_shift_eq q E Y).trans he
  -- The representatives of all derivative orders agree after substituting the equation.
  have hj : hillJetL2 (hillRealShift q E Y) (hill_real_shift_l2_jets hq hY E)=
      hillJetL2 f.1 (hill_test_l2_jets f.2) := by
    funext k
    apply Lp.ext
    filter_upwards [hill_jet_l2_ae _ (hill_real_shift_l2_jets hq hY E) k,
      hill_jet_l2_ae f.1 (hill_test_l2_jets f.2) k] with t h1 h2
    rw [h1,h2,hEq]
  simpa only [hj] using hmap

theorem hill_dense_iterate_closure {X : Type*} [TopologicalSpace X] (F : X → X)
    (hF : Continuous F) (U : Set X) (hU : U ⊆ closure (F '' U)) (n : ℕ) :
    U ⊆ closure ((F^[n]) '' U) := by
  induction n with
  | zero => simpa using (subset_closure : U ⊆ closure U)
  | succ n ih =>
    have hsub : F '' U ⊆ closure ((F^[n+1]) '' U) := by
      rintro x ⟨y,hy,rfl⟩
      apply closure_minimal (s := (F^[n]) '' U)
        (t := F ⁻¹' closure ((F^[n+1]) '' U)) _ (isClosed_closure.preimage hF) (ih hy)
      rintro z ⟨v,hv,rfl⟩
      exact subset_closure ⟨v,hv,by rw [Function.iterate_succ_apply']⟩
    exact hU.trans (closure_minimal hsub isClosed_closure)

theorem hill_graph_shift_power_test {q u : ℝ → ℝ} (hq : HillSmooth q) (hu : HillTest u)
    (E : ℝ) (n : ℕ) : HillTest ((hillRealShift q E)^[n] u) := by
  induction n with
  | zero => exact hu
  | succ n ih => rw [Function.iterate_succ_apply']; exact hill_real_shift_test hq ih E

theorem hill_graph_shift_power_range_real {q : ℝ → ℝ} {E L : ℝ}
    (F : HillFrame q E) (hq : HillBoundedJets q) (hp : Function.Periodic q L) (hL : 0<L)
    (hgap : 4<(F.y L+F.r L)^2) (n : ℕ) :
    Dense (Set.range (fun u : {u : ℝ → ℝ // HillTest u} =>
      hillTestL2 ((hillRealShift q E)^[n] u.1) (hill_graph_shift_power_test hq.1 u.2 E n))) := by
  let U := hillCompactJetSet
  let J := hillRealShiftJet q hq E
  have hU : U ⊆ closure ((J^[n]) '' U) :=
    hill_dense_iterate_closure J (hill_real_shift_jet_continuous q hq E) U
      (hill_graph_shift_jet_range F hq hp hL hgap) n
  let R := Set.range (fun u : {u : ℝ → ℝ // HillTest u} =>
      hillTestL2 ((hillRealShift q E)^[n] u.1) (hill_graph_shift_power_test hq.1 u.2 E n))
  have hsub : {x : HillL2 | ∃ u : ℝ → ℝ, ∃ hu : HillTest u, hillTestL2 u hu=x} ⊆ closure R := by
    rintro x ⟨u,hu,rfl⟩
    have hx := hU (show hillJetL2 u (hill_test_l2_jets hu) ∈ U from ⟨⟨u,hu⟩,rfl⟩)
    have hh : hillJetL2 u (hill_test_l2_jets hu) 0 ∈ closure R := by
      apply closure_minimal (s := (J^[n]) '' U)
        (t := (fun z : ℕ → HillL2 => z 0) ⁻¹' closure R) _
        (isClosed_closure.preimage (continuous_apply 0)) hx
      rintro y ⟨z,⟨v,rfl⟩,rfl⟩
      apply subset_closure
      refine ⟨v,?_⟩
      change _ = ((J^[n]) (hillJetL2 v.1 (hill_test_l2_jets v.2))) 0
      rw [hill_graph_shift_iterate_actual]
      exact (hill_jet_l2_test_zero (hill_graph_shift_power_test hq.1 v.2 E n)).symm
    simpa only [hill_jet_l2_test_zero hu] using hh
  intro x
  exact closure_minimal hsub isClosed_closure (hill_test_real_dense x)

noncomputable def hillTestShiftEnd (q : ℝ → ℝ) (hq : HillSmooth q) (E : ℝ) : HillTestEnd where
  act := hillRealShift q E
  maps := fun _ hu => hill_real_shift_test hq hu E
  adds := by
    intro u v hu hv
    rw [hill_real_shift_eq,hill_real_shift_eq,hill_real_shift_eq,hill_lax_L_add_smooth q hu.1 hv.1]
    funext t
    ring
  scales := by
    intro u hu c
    rw [hill_real_shift_eq,hill_real_shift_eq,hill_lax_L_const_mul q hu.1 c]
    funext t
    ring

theorem hill_test_real_shift_complexify (q : ℝ → ℝ) (hq : HillSmooth q) (E : ℝ) :
    hillTestComplexify (hillTestShiftEnd q hq E) =
      hillSAPCoreShift hillTestComplexCore (hillTestComplexify (hillTestHillEnd q hq)) (E:ℂ) := by
  apply LinearMap.ext
  intro x
  obtain ⟨p,rfl⟩ : ∃ p : HillTestRep, hillTestCoreElement p=x := ⟨_,hill_test_core_element_rep x⟩
  rw [hill_core_shift_apply,hill_test_complexify_element,hill_test_complexify_element,sub_eq_add_neg,← neg_smul]
  apply Subtype.ext
  change hillTestRepL2 (hillTestRepApply (hillTestShiftEnd q hq E) p)=
    hillTestRepL2 (hillTestRepApply (hillTestHillEnd q hq) p)+(- (E:ℂ)) • hillTestRepL2 p
  rw [← hill_test_rep_smul_l2,← hill_test_rep_add_l2]
  apply congrArg hillTestRepL2
  apply hill_test_rep_ext
  · funext t
    change hillRealShift q E p.re t = hillLaxL q p.re t + ((-(E:ℂ)).re*p.re t+ (-(E:ℂ)).im*(-p.im t))
    rw [hill_real_shift_eq]
    simp; ring
  · funext t
    change hillRealShift q E p.im t = hillLaxL q p.im t + ((-(E:ℂ)).re*p.im t+ (-(E:ℂ)).im*p.re t)
    rw [hill_real_shift_eq]
    simp; ring

noncomputable def hillTestRepShiftPower (q : ℝ → ℝ) (hq : HillSmooth q) (E : ℝ) (n : ℕ) (p : HillTestRep) : HillTestRep :=
  ⟨(hillRealShift q E)^[n] p.re,(hillRealShift q E)^[n] p.im,
    hill_graph_shift_power_test hq p.hre E n,hill_graph_shift_power_test hq p.him E n⟩

theorem hill_test_shift_power_complexify (q : ℝ → ℝ) (hq : HillSmooth q) (E : ℝ) (n : ℕ) (p : HillTestRep) :
    (hillSAPCoreShift hillTestComplexCore (hillTestComplexify (hillTestHillEnd q hq)) (E:ℂ))^[n]
        (hillTestCoreElement p) = hillTestCoreElement (hillTestRepShiftPower q hq E n p) := by
  rw [← hill_test_real_shift_complexify]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,hill_test_complexify_element]
    apply congrArg hillTestCoreElement
    apply hill_test_rep_ext <;> simp only [hillTestRepApply,hillTestShiftEnd,hillTestRepShiftPower,Function.iterate_succ_apply']

theorem hill_graph_shift_power_range_complex {q : ℝ → ℝ} {E L : ℝ}
    (F : HillFrame q E) (hq : HillBoundedJets q) (hp : Function.Periodic q L) (hL : 0<L)
    (hgap : 4<(F.y L+F.r L)^2) (n : ℕ) :
    Dense (Set.range (fun x : hillTestComplexCore =>
      ((hillSAPCoreShift hillTestComplexCore (hillTestComplexify (hillTestHillEnd q hq.1)) (E:ℂ))^[n] x:HillComplexL2))) := by
  let U := Set.range (fun u : {u : ℝ → ℝ // HillTest u} =>
    hillTestL2 ((hillRealShift q E)^[n] u.1) (hill_graph_shift_power_test hq.1 u.2 E n))
  have hU : Dense U := hill_graph_shift_power_range_real F hq hp hL hgap n
  have hd : Dense (hillL2Assemble '' (U ×ˢ U)) := by
    intro x
    have hx : hillL2Coordinates x ∈ closure (U ×ˢ U) := (hU.prod hU) _
    have h : hillL2Assemble (hillL2Coordinates x) ∈ closure (hillL2Assemble '' (U ×ˢ U)) :=
      closure_minimal (t := hillL2Assemble ⁻¹' closure (hillL2Assemble '' (U ×ˢ U)))
        (fun y hy => subset_closure ⟨y,hy,rfl⟩) (isClosed_closure.preimage hill_l2_assemble_continuous) hx
    rwa [hill_l2_assemble_coordinates] at h
  apply hd.mono
  rintro x ⟨p,hp,rfl⟩
  obtain ⟨u,hu⟩ := hp.1
  obtain ⟨v,hv⟩ := hp.2
  let r : HillTestRep := ⟨u.1,v.1,u.2,v.2⟩
  refine ⟨hillTestCoreElement r,?_⟩
  change (↑((hillSAPCoreShift hillTestComplexCore (hillTestComplexify (hillTestHillEnd q hq.1)) (E:ℂ))^[n] (hillTestCoreElement r)):HillComplexL2) = hillL2Assemble p
  rw [hill_test_shift_power_complexify]
  change hillL2Assemble (hillTestL2 ((hillRealShift q E)^[n] u.1) _,
    hillTestL2 ((hillRealShift q E)^[n] v.1) _)=hillL2Assemble p
  exact congrArg hillL2Assemble (Prod.ext hu hv)

end SAP

namespace SAP
open Polynomial

/-! Resolvent factorization on the actual graph. No invariance of compact
support under an inverse is assumed. -/
section S288Polynomial
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

noncomputable def hillResolventFactor (B : H →L[ℂ] H) (a z : ℂ) : H →L[ℂ] H :=
  ContinuousLinearMap.id ℂ H + (a-z) • B

theorem hill_resolvent_factor_surjective {G : Submodule ℂ (H × H)} {a z : ℂ}
    {B C : H →L[ℂ] H} (hB : HillGraphInverse G a B) (hC : HillGraphInverse G z C) :
    Function.Surjective (hillResolventFactor B a z) := by
  intro f
  refine ⟨hillResolventFactor C z a f,?_⟩
  have h := hill_graph_inverse_difference hB hC f
  change (f+(z-a) • C f)+(a-z) • B (f+(z-a) • C f)=f
  rw [map_add,map_smul,smul_add,smul_smul]
  have hh : (a-z) • B (C f)=B f-C f := h.symm
  rw [mul_comm (a-z) (z-a),← smul_smul,hh,smul_sub]
  simp only [show z-a= -(a-z) by ring,neg_smul]
  abel

theorem hill_resolvent_factor_core {G : Submodule ℂ (H × H)} {a : ℂ}
    {B : H →L[ℂ] H} (hB : HillGraphInverse G a B)
    (D : Submodule ℂ H) (S : D →ₗ[ℂ] D)
    (hS : ∀ x : D, ((x:H),(S x:H))∈G) (z : ℂ) (x : D) :
    hillResolventFactor B a z ((hillSAPCoreShift D S a x:H))=
      (hillSAPCoreShift D S z x:H) := by
  have hx := hB.2 _ (hS x)
  change B ((S x:H)-a • (x:H))=(x:H) at hx
  change ((S x:H)-a • (x:H))+(a-z) • B ((S x:H)-a • (x:H))=(S x:H)-z • (x:H)
  rw [hx,sub_smul]
  abel

theorem hill_core_shift_aeval (D : Submodule ℂ H) (S : D →ₗ[ℂ] D) (z : ℂ) :
    aeval S (X-C z : ℂ[X])=hillSAPCoreShift D S z := by
  simp only [map_sub,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one]
  rfl

theorem hill_polynomial_core_shift_commute (D : Submodule ℂ H) (S : D →ₗ[ℂ] D)
    (P : ℂ[X]) (a : ℂ) (x : D) :
    aeval S P (hillSAPCoreShift D S a x)=hillSAPCoreShift D S a (aeval S P x) := by
  rw [← hill_core_shift_aeval D S a]
  have h := congrArg (aeval S : ℂ[X] →ₐ[ℂ] Module.End ℂ D) (mul_comm P (X-C a))
  rw [map_mul,map_mul] at h
  exact congrArg (fun F : Module.End ℂ D => F x) h

/-- Every nonzero polynomial with its roots in the graph resolvent is a
surjective bounded factor of a sufficiently high fixed shifted power. -/
theorem hill_polynomial_resolvent_factorization {G : Submodule ℂ (H × H)} {a : ℂ}
    {B : H →L[ℂ] H} (hB : HillGraphInverse G a B)
    (D : Submodule ℂ H) (S : D →ₗ[ℂ] D)
    (hS : ∀ x : D, ((x:H),(S x:H))∈G) (P : ℂ[X]) (hP : P≠0)
    (hr : ∀ z : ℂ, P.eval z=0 → ∃ C : H →L[ℂ] H, HillGraphInverse G z C) :
    ∃ n : ℕ, ∃ M : H →L[ℂ] H, Function.Surjective M ∧ ∀ x : D,
      M (((hillSAPCoreShift D S a)^[n] x : D):H)=(aeval S P x:H) := by
  let d := P.natDegree
  have hd : P.natDegree ≤ d := le_rfl
  clear_value d
  induction d generalizing P with
  | zero =>
    have hdeg : P.natDegree=0 := Nat.eq_zero_of_le_zero hd
    have he : P=C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    have hc : P.coeff 0≠0 := by intro h; apply hP; rw [he,h,map_zero]
    refine ⟨0,P.coeff 0 • ContinuousLinearMap.id ℂ H,?_,?_⟩
    · intro f
      refine ⟨(P.coeff 0)⁻¹ • f,?_⟩
      change P.coeff 0 • ((P.coeff 0)⁻¹ • f)=f
      rw [smul_smul,mul_inv_cancel₀ hc,one_smul]
    · intro x
      have hx : aeval S P = P.coeff 0 • (1:Module.End ℂ D) := by
        conv_lhs => rw [he]
        simp [Algebra.algebraMap_eq_smul_one]
      rw [hx]
      rfl
  | succ d ih =>
    by_cases hroot : ∃ z : ℂ, P.eval z=0
    · obtain ⟨z,hz⟩ := hroot
      obtain ⟨Q,hQ⟩ := hill_complex_polynomial_root_division P z hz
      have hnQ : Q≠0 := by intro h; apply hP; rw [hQ,h,mul_zero]
      have hdeg : Q.natDegree < P.natDegree := by
        rw [hQ,Polynomial.natDegree_mul (X_sub_C_ne_zero z) hnQ,Polynomial.natDegree_X_sub_C]
        omega
      have hqr : ∀ w : ℂ, Q.eval w=0 → ∃ C : H →L[ℂ] H, HillGraphInverse G w C := by
        intro w hw
        apply hr w
        rw [hQ,eval_mul,hw,mul_zero]
      obtain ⟨n,M,hM,he⟩ := ih Q hnQ hqr (by omega)
      obtain ⟨C,hC⟩ := hr z hz
      refine ⟨n+1,(hillResolventFactor B a z).comp M,
        (hill_resolvent_factor_surjective hB hC).comp hM,?_⟩
      intro x
      rw [Function.iterate_succ_apply]
      change hillResolventFactor B a z (M (((hillSAPCoreShift D S a)^[n]
        (hillSAPCoreShift D S a x):D):H))=(aeval S P x:H)
      rw [he,hill_polynomial_core_shift_commute,hill_resolvent_factor_core hB D S hS,
        hQ,map_mul, hill_core_shift_aeval D S z]
      rfl
    · have hh : ∀ z : ℂ, P.eval z≠0 := fun z hz => hroot ⟨z,hz⟩
      obtain ⟨c,hc,hPc⟩ := hill_complex_rootfree_polynomial_constant P hh
      refine ⟨0,c • ContinuousLinearMap.id ℂ H,?_,?_⟩
      · intro f
        refine ⟨c⁻¹ • f,?_⟩
        change c • (c⁻¹ • f)=f
        rw [smul_smul,mul_inv_cancel₀ hc,one_smul]
      · intro x
        rw [hPc]
        simp [Algebra.algebraMap_eq_smul_one]

theorem hill_polynomial_range_dense_of_shift_powers {G : Submodule ℂ (H × H)} {a : ℂ}
    {B : H →L[ℂ] H} (hB : HillGraphInverse G a B)
    (D : Submodule ℂ H) (S : D →ₗ[ℂ] D)
    (hS : ∀ x : D, ((x:H),(S x:H))∈G)
    (hd : ∀ n : ℕ, Dense (Set.range (fun x : D => (((hillSAPCoreShift D S a)^[n] x:D):H))))
    (P : ℂ[X]) (hP : P≠0)
    (hr : ∀ z : ℂ, P.eval z=0 → ∃ C : H →L[ℂ] H, HillGraphInverse G z C) :
    Dense (Set.range (fun x : D => (aeval S P x:H))) := by
  obtain ⟨n,M,hM,he⟩ := hill_polynomial_resolvent_factorization hB D S hS P hP hr
  have hh := hM.denseRange.dense_image M.continuous (hd n)
  apply hh.mono
  rintro y ⟨_,⟨x,rfl⟩,rfl⟩
  exact ⟨x,(he x).symm⟩

end S288Polynomial

/-! Real polynomials evaluated on the concrete complex test core. -/
set_option maxHeartbeats 2000000 in
theorem hill_test_power_complexify (q : ℝ → ℝ) (hq : HillSmooth q) (n : ℕ) (p : HillTestRep) :
    ((hillTestComplexify (hillTestHillEnd q hq))^n) (hillTestCoreElement p)=
      hillTestCoreElement ⟨hillLaxPower q n p.re,hillLaxPower q n p.im,
        hill_test_power hq p.hre n,hill_test_power hq p.him n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ']
    change hillTestComplexify (hillTestHillEnd q hq)
      (((hillTestComplexify (hillTestHillEnd q hq))^n) (hillTestCoreElement p)) = _
    rw [ih,hill_test_complexify_element]
    rfl

set_option maxHeartbeats 2000000 in
theorem hill_test_polynomial_aeval (q : ℝ → ℝ) (hq : HillSmooth q) (R : ℝ[X]) :
    aeval (hillTestComplexify (hillTestHillEnd q hq)) (R.map Complex.ofRealHom)=
      hillTestComplexify (hillTestPolyEnd q hq R) := by
  apply LinearMap.ext
  intro x
  obtain ⟨p,rfl⟩ : ∃ p : HillTestRep, hillTestCoreElement p=x := ⟨_,hill_test_core_element_rep x⟩
  rw [hill_test_complexify_element]
  have hpoly : R.map Complex.ofRealHom = ∑ j ∈ Finset.range (R.natDegree+1), C (R.coeff j:ℂ)*X^j := by
    calc
      R.map Complex.ofRealHom =
          (∑ j ∈ Finset.range (R.natDegree+1), monomial j (R.coeff j)).map Complex.ofRealHom :=
        congrArg (fun p : ℝ[X] => p.map Complex.ofRealHom)
          (Polynomial.as_sum_range' R (R.natDegree+1) (by omega))
      _ = _ := by
        rw [Polynomial.map_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [Polynomial.map_monomial]
        apply hill_complex_polynomial_eval_ext
        intro z
        simp only [Polynomial.eval_monomial, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; rfl
  rw [hpoly,map_sum]
  simp only [map_mul,map_pow,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc,one_mul]
  rw [LinearMap.sum_apply]
  simp only [LinearMap.smul_apply,hill_test_power_complexify]
  apply Subtype.ext
  apply hill_l2_coordinates_injective
  let s := Finset.range (R.natDegree+1)
  let F := fun j => hillTestCoreElement ⟨hillLaxPower q j p.re,hillLaxPower q j p.im,
        hill_test_power hq p.hre j,hill_test_power hq p.him j⟩
  change hillL2Coordinates ((↑(∑ j ∈ s, (R.coeff j:ℂ) • F j)):HillComplexL2)=_
  have hsum : ((↑(∑ j ∈ s, (R.coeff j:ℂ) • F j)):HillComplexL2)=
      ∑ j ∈ s, (R.coeff j:ℂ) • (F j:HillComplexL2) := by
    exact map_sum hillTestComplexCore.subtype _ _
  rw [hsum,map_sum]
  have hcoords (j : ℕ) : hillL2Coordinates ((R.coeff j:ℂ) • (F j:HillComplexL2)) =
      (R.coeff j • hillTestL2 (hillLaxPower q j p.re) (hill_test_power hq p.hre j),
       R.coeff j • hillTestL2 (hillLaxPower q j p.im) (hill_test_power hq p.him j)) := by
    rw [hill_l2_coordinates_real_smul]
    change R.coeff j • hillL2Coordinates (hillTestComplexL2 _ _ _ _) = _
    rw [hill_test_complex_coordinates]
    rfl
  simp only [hcoords]
  change (∑ j ∈ s, (R.coeff j • hillTestL2 (hillLaxPower q j p.re) _,
      R.coeff j • hillTestL2 (hillLaxPower q j p.im) _)) = hillL2Coordinates (hillTestComplexL2 _ _ _ _)
  rw [hill_test_complex_coordinates]
  apply Prod.ext
  · rw [Prod.fst_sum]
    apply Lp.ext
    let G := fun j => R.coeff j • hillTestL2 (hillLaxPower q j p.re) (hill_test_power hq p.hre j)
    have hg (j : ℕ) : ∀ᵐ t ∂(volume : Measure ℝ), G j t=R.coeff j*hillLaxPower q j p.re t := by
      filter_upwards [Lp.coeFn_smul (R.coeff j) (hillTestL2 _ (hill_test_power hq p.hre j)),
        hill_test_l2_ae _ (hill_test_power hq p.hre j)] with t h1 h2
      change (R.coeff j • hillTestL2 _ (hill_test_power hq p.hre j)) t=_
      rw [h1,Pi.smul_apply,h2,smul_eq_mul]
    have hall := (Filter.eventually_all_finset s).2 (fun j _ => hg j)
    change (∑ j ∈ s, G j) =ᵐ[volume] hillTestL2 (hillLaxPolynomial q R p.re) (hill_test_polynomial hq p.hre R)
    filter_upwards [Lp.coeFn_fun_finsetSum s G,hall,hill_test_l2_ae _ (hill_test_polynomial hq p.hre R)] with t h1 h2 h3
    rw [h1,h3,hill_lax_polynomial_range q p.re R le_rfl]
    exact Finset.sum_congr rfl h2
  · rw [Prod.snd_sum]
    apply Lp.ext
    let G := fun j => R.coeff j • hillTestL2 (hillLaxPower q j p.im) (hill_test_power hq p.him j)
    have hg (j : ℕ) : ∀ᵐ t ∂(volume : Measure ℝ), G j t=R.coeff j*hillLaxPower q j p.im t := by
      filter_upwards [Lp.coeFn_smul (R.coeff j) (hillTestL2 _ (hill_test_power hq p.him j)),
        hill_test_l2_ae _ (hill_test_power hq p.him j)] with t h1 h2
      change (R.coeff j • hillTestL2 _ (hill_test_power hq p.him j)) t=_
      rw [h1,Pi.smul_apply,h2,smul_eq_mul]
    have hall := (Filter.eventually_all_finset s).2 (fun j _ => hg j)
    change (∑ j ∈ s, G j) =ᵐ[volume] hillTestL2 (hillLaxPolynomial q R p.im) (hill_test_polynomial hq p.him R)
    filter_upwards [Lp.coeFn_fun_finsetSum s G,hall,hill_test_l2_ae _ (hill_test_polynomial hq p.him R)] with t h1 h2 h3
    rw [h1,h3,hill_lax_polynomial_range q p.im R le_rfl]
    exact Finset.sum_congr rfl h2

end SAP

namespace SAP
open Polynomial

/-! Closing the actual SAP polynomial range and applying the already verified
self-adjoint graph theorem. -/
theorem hill_endpoint_polynomial_complex_map (A : Finset ℝ) :
    (hillEndpointPolynomial A).map Complex.ofRealHom=hillComplexDivisorPolynomial A := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [hillEndpointPolynomial,hillComplexDivisorPolynomial]
  | @insert e A he ih =>
    rw [hillEndpointPolynomial,hillComplexDivisorPolynomial,Finset.prod_insert he,Finset.prod_insert he,Polynomial.map_mul]
    change ((X-C e : ℝ[X]).map Complex.ofRealHom) * (hillEndpointPolynomial A).map Complex.ofRealHom =
      (X-C (e:ℂ))*hillComplexDivisorPolynomial A
    rw [ih]
    simp

theorem hill_actual_joint_polynomial_range {q : ℝ → ℝ} {L : ℝ} (hL : 0<L)
    (hq : HillSmooth q) (hp : Function.Periodic q L)
    (hb : Ici (0:ℝ) ⊆ hillRealSpectrum hq.continuous) (A : Finset ℝ)
    (hA : ∀ e, e∈A ↔ HillSimpleEdge hL hq.continuous hp e) :
    let D := hillTestComplexCore
    let S := hillTestComplexify (hillTestHillEnd q hq)
    let R := hillTestComplexify (hillTestPolyEnd q hq (hillEndpointPolynomial A))
    Dense (Set.range (fun x : D => ((S (S (R x+x))+(R x+x):D):HillComplexL2))) := by
  let D := hillTestComplexCore
  let S := hillTestComplexify (hillTestHillEnd q hq)
  let R := hillTestComplexify (hillTestPolyEnd q hq (hillEndpointPolynomial A))
  let P : ℂ[X] := (X^2+1)*(hillComplexDivisorPolynomial A+1)
  obtain ⟨Q,hQ,hbQ⟩ := hill_periodic_potential_bound q L hL.ne' hq.continuous hp
  let E := -Q-1
  let F := hillPeriodicFrame q E L hL.ne' hq.continuous hp
  have hg := hill_l2_gap_below_bound F hq.continuous hp hL (fun t => (le_abs_self _).trans (hbQ t))
    (show E+Q≤ -1 by dsimp [E]; linarith)
  obtain ⟨B,hB⟩ := (hill_complex_real_resolvent_iff hq.continuous E).mpr
    ((hill_real_resolvent_iff_gap F hq.continuous hp hL).mpr hg)
  have hroot (z : ℂ) (hz : P.eval z=0) : HillComplexResolvent hq.continuous z := by
    apply hill_joint_density_complex_roots_resolvent hL hq.continuous hp hb A hA z
    simpa [P,hill_complex_divisor_polynomial_eval] using hz
  have hP : P≠0 := by
    intro hzero
    have hh := hill_joint_density_polynomial_lower hL hq.continuous hp hb A hA (hb (show (0:ℝ)∈Ici 0 from le_rfl))
    rw [hill_joint_density_polynomial_eval] at hh
    have hz := congrArg (Polynomial.eval (0:ℂ)) hzero
    have hz' : (hillComplexDivisorPolynomial A).eval (0:ℂ)+1=0 := by
      simpa [P] using hz
    rw [show (0:ℂ) = ((0:ℝ):ℂ) by norm_num, hill_complex_divisor_polynomial_real] at hz'
    have hr := congrArg Complex.re hz'
    simp at hr
    norm_num at hh
    linarith
  have hd := hill_polynomial_range_dense_of_shift_powers (G:=hillComplexL2Graph hq.continuous)
    (a:=(E:ℂ)) (B:=B) (show HillGraphInverse (hillComplexL2Graph hq.continuous) (E:ℂ) B from hB)
    D S (hill_test_complex_actual_graph hq)
    (hill_graph_shift_power_range_complex F (hill_bounded_jets_periodic hq hp hL) hp hL hg)
    P hP hroot
  have hr : aeval S (hillComplexDivisorPolynomial A)=R := by
    rw [← hill_endpoint_polynomial_complex_map]
    exact hill_test_polynomial_aeval q hq (hillEndpointPolynomial A)
  have he (x : D) : aeval S P x=S (S (R x+x))+(R x+x) := by
    have heval : aeval S P = (S^2+1)*(R+1) := by
      simp only [P,map_mul,map_add,map_pow,aeval_X,map_one,hr]
    rw [heval,pow_two]
    rfl
  simpa only [he] using hd

/-- Unconditional SAP Lax closure: the test core, commutator, symmetry and
polynomial range are constructed from the original continuous periodic
potential and its positive spectral halfline. -/
theorem hill_sap_actual_lax_operator_closure {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hb : Ici (0:ℝ) ⊆ hillRealSpectrum hq) :
    ∃ (A : Finset ℝ) (m : ℕ) (P : ℝ → ℝ[X]) (hqs : HillSmooth q)
      (hf : ∀ j, HillSmooth (fun t => (P t).coeff j)),
      (∀ E, E∈A ↔ HillSimpleEdge hL hq hp E) ∧ A.card=2*m+1 ∧
      (∀ t, (P t).Monic ∧ (P t).natDegree=m) ∧
      let D := hillTestComplexCore
      let T := hillTestHermitianLax (hillTestLaxEnd m q P hqs hf)
      let R := hillTestComplexify (hillTestPolyEnd q hqs (hillEndpointPolynomial A))
      let K := hillSAPClosedCoreGraph D T
      (∀ x : D, T (T x)=R x) ∧
      K.adjoint=K ∧ K.toLinearPMap.graph=K ∧ HillStrongGraphCommutes (hillComplexL2Graph hq) K := by
  obtain ⟨A,m,P,G,J,K,dq,hA,hcard,hper,hm,hqd,hd,h1,h2,h3,hi,htr,hs⟩ :=
    hill_gapless_periodic_stationary_data hL hq hp hb
  have hP : ∀ t, (P t).natDegree ≤ m := fun t => (hm t).2.le
  have hG : ∀ t, (G t).natDegree ≤ m := fun t => (hd t).1
  have hJ : ∀ t, (J t).natDegree ≤ m := fun t => (hd t).2.1
  have hK : ∀ t, (K t).natDegree ≤ m := fun t => (hd t).2.2
  obtain ⟨hqS,_,hpS,_,_,_⟩ := hill_stationary_smooth_all P G J K (hillEndpointPolynomial A)
    hP hG hqd h1 h2 h3 htr hs
  have hf := hill_smooth_polynomial_coeff P hP hpS
  have hc := hill_lax_commutation_all_degrees P G J K hqS hf (fun t => (hm t).1)
    (fun t => (hm t).2) hG hJ hK hqd h1 h2 h3 hs
  let D := hillTestComplexCore
  let S := hillTestComplexify (hillTestHillEnd q hqS)
  let T := hillTestHermitianLax (hillTestLaxEnd m q P hqS hf)
  let R := hillTestComplexify (hillTestPolyEnd q hqS (hillEndpointPolynomial A))
  have hsym := hill_test_hermitian_lax_symmetry (hillTestLaxEnd m q P hqS hf)
    (fun u v hu hv => hill_stationary_actual_lax_real_skew P G J K hqS hf hm hG hJ hK hqd h1 h2 h3 hs hu.1 hv.1 hu.2)
  have hcomm : ∀ x : D, S (T x)=T (S x) :=
    hill_test_hermitian_lax_commute (hillTestHillEnd q hqS) (hillTestLaxEnd m q P hqS hf)
      (fun u hu => hc u hu.1)
  have hsq : ∀ x : D, T (T x)=R x :=
    hill_test_hermitian_lax_square (hillTestLaxEnd m q P hqS hf) (hillTestPolyEnd q hqS (hillEndpointPolynomial A))
      (fun u hu => hill_lax_square_all_degrees P G J (hillEndpointPolynomial A) hqS hu.1 hf hP hG hJ h1 h2 hi hc)
  have hclose := hill_actual_lax_polynomial_core_closure hL hq hp D S T R hill_test_complex_core_dense
    (hill_test_complex_actual_graph hqS) hsym hcomm hsq (hill_actual_joint_polynomial_range hL hqS hp hb A hA)
  exact ⟨A,m,P,hqS,hf,hA,hcard,hm,hsq,hclose⟩

end SAP

#print axioms SAP.hill_graph_cut_test
#print axioms SAP.hill_graph_cut_rescale
#print axioms SAP.hill_graph_cut_deriv_scale
#print axioms SAP.hill_graph_cut_uniform
#print axioms SAP.hill_graph_cut_local_one
#print axioms SAP.hill_graph_cut_jet_limit
#print axioms SAP.hill_graph_cut_product_test
#print axioms SAP.hill_l2_dominated_zero
#print axioms SAP.hill_graph_cut_product_term
#print axioms SAP.hill_graph_cut_all_jets
#print axioms SAP.hill_graph_shift_iterate_continuous
#print axioms SAP.hill_graph_shift_iterate_regular
#print axioms SAP.hill_graph_shift_iterate_actual
#print axioms SAP.hill_graph_shift_iterate_approximation
#print axioms SAP.hill_graph_cut_mem_closure
#print axioms SAP.hill_graph_shift_jet_range
#print axioms SAP.hill_dense_iterate_closure
#print axioms SAP.hill_graph_shift_power_test
#print axioms SAP.hill_graph_shift_power_range_real
#print axioms SAP.hill_test_real_shift_complexify
#print axioms SAP.hill_test_shift_power_complexify
#print axioms SAP.hill_graph_shift_power_range_complex
#print axioms SAP.hill_resolvent_factor_surjective
#print axioms SAP.hill_resolvent_factor_core
#print axioms SAP.hill_core_shift_aeval
#print axioms SAP.hill_polynomial_core_shift_commute
#print axioms SAP.hill_polynomial_resolvent_factorization
#print axioms SAP.hill_polynomial_range_dense_of_shift_powers
#print axioms SAP.hill_test_power_complexify
#print axioms SAP.hill_test_polynomial_aeval
#print axioms SAP.hill_endpoint_polynomial_complex_map
#print axioms SAP.hill_actual_joint_polynomial_range
#print axioms SAP.hill_sap_actual_lax_operator_closure

namespace SAP
section JointResolventCalculus
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- A bounded map commutes with the graph, including its domain. -/
def HillGraphPreserver (G : Submodule ℂ (H × H)) (M : H →L[ℂ] H) : Prop :=
  ∀ p∈G, (M p.1,M p.2)∈G

theorem hill_graph_preserver_id (G : Submodule ℂ (H × H)) :
    HillGraphPreserver G (ContinuousLinearMap.id ℂ H) := by
  intro p hp
  exact hp

theorem hill_graph_preserver_add {G : Submodule ℂ (H × H)} {M N : H →L[ℂ] H}
    (hM : HillGraphPreserver G M) (hN : HillGraphPreserver G N) :
    HillGraphPreserver G (M+N) := by
  intro p hp
  exact G.add_mem (hM p hp) (hN p hp)

theorem hill_graph_preserver_smul {G : Submodule ℂ (H × H)} {M : H →L[ℂ] H}
    (hM : HillGraphPreserver G M) (c : ℂ) : HillGraphPreserver G (c • M) := by
  intro p hp
  exact G.smul_mem c (hM p hp)

theorem hill_graph_preserver_comp {G : Submodule ℂ (H × H)} {M N : H →L[ℂ] H}
    (hM : HillGraphPreserver G M) (hN : HillGraphPreserver G N) :
    HillGraphPreserver G (M.comp N) := by
  intro p hp
  exact hM _ (hN p hp)

theorem hill_strong_graph_resolvents_commute {G K : Submodule ℂ (H × H)} {z w : ℂ}
    {M N : H →L[ℂ] H} (h : HillStrongGraphCommutes G K)
    (hz : z.im≠0) (hw : w.im≠0) (hM : HillGraphInverse G z M)
    (hN : HillGraphInverse K w N) : ∀ f, M (N f)=N (M f) := by
  obtain ⟨B,C,hB,hC,hc⟩ := h z w hz hw
  rw [hill_graph_inverse_unique hM hB,hill_graph_inverse_unique hN hC]
  exact hc

/-- Finite joint resolvent expressions, with arbitrary complex coefficients. -/
inductive HillJointExpr (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] where
  | one : HillJointExpr H
  | atom : (H →L[ℂ] H) → HillJointExpr H
  | add : HillJointExpr H → HillJointExpr H → HillJointExpr H
  | scale : ℂ → HillJointExpr H → HillJointExpr H
  | mul : HillJointExpr H → HillJointExpr H → HillJointExpr H

noncomputable def HillJointExpr.eval : HillJointExpr H → (H →L[ℂ] H)
  | .one => ContinuousLinearMap.id ℂ H
  | .atom B => B
  | .add a b => a.eval+b.eval
  | .scale c a => c • a.eval
  | .mul a b => a.eval.comp b.eval

def HillJointExpr.AllAtoms (F : (H →L[ℂ] H) → Prop) : HillJointExpr H → Prop
  | .one => True
  | .atom B => F B
  | .add a b => a.AllAtoms F ∧ b.AllAtoms F
  | .scale _ a => a.AllAtoms F
  | .mul a b => a.AllAtoms F ∧ b.AllAtoms F

theorem hill_joint_expr_preserves_graph (G : Submodule ℂ (H × H))
    (e : HillJointExpr H) (he : e.AllAtoms (HillGraphPreserver G)) :
    HillGraphPreserver G e.eval := by
  induction e with
  | one => exact hill_graph_preserver_id G
  | atom B => exact he
  | add a b ha hb => exact hill_graph_preserver_add (ha he.1) (hb he.2)
  | scale c a ha => exact hill_graph_preserver_smul (ha he) c
  | mul a b ha hb => exact hill_graph_preserver_comp (ha he.1) (hb he.2)

def HillJointAtom (G K : Submodule ℂ (H × H)) (B : H →L[ℂ] H) : Prop :=
  ∃ z : ℂ, z.im≠0 ∧ (HillGraphInverse G z B ∨ HillGraphInverse K z B)

theorem hill_joint_atom_preserves (G K : Submodule ℂ (H × H))
    (h : HillStrongGraphCommutes G K) (B : H →L[ℂ] H) (hb : HillJointAtom G K B) :
    HillGraphPreserver G B ∧ HillGraphPreserver K B := by
  obtain ⟨z,hz,hzB⟩ := hb
  obtain ⟨M,N,hM,hN,_⟩ := h z z hz hz
  rcases hzB with hB | hB
  · exact ⟨(hill_graph_preservation_iff_resolvent hB B).mpr (fun _ => rfl),
      (hill_graph_preservation_iff_resolvent hN B).mpr
        (hill_strong_graph_resolvents_commute h hz hz hB hN)⟩
  · exact ⟨(hill_graph_preservation_iff_resolvent hM B).mpr
        (fun f => (hill_strong_graph_resolvents_commute h hz hz hM hB f).symm),
      (hill_graph_preservation_iff_resolvent hB B).mpr (fun _ => rfl)⟩

theorem hill_joint_expr_allAtoms_mono (e : HillJointExpr H)
    {F J : (H →L[ℂ] H) → Prop} (h : ∀ B, F B → J B)
    (he : e.AllAtoms F) : e.AllAtoms J := by
  induction e with
  | one => trivial
  | atom B => exact h B he
  | add a b ha hb => exact ⟨ha he.1,hb he.2⟩
  | scale c a ha => exact ha he
  | mul a b ha hb => exact ⟨ha he.1,hb he.2⟩

theorem hill_joint_expr_preserves_both (G K : Submodule ℂ (H × H))
    (h : HillStrongGraphCommutes G K) (e : HillJointExpr H)
    (he : e.AllAtoms (HillJointAtom G K)) :
    HillGraphPreserver G e.eval ∧ HillGraphPreserver K e.eval := by
  exact ⟨hill_joint_expr_preserves_graph G e (hill_joint_expr_allAtoms_mono e
      (fun B hB => (hill_joint_atom_preserves G K h B hB).1) he),
    hill_joint_expr_preserves_graph K e (hill_joint_expr_allAtoms_mono e
      (fun B hB => (hill_joint_atom_preserves G K h B hB).2) he)⟩

theorem hill_joint_expr_commutes_with (M : H →L[ℂ] H) (e : HillJointExpr H)
    (he : e.AllAtoms (fun B => ∀ f, M (B f)=B (M f))) :
    ∀ f, M (e.eval f)=e.eval (M f) := by
  induction e with
  | one => intro f; rfl
  | atom B => exact he
  | add a b ha hb =>
    intro f
    change M (a.eval f+b.eval f)=a.eval (M f)+b.eval (M f)
    rw [map_add,ha he.1,hb he.2]
  | scale c a ha =>
    intro f
    change M (c • a.eval f)=c • a.eval (M f)
    rw [map_smul,ha he]
  | mul a b ha hb =>
    intro f
    change M (a.eval (b.eval f))=a.eval (b.eval (M f))
    rw [ha he.1,hb he.2]

theorem hill_joint_expr_commutative (G K : Submodule ℂ (H × H))
    (h : HillStrongGraphCommutes G K) (a b : HillJointExpr H)
    (ha : a.AllAtoms (HillJointAtom G K)) (hb : b.AllAtoms (HillJointAtom G K)) :
    ∀ f, a.eval (b.eval f)=b.eval (a.eval f) := by
  obtain ⟨hG,hK⟩ := hill_joint_expr_preserves_both G K h a ha
  apply hill_joint_expr_commutes_with a.eval b
  apply hill_joint_expr_allAtoms_mono b (F:=HillJointAtom G K) _ hb
  intro B hB
  obtain ⟨z,_,hz⟩ := hB
  rcases hz with hz | hz
  · exact (hill_graph_preservation_iff_resolvent hz a.eval).mp hG
  · exact (hill_graph_preservation_iff_resolvent hz a.eval).mp hK

/-- Exact graph of the square, without replacing an unbounded operator
by a total map on the Hilbert space. -/
def HillSquareGraphSet (K : Submodule ℂ (H × H)) : Set (H × H) :=
  {p | ∃ v : H, (p.1,v)∈K ∧ (v,p.2)∈K}

theorem hill_square_graph_resolvent_iff {K : Submodule ℂ (H × H)}
    {B C : H →L[ℂ] H} (hB : HillGraphInverse K Complex.I B)
    (hC : HillGraphInverse K (-Complex.I) C) (x y : H) :
    (x,y)∈HillSquareGraphSet K ↔ B (C (y+x))=x := by
  constructor
  · rintro ⟨v,hv,hy⟩
    have hminus := K.add_mem hy (K.smul_mem (-Complex.I) hv)
    change (v+(-Complex.I) • x,y+(-Complex.I) • v)∈K at hminus
    have hc' := hC.2 _ hminus
    change C (y+(-Complex.I) • v-(-Complex.I) • (v+(-Complex.I) • x))=v+(-Complex.I) • x at hc'
    have he : y+(-Complex.I) • v-(-Complex.I) • (v+(-Complex.I) • x)=y+x := by
      rw [smul_add,smul_smul,neg_mul_neg,Complex.I_mul_I,neg_one_smul]
      abel
    rw [he] at hc'
    rw [hc']
    have hb := hB.2 _ hv
    change B (v-Complex.I • x)=x at hb
    simpa only [neg_smul,sub_eq_add_neg] using hb
  · intro h
    let f := y+x
    let v := C f+Complex.I • x
    have hb := hB.1 (C f)
    change B (C f)=x at h
    rw [h] at hb
    have hv : (x,v)∈K := hb
    refine ⟨v,hv,?_⟩
    have hh := K.add_mem (hC.1 f) (K.smul_mem Complex.I hv)
    change (C f+Complex.I • x,f+(-Complex.I) • C f+Complex.I • v)∈K at hh
    have he : f+(-Complex.I) • C f+Complex.I • v=y := by
      dsimp [v,f]
      rw [smul_add,smul_smul,Complex.I_mul_I,neg_one_smul,neg_smul]
      abel
    rw [he] at hh
    exact hh

theorem hill_square_graph_closed {K : Submodule ℂ (H × H)}
    {B C : H →L[ℂ] H} (hB : HillGraphInverse K Complex.I B)
    (hC : HillGraphInverse K (-Complex.I) C) : IsClosed (HillSquareGraphSet K) := by
  have he : HillSquareGraphSet K = {p | B (C (p.2+p.1))=p.1} := by
    ext p
    exact hill_square_graph_resolvent_iff hB hC p.1 p.2
  rw [he]
  exact isClosed_eq (B.continuous.comp (C.continuous.comp (continuous_snd.add continuous_fst))) continuous_fst

end JointResolventCalculus

section SquareClosure
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/- The closure of the core polynomial is the full square graph, if the
shifted polynomial has dense range. Equality includes both domains. -/
omit [CompleteSpace H] in
theorem hill_square_graph_core_closure (D : Submodule ℂ H) (T R : D →ₗ[ℂ] D)
    (hsq : ∀ x : D, T (T x)=R x)
    (hd : Dense (Set.range (fun x : D => ((R x+x:D):H))))
    {B C : H →L[ℂ] H}
    (hB : HillGraphInverse (hillSAPClosedCoreGraph D T) Complex.I B)
    (hC : HillGraphInverse (hillSAPClosedCoreGraph D T) (-Complex.I) C) :
    (↑(hillSAPClosedCoreGraph D R) : Set (H × H)) =
      HillSquareGraphSet (hillSAPClosedCoreGraph D T) := by
  let K := hillSAPClosedCoreGraph D T
  have hcore (x : D) : ((x:H),(R x:H))∈HillSquareGraphSet K := by
    refine ⟨(T x:H),hill_closed_core_graph_mem D T x,?_⟩
    rw [← hsq x]
    exact hill_closed_core_graph_mem D T (T x)
  apply Set.Subset.antisymm
  · apply closure_minimal _ (hill_square_graph_closed hB hC)
    rintro p ⟨x,rfl⟩
    exact hcore x
  · intro p hp
    let F : H → H × H := fun f => (B (C f),f-B (C f))
    have hF : Continuous F := (B.continuous.comp C.continuous).prodMk
      (continuous_id.sub (B.continuous.comp C.continuous))
    have hc : IsClosed (F ⁻¹' (↑(hillSAPClosedCoreGraph D R) : Set (H × H))) :=
      (hill_closed_core_graph_closed D R).preimage hF
    have hsub : Set.range (fun x : D => ((R x+x:D):H)) ⊆
        F ⁻¹' (↑(hillSAPClosedCoreGraph D R) : Set (H × H)) := by
      rintro _ ⟨x,rfl⟩
      have hx := (hill_square_graph_resolvent_iff hB hC (x:H) (R x:H)).mp (hcore x)
      change B (C ((R x:H)+(x:H)))=(x:H) at hx
      change (B (C ((R x:H)+(x:H))), (R x:H)+(x:H)-B (C ((R x:H)+(x:H))))∈hillSAPClosedCoreGraph D R
      rw [hx,add_sub_cancel_right]
      exact hill_closed_core_graph_mem D R x
    have hh := closure_minimal hsub hc (hd (p.2+p.1))
    have he := (hill_square_graph_resolvent_iff hB hC p.1 p.2).mp hp
    change (B (C (p.2+p.1)),p.2+p.1-B (C (p.2+p.1)))∈hillSAPClosedCoreGraph D R at hh
    rw [he,add_sub_cancel_right] at hh
    exact hh

end SquareClosure
end SAP

namespace SAP
open Polynomial

set_option maxHeartbeats 2000000 in
theorem hill_actual_endpoint_shift_range_dense {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : HillSmooth q) (hp : Function.Periodic q L)
    (hb : Ici (0:ℝ) ⊆ hillRealSpectrum hq.continuous) (A : Finset ℝ)
    (hA : ∀ e, e∈A ↔ HillSimpleEdge hL hq.continuous hp e) :
    let D := hillTestComplexCore
    let R := hillTestComplexify (hillTestPolyEnd q hq (hillEndpointPolynomial A))
    Dense (Set.range (fun x : D => ((R x+x:D):HillComplexL2))) := by
  let D := hillTestComplexCore
  let S := hillTestComplexify (hillTestHillEnd q hq)
  let R := hillTestComplexify (hillTestPolyEnd q hq (hillEndpointPolynomial A))
  have hR : aeval S (hillComplexDivisorPolynomial A)=R := by
    rw [← hill_endpoint_polynomial_complex_map]
    exact hill_test_polynomial_aeval q hq (hillEndpointPolynomial A)
  have hc : (S^2+1)*(R+1)=(R+1)*(S^2+1) := by
    have he := congrArg (aeval S : ℂ[X] →ₐ[ℂ] Module.End ℂ D)
      (mul_comm (X^2+1 : ℂ[X]) (hillComplexDivisorPolynomial A+1))
    simpa only [map_mul,map_add,map_pow,map_one,aeval_X,hR] using he
  apply (hill_actual_joint_polynomial_range hL hq hp hb A hA).mono
  rintro _ ⟨x,rfl⟩
  refine ⟨S (S x)+x,?_⟩
  have he := congrArg (fun F : Module.End ℂ D => F x) hc.symm
  rw [pow_two] at he
  exact congrArg (fun a : D => (a:HillComplexL2)) he

set_option maxHeartbeats 2000000 in
/-- The actual SAP polynomial closure and Lax square coincide as graphs.
The existential data are the same stationary data as in S288. -/
theorem hill_sap_actual_square_graph {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hb : Ici (0:ℝ) ⊆ hillRealSpectrum hq) :
    ∃ (A : Finset ℝ) (m : ℕ) (P : ℝ → ℝ[X]) (hqs : HillSmooth q)
      (hf : ∀ j, HillSmooth (fun t => (P t).coeff j)),
      (∀ E, E∈A ↔ HillSimpleEdge hL hq hp E) ∧ A.card=2*m+1 ∧
      (∀ t, (P t).Monic ∧ (P t).natDegree=m) ∧
      let D := hillTestComplexCore
      let T := hillTestHermitianLax (hillTestLaxEnd m q P hqs hf)
      let R := hillTestComplexify (hillTestPolyEnd q hqs (hillEndpointPolynomial A))
      let K := hillSAPClosedCoreGraph D T
      K.adjoint=K ∧ K.toLinearPMap.graph=K ∧
      HillStrongGraphCommutes (hillComplexL2Graph hq) K ∧
      (↑(hillSAPClosedCoreGraph D R) : Set (HillComplexL2 × HillComplexL2))=HillSquareGraphSet K := by
  obtain ⟨A,m,P,hqs,hf,hA,hcard,hm,hsq,hself,hgraph,hstrong⟩ :=
    hill_sap_actual_lax_operator_closure hL hq hp hb
  let D := hillTestComplexCore
  let T := hillTestHermitianLax (hillTestLaxEnd m q P hqs hf)
  let R := hillTestComplexify (hillTestPolyEnd q hqs (hillEndpointPolynomial A))
  let K := hillSAPClosedCoreGraph D T
  obtain ⟨_,B,_,hB,_⟩ := hstrong Complex.I Complex.I (by simp) (by simp)
  obtain ⟨_,C,_,hC,_⟩ := hstrong Complex.I (-Complex.I) (by simp) (by simp)
  have hd := hill_actual_endpoint_shift_range_dense hL hqs hp hb A hA
  have he := hill_square_graph_core_closure D T R hsq hd hB hC
  exact ⟨A,m,P,hqs,hf,hA,hcard,hm,hself,hgraph,hstrong,he⟩

end SAP

#print axioms SAP.hill_graph_preserver_id
#print axioms SAP.hill_graph_preserver_add
#print axioms SAP.hill_graph_preserver_smul
#print axioms SAP.hill_graph_preserver_comp
#print axioms SAP.hill_strong_graph_resolvents_commute
#print axioms SAP.hill_joint_expr_preserves_graph
#print axioms SAP.hill_joint_atom_preserves
#print axioms SAP.hill_joint_expr_allAtoms_mono
#print axioms SAP.hill_joint_expr_preserves_both
#print axioms SAP.hill_joint_expr_commutes_with
#print axioms SAP.hill_joint_expr_commutative
#print axioms SAP.hill_square_graph_resolvent_iff
#print axioms SAP.hill_square_graph_closed
#print axioms SAP.hill_square_graph_core_closure
#print axioms SAP.hill_actual_endpoint_shift_range_dense
#print axioms SAP.hill_sap_actual_square_graph

namespace SAP
section JointStrongCalculus
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Sequential strong operator limits, with bounded limit operator. -/
def HillStrongLimit (F : ℕ → H →L[ℂ] H) (B : H →L[ℂ] H) : Prop :=
  ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (B x))

theorem hill_strong_limit_commutes (F : ℕ → H →L[ℂ] H) (B M : H →L[ℂ] H)
    (h : HillStrongLimit F B) (hc : ∀ n x, M (F n x)=F n (M x)) :
    ∀ x, M (B x)=B (M x) := by
  intro x
  have h1 : Tendsto (fun n => M (F n x)) atTop (𝓝 (M (B x))) :=
    M.continuous.continuousAt.tendsto.comp (h x)
  have h2 : Tendsto (fun n => M (F n x)) atTop (𝓝 (B (M x))) :=
    (h (M x)).congr' (Filter.Eventually.of_forall (fun n => (hc n x).symm))
  exact tendsto_nhds_unique h1 h2

theorem hill_strong_limit_preserves_graph {G : Submodule ℂ (H × H)}
    {z : ℂ} {M : H →L[ℂ] H} (hM : HillGraphInverse G z M)
    (F : ℕ → H →L[ℂ] H) (B : H →L[ℂ] H) (h : HillStrongLimit F B)
    (hf : ∀ n, HillGraphPreserver G (F n)) : HillGraphPreserver G B := by
  apply (hill_graph_preservation_iff_resolvent hM B).mpr
  intro x
  exact (hill_strong_limit_commutes F B M h
    (fun n y => ((hill_graph_preservation_iff_resolvent hM (F n)).mp (hf n) y).symm) x).symm

theorem hill_strong_limits_commute (F J : ℕ → H →L[ℂ] H) (B C : H →L[ℂ] H)
    (hB : HillStrongLimit F B) (hC : HillStrongLimit J C)
    (hc : ∀ n m x, F n (J m x)=J m (F n x)) : ∀ x, B (C x)=C (B x) := by
  have h₁ (m : ℕ) : ∀ x, J m (B x)=B (J m x) :=
    hill_strong_limit_commutes F B (J m) hB (fun n x => (hc n m x).symm)
  exact hill_strong_limit_commutes J C B hC (fun m x => (h₁ m x).symm)

def HillJointSequential (G K : Submodule ℂ (H × H)) (B : H →L[ℂ] H) : Prop :=
  ∃ e : ℕ → HillJointExpr H, (∀ n, (e n).AllAtoms (HillJointAtom G K)) ∧
    HillStrongLimit (fun n => (e n).eval) B

theorem hill_joint_sequential_commute (G K : Submodule ℂ (H × H))
    (h : HillStrongGraphCommutes G K) (B C : H →L[ℂ] H)
    (hB : HillJointSequential G K B) (hC : HillJointSequential G K C) :
    ∀ x, B (C x)=C (B x) := by
  obtain ⟨e,he,hbe⟩ := hB
  obtain ⟨f,hf,hcf⟩ := hC
  exact hill_strong_limits_commute _ _ B C hbe hcf
    (fun n m => hill_joint_expr_commutative G K h (e n) (f m) (he n) (hf m))

theorem hill_joint_sequential_preserves (G K : Submodule ℂ (H × H))
    (h : HillStrongGraphCommutes G K) (B : H →L[ℂ] H)
    (hB : HillJointSequential G K B) : HillGraphPreserver G B ∧ HillGraphPreserver K B := by
  obtain ⟨e,he,hbe⟩ := hB
  obtain ⟨M,N,hM,hN,_⟩ := h Complex.I Complex.I (by simp) (by simp)
  exact ⟨hill_strong_limit_preserves_graph hM _ B hbe
      (fun n => (hill_joint_expr_preserves_both G K h (e n) (he n)).1),
    hill_strong_limit_preserves_graph hN _ B hbe
      (fun n => (hill_joint_expr_preserves_both G K h (e n) (he n)).2)⟩

/-- Rectangle construction from two marginal spectral projection families.
The marginal spectral measures and their strong approximation are not assumed
 to have been constructed by this definition. -/
def HillRectangleProjection (E F : Set ℝ → H →L[ℂ] H) (s t : Set ℝ) : H →L[ℂ] H :=
  (E s).comp (F t)

def HillProjectionFamily (E : Set ℝ → H →L[ℂ] H) : Prop :=
  E ∅ = 0 ∧ E univ = ContinuousLinearMap.id ℂ H ∧
  (∀ s t x, E s (E t x)=E (s∩t) x) ∧
  (∀ s t, Disjoint s t → E (s∪t)=E s+E t)

theorem hill_rectangle_intersection (E F : Set ℝ → H →L[ℂ] H)
    (hE : HillProjectionFamily E) (hF : HillProjectionFamily F)
    (hc : ∀ s t x, E s (F t x)=F t (E s x)) (s t u v : Set ℝ) (x : H) :
    HillRectangleProjection E F s t (HillRectangleProjection E F u v x) =
      HillRectangleProjection E F (s∩u) (t∩v) x := by
  change E s (F t (E u (F v x)))=E (s∩u) (F (t∩v) x)
  rw [← hc u t (F v x),hE.2.2.1,hF.2.2.1]

theorem hill_rectangle_idempotent (E F : Set ℝ → H →L[ℂ] H)
    (hE : HillProjectionFamily E) (hF : HillProjectionFamily F)
    (hc : ∀ s t x, E s (F t x)=F t (E s x)) (s t : Set ℝ) (x : H) :
    HillRectangleProjection E F s t (HillRectangleProjection E F s t x)=
      HillRectangleProjection E F s t x := by
  simpa only [inter_self] using hill_rectangle_intersection E F hE hF hc s t s t x

theorem hill_rectangle_univ (E F : Set ℝ → H →L[ℂ] H)
    (hE : HillProjectionFamily E) (hF : HillProjectionFamily F) :
    HillRectangleProjection E F univ univ=ContinuousLinearMap.id ℂ H := by
  ext x
  change E univ (F univ x)=x
  rw [hE.2.1,hF.2.1]
  rfl

theorem hill_rectangle_empty_left (E F : Set ℝ → H →L[ℂ] H)
    (hE : HillProjectionFamily E) (t : Set ℝ) : HillRectangleProjection E F ∅ t=0 := by
  ext x
  change E ∅ (F t x)=0
  rw [hE.1]
  rfl

theorem hill_rectangle_empty_right (E F : Set ℝ → H →L[ℂ] H)
    (hF : HillProjectionFamily F) (s : Set ℝ) : HillRectangleProjection E F s ∅=0 := by
  ext x
  change E s (F ∅ x)=0
  rw [hF.1]
  exact map_zero _

theorem hill_rectangle_add_left (E F : Set ℝ → H →L[ℂ] H)
    (hE : HillProjectionFamily E) {s u : Set ℝ} (hd : Disjoint s u) (t : Set ℝ) :
    HillRectangleProjection E F (s∪u) t =
      HillRectangleProjection E F s t+HillRectangleProjection E F u t := by
  ext x
  change E (s∪u) (F t x)=E s (F t x)+E u (F t x)
  rw [hE.2.2.2 s u hd]
  rfl

theorem hill_rectangle_add_right (E F : Set ℝ → H →L[ℂ] H)
    (hF : HillProjectionFamily F) {t v : Set ℝ} (hd : Disjoint t v) (s : Set ℝ) :
    HillRectangleProjection E F s (t∪v) =
      HillRectangleProjection E F s t+HillRectangleProjection E F s v := by
  ext x
  change E s (F (t∪v) x)=E s (F t x)+E s (F v x)
  rw [hF.2.2.2 t v hd]
  exact map_add _ _ _

theorem hill_rectangle_marginals_commute (G K : Submodule ℂ (H × H))
    (h : HillStrongGraphCommutes G K) (E F : Set ℝ → H →L[ℂ] H)
    (hE : ∀ s, HillJointSequential G K (E s)) (hF : ∀ t, HillJointSequential G K (F t)) :
    ∀ s t x, E s (F t x)=F t (E s x) := by
  intro s t
  exact hill_joint_sequential_commute G K h _ _ (hE s) (hF t)

/-- Strong countable additivity in each rectangle coordinate, provided the
 marginal family has strong countable additivity. -/
def HillProjectionCountable (E : Set ℝ → H →L[ℂ] H) : Prop :=
  ∀ s : ℕ → Set ℝ, Pairwise (fun n m => Disjoint (s n) (s m)) → ∀ x,
    Tendsto (fun n => ∑ j ∈ Finset.range n, E (s j) x) atTop (𝓝 (E (⋃ j, s j) x))

theorem hill_rectangle_countable_left (E F : Set ℝ → H →L[ℂ] H)
    (hE : HillProjectionCountable E) (s : ℕ → Set ℝ)
    (hd : Pairwise (fun n m => Disjoint (s n) (s m))) (t : Set ℝ) (x : H) :
    Tendsto (fun n => ∑ j ∈ Finset.range n, HillRectangleProjection E F (s j) t x)
      atTop (𝓝 (HillRectangleProjection E F (⋃ j, s j) t x)) := by
  exact hE s hd (F t x)

theorem hill_rectangle_countable_right (E F : Set ℝ → H →L[ℂ] H)
    (hF : HillProjectionCountable F) (t : ℕ → Set ℝ)
    (hd : Pairwise (fun n m => Disjoint (t n) (t m))) (s : Set ℝ) (x : H) :
    Tendsto (fun n => ∑ j ∈ Finset.range n, HillRectangleProjection E F s (t j) x)
      atTop (𝓝 (HillRectangleProjection E F s (⋃ j, t j) x)) := by
  have ht : Tendsto (fun n => E s (∑ j ∈ Finset.range n, F (t j) x)) atTop
      (𝓝 (E s (F (⋃ j, t j) x))) :=
    (E s).continuous.continuousAt.tendsto.comp (hF t hd x)
  simpa only [map_sum,HillRectangleProjection,ContinuousLinearMap.comp_apply] using ht

end JointStrongCalculus
end SAP

#print axioms SAP.hill_strong_limit_commutes
#print axioms SAP.hill_strong_limit_preserves_graph
#print axioms SAP.hill_strong_limits_commute
#print axioms SAP.hill_joint_sequential_commute
#print axioms SAP.hill_joint_sequential_preserves
#print axioms SAP.hill_rectangle_intersection
#print axioms SAP.hill_rectangle_idempotent
#print axioms SAP.hill_rectangle_univ
#print axioms SAP.hill_rectangle_empty_left
#print axioms SAP.hill_rectangle_empty_right
#print axioms SAP.hill_rectangle_add_left
#print axioms SAP.hill_rectangle_add_right
#print axioms SAP.hill_rectangle_marginals_commute
#print axioms SAP.hill_rectangle_countable_left
#print axioms SAP.hill_rectangle_countable_right

namespace SAP
section BorelProjectionConstruction

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)

/-- Actual indicator multipliers on a complex L² space, not postulated
projection operators. The construction works for arbitrary measurable sets. -/
noncomputable def hillBorelIndicator (s : Set Ω) (hs : MeasurableSet s) :
    Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν := by
  classical
  let hm (x : Lp ℂ 2 ν) := MemLp.indicator hs.nullMeasurableSet (Lp.memLp x)
  let F : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 ν := {
    toFun := fun x => (hm x).toLp (s.indicator x)
    map_add' := by
      intro x y
      apply Lp.ext
      filter_upwards [(hm (x+y)).coeFn_toLp, (hm x).coeFn_toLp,
        (hm y).coeFn_toLp, Lp.coeFn_add x y,
        Lp.coeFn_add ((hm x).toLp _) ((hm y).toLp _)] with t h1 h2 h3 h4 h5
      rw [h1,h5,Pi.add_apply]
      by_cases ht : t ∈ s
      · simpa [Set.indicator_of_mem ht,h2,h3] using h4
      · rw [h2,h3]
        simp [Set.indicator, ht]
    map_smul' := by
      intro c x
      apply Lp.ext
      filter_upwards [(hm (c • x)).coeFn_toLp,(hm x).coeFn_toLp,
        Lp.coeFn_smul c x,Lp.coeFn_smul c ((hm x).toLp _)] with t h1 h2 h3 h4
      change ((hm (c • x)).toLp _) t = (c • (hm x).toLp _) t
      rw [h1,h4,Pi.smul_apply]
      by_cases ht : t ∈ s
      · simpa [Set.indicator_of_mem ht,h2] using h3
      · rw [h2]
        simp [Set.indicator, ht] }
  refine F.mkContinuous 1 ?_
  intro x
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(hm x).coeFn_toLp] with t ht
  change ‖((hm x).toLp _) t‖ ≤ (1:ℝ)*‖x t‖
  rw [ht,one_mul]
  by_cases h : t ∈ s <;> simp [Set.indicator, h]

theorem hill_borel_indicator_ae (s : Set Ω) (hs : MeasurableSet s) (x : Lp ℂ 2 ν) :
    ∀ᵐ t ∂ν, hillBorelIndicator ν s hs x t = s.indicator x t :=
  (MemLp.indicator hs.nullMeasurableSet (Lp.memLp x)).coeFn_toLp

theorem hill_borel_indicator_empty :
    hillBorelIndicator ν ∅ MeasurableSet.empty = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  change _ = (0 : Lp ℂ 2 ν)
  apply Lp.ext
  filter_upwards [hill_borel_indicator_ae ν ∅ MeasurableSet.empty x,
    Lp.coeFn_zero ℂ 2 ν] with t h1 h2
  rw [h1,h2]
  simp

theorem hill_borel_indicator_univ :
    hillBorelIndicator ν univ MeasurableSet.univ = ContinuousLinearMap.id ℂ (Lp ℂ 2 ν) := by
  apply ContinuousLinearMap.ext
  intro x
  change _ = (x : Lp ℂ 2 ν)
  apply Lp.ext
  filter_upwards [hill_borel_indicator_ae ν univ MeasurableSet.univ x] with t ht
  simpa using ht

theorem hill_borel_indicator_inter (s t : Set Ω) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (x : Lp ℂ 2 ν) :
    hillBorelIndicator ν s hs (hillBorelIndicator ν t ht x) =
      hillBorelIndicator ν (s∩t) (hs.inter ht) x := by
  apply Lp.ext
  filter_upwards [hill_borel_indicator_ae ν s hs (hillBorelIndicator ν t ht x),
    hill_borel_indicator_ae ν t ht x, hill_borel_indicator_ae ν (s∩t) (hs.inter ht) x] with a h1 h2 h3
  rw [h1,h3]
  by_cases hsa : a ∈ s <;> by_cases hta : a ∈ t <;>
    simp [Set.indicator, *]

theorem hill_borel_indicator_idempotent (s : Set Ω) (hs : MeasurableSet s) (x : Lp ℂ 2 ν) :
    hillBorelIndicator ν s hs (hillBorelIndicator ν s hs x) = hillBorelIndicator ν s hs x := by
  simpa using hill_borel_indicator_inter ν s s hs hs x

theorem hill_borel_indicator_symmetric (s : Set Ω) (hs : MeasurableSet s) (x y : Lp ℂ 2 ν) :
    inner ℂ (hillBorelIndicator ν s hs x) y = inner ℂ x (hillBorelIndicator ν s hs y) := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hill_borel_indicator_ae ν s hs x,hill_borel_indicator_ae ν s hs y] with t hx hy
  rw [hx,hy]
  by_cases ht : t ∈ s <;> simp [Set.indicator, ht]

theorem hill_borel_indicator_union (s t : Set Ω) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hd : Disjoint s t) (x : Lp ℂ 2 ν) :
    hillBorelIndicator ν (s∪t) (hs.union ht) x = hillBorelIndicator ν s hs x + hillBorelIndicator ν t ht x := by
  apply Lp.ext
  filter_upwards [hill_borel_indicator_ae ν (s∪t) (hs.union ht) x,
    hill_borel_indicator_ae ν s hs x,hill_borel_indicator_ae ν t ht x,
    Lp.coeFn_add (hillBorelIndicator ν s hs x) (hillBorelIndicator ν t ht x)] with a h1 h2 h3 h4
  rw [h1,h4,Pi.add_apply,h2,h3]
  by_cases hsa : a ∈ s
  · have hta : a ∉ t := fun h => Set.disjoint_left.mp hd hsa h
    simp [Set.indicator, *]
  · by_cases hta : a ∈ t <;> simp [Set.indicator, *]

/-- Projection of the inverse image of a measurable observation. In particular
this constructs both marginals and the joint projection for multiplication models. -/
noncomputable def hillBorelPushProjection {Y : Type*} [MeasurableSpace Y]
    (f : Ω → Y) (hf : Measurable f) (s : Set Y) (hs : MeasurableSet s) :
    Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
  hillBorelIndicator ν (f ⁻¹' s) (hf hs)

theorem hill_borel_push_inter {Y : Type*} [MeasurableSpace Y] (f : Ω → Y) (hf : Measurable f)
    (s t : Set Y) (hs : MeasurableSet s) (ht : MeasurableSet t) (x : Lp ℂ 2 ν) :
    hillBorelPushProjection ν f hf s hs (hillBorelPushProjection ν f hf t ht x) =
      hillBorelPushProjection ν f hf (s∩t) (hs.inter ht) x := by
  exact hill_borel_indicator_inter ν (f ⁻¹' s) (f ⁻¹' t) (hf hs) (hf ht) x

theorem hill_borel_push_rectangle (f g : Ω → ℝ) (hf : Measurable f) (hg : Measurable g)
    (s t : Set ℝ) (hs : MeasurableSet s) (ht : MeasurableSet t) (x : Lp ℂ 2 ν) :
    hillBorelPushProjection ν (fun a => (f a,g a)) (hf.prodMk hg) (s ×ˢ t) (hs.prod ht) x =
      hillBorelPushProjection ν f hf s hs (hillBorelPushProjection ν g hg t ht x) := by
  symm
  exact hill_borel_indicator_inter ν (f ⁻¹' s) (g ⁻¹' t) (hf hs) (hg ht) x

end BorelProjectionConstruction

section BorelUniqueness
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Borel operator family with complement and strong countable union laws.
No existence of this family for a given graph is asserted by the definition. -/
structure HillBorelResolution (Y : Type*) [MeasurableSpace Y] where
  proj : Set Y → H →L[ℂ] H
  empty : proj ∅ = 0
  univ : proj univ = ContinuousLinearMap.id ℂ H
  compl : ∀ s, MeasurableSet s → proj sᶜ = ContinuousLinearMap.id ℂ H - proj s
  inter : ∀ s t, MeasurableSet s → MeasurableSet t → ∀ x, proj s (proj t x)=proj (s∩t) x
  countable : ∀ s : ℕ → Set Y, Pairwise (fun n m => Disjoint (s n) (s m)) →
    (∀ n, MeasurableSet (s n)) → ∀ x,
    Tendsto (fun n => ∑ j ∈ Finset.range n, proj (s j) x) atTop (𝓝 (proj (⋃ j, s j) x))

/-- Uniqueness on the full product Borel sigma algebra, using its actual
rectangle generators rather than equality on rectangles as a definition. -/
theorem hill_borel_rectangle_extension_unique (E F : HillBorelResolution (H := H) (ℝ × ℝ))
    (hr : ∀ s t : Set ℝ, MeasurableSet s → MeasurableSet t → E.proj (s ×ˢ t)=F.proj (s ×ˢ t))
    (u : Set (ℝ × ℝ)) (hu : MeasurableSet u) : E.proj u = F.proj u := by
  classical
  refine MeasurableSpace.induction_on_inter
    (C := fun s _ => E.proj s = F.proj s) generateFrom_prod.symm isPiSystem_prod ?_ ?_ ?_ ?_ u hu
  · rw [E.empty,F.empty]
  · intro v hv
    rcases hv with ⟨s,hs,t,ht,rfl⟩
    exact hr s t hs ht
  · intro v hv he
    rw [E.compl v hv,F.compl v hv,he]
  · intro s hd hs he
    ext x
    have h₁ := E.countable s hd hs x
    have h₂ := F.countable s hd hs x
    have h₃ : (fun n => ∑ j ∈ Finset.range n, E.proj (s j) x) =
        (fun n => ∑ j ∈ Finset.range n, F.proj (s j) x) := by
      funext n
      apply Finset.sum_congr rfl
      intro j _
      rw [he j]
    rw [h₃] at h₁
    exact tendsto_nhds_unique h₁ h₂

end BorelUniqueness
end SAP

#print axioms SAP.hill_borel_indicator_ae
#print axioms SAP.hill_borel_indicator_empty
#print axioms SAP.hill_borel_indicator_univ
#print axioms SAP.hill_borel_indicator_inter
#print axioms SAP.hill_borel_indicator_idempotent
#print axioms SAP.hill_borel_indicator_symmetric
#print axioms SAP.hill_borel_indicator_union
#print axioms SAP.hill_borel_push_inter
#print axioms SAP.hill_borel_push_rectangle
#print axioms SAP.hill_borel_rectangle_extension_unique

namespace SAP
section BorelProjectionCountable
variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)

/-- Square-norm identity for complex L² classes, including arbitrary measures. -/
theorem hill_borel_l2_norm_square (x : Lp ℂ 2 ν) :
    ‖x‖^2 = ∫ t, ‖x t‖^2 ∂ν := by
  have hre : ((↑‖x‖ : ℂ)^2).re = ‖x‖^2 := by
    rw [← Complex.ofReal_pow]
    rfl
  calc
    ‖x‖^2 = (inner ℂ x x).re := by
      rw [inner_self_eq_norm_sq_to_K]
      exact hre.symm
    _ = ∫ t, (inner ℂ (x t) (x t)).re ∂ν := by
      rw [L2.inner_def]
      change RCLike.re (∫ t, inner ℂ (x t) (x t) ∂ν) = _
      rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) x x)]
      rfl
    _ = ∫ t, ‖x t‖^2 ∂ν := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun t => by
        change (inner ℂ (x t) (x t)).re = ‖x t‖^2
        rw [inner_self_eq_norm_sq_to_K]
        change ((↑‖x t‖ : ℂ)^2).re = ‖x t‖^2
        rw [← Complex.ofReal_pow]
        rfl)

/-- Bounded pointwise convergence of characteristic functions in the strong
operator topology. The proof uses dominated convergence for the actual L² norm. -/
theorem hill_borel_indicator_eventual (s : ℕ → Set Ω) (u : Set Ω)
    (hs : ∀ n, MeasurableSet (s n)) (hu : MeasurableSet u)
    (he : ∀ t, ∀ᶠ n in atTop, (t ∈ s n ↔ t ∈ u)) (x : Lp ℂ 2 ν) :
    Tendsto (fun n => hillBorelIndicator ν (s n) (hs n) x) atTop
      (𝓝 (hillBorelIndicator ν u hu x)) := by
  classical
  let d : ℕ → Ω → ℂ := fun n t => (s n).indicator x t - u.indicator x t
  let y : ℕ → Lp ℂ 2 ν := fun n => hillBorelIndicator ν (s n) (hs n) x - hillBorelIndicator ν u hu x
  have hd (n : ℕ) : MemLp (d n) 2 ν :=
    (MemLp.indicator (hs n).nullMeasurableSet (Lp.memLp x)).sub
      (MemLp.indicator hu.nullMeasurableSet (Lp.memLp x))
  have hAE (n : ℕ) : ∀ᵐ t ∂ν, y n t = d n t := by
    filter_upwards [Lp.coeFn_sub (hillBorelIndicator ν (s n) (hs n) x) (hillBorelIndicator ν u hu x),
      hill_borel_indicator_ae ν (s n) (hs n) x,hill_borel_indicator_ae ν u hu x] with t h1 h2 h3
    simp only [y,d,h1,Pi.sub_apply,h2,h3]
  have hdom (n : ℕ) (t : Ω) : ‖d n t‖^2 ≤ ‖x t‖^2 := by
    by_cases hn : t ∈ s n <;> by_cases ht : t ∈ u <;>
      simp [d, Set.indicator, *]
  have hpt (t : Ω) : Tendsto (fun n => ‖d n t‖^2) atTop (𝓝 (0:ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [he t] with n hn
    by_cases ht : t ∈ u
    · have hnt := hn.mpr ht
      simp [d, Set.indicator, *]
    · have hnt : t ∉ s n := fun h => ht (hn.mp h)
      simp [d, Set.indicator, *]
  have hi : Tendsto (fun n => ∫ t, ‖d n t‖^2 ∂ν) atTop (𝓝 (0:ℝ)) := by
    simpa using (tendsto_integral_of_dominated_convergence (μ := ν) (fun t => ‖x t‖^2)
      (fun n => (hd n).aestronglyMeasurable.norm.pow 2)
      ((memLp_two_iff_integrable_sq_norm (Lp.memLp x).aestronglyMeasurable).mp (Lp.memLp x))
      (fun n => Filter.Eventually.of_forall (fun t => by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact hdom n t))
      (Filter.Eventually.of_forall hpt))
  have hy (n : ℕ) : ‖y n‖^2 = ∫ t, ‖d n t‖^2 ∂ν := by
    rw [hill_borel_l2_norm_square ν (y n)]
    apply integral_congr_ae
    filter_upwards [hAE n] with t ht
    rw [ht]
  have hsquare : Tendsto (fun n => ‖y n‖^2) atTop (𝓝 (0:ℝ)) := by
    simpa only [hy] using hi
  have hn := Real.continuous_sqrt.continuousAt.tendsto.comp hsquare
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero,y] using hn

/-- Finite partial unions used in the countable additivity proof. -/
def hillBorelPrefix (s : ℕ → Set Ω) : ℕ → Set Ω
  | 0 => ∅
  | n+1 => hillBorelPrefix s n ∪ s n

omit [MeasurableSpace Ω] in
theorem hill_borel_prefix_mem (s : ℕ → Set Ω) (n : ℕ) (t : Ω) :
    t ∈ hillBorelPrefix s n ↔ ∃ j < n, t ∈ s j := by
  induction n with
  | zero => simp [hillBorelPrefix]
  | succ n ih =>
    rw [hillBorelPrefix,Set.mem_union,ih]
    constructor
    · rintro (⟨j,hj,ht⟩ | ht)
      · exact ⟨j,by omega,ht⟩
      · exact ⟨n,by omega,ht⟩
    · rintro ⟨j,hj,ht⟩
      by_cases h : j=n
      · exact Or.inr (h ▸ ht)
      · exact Or.inl ⟨j,by omega,ht⟩

theorem hill_borel_prefix_measurable (s : ℕ → Set Ω) (hs : ∀ n, MeasurableSet (s n)) (n : ℕ) :
    MeasurableSet (hillBorelPrefix s n) := by
  induction n with
  | zero => exact MeasurableSet.empty
  | succ n ih => exact ih.union (hs n)

omit [MeasurableSpace Ω] in
theorem hill_borel_prefix_disjoint (s : ℕ → Set Ω)
    (hd : Pairwise (fun n m => Disjoint (s n) (s m))) (n : ℕ) :
    Disjoint (hillBorelPrefix s n) (s n) := by
  apply Set.disjoint_left.mpr
  intro t h1 h2
  obtain ⟨j,hj,hjmem⟩ := (hill_borel_prefix_mem s n t).mp h1
  exact Set.disjoint_left.mp (hd (Nat.ne_of_lt hj)) hjmem h2

theorem hill_borel_prefix_sum (s : ℕ → Set Ω) (hs : ∀ n, MeasurableSet (s n))
    (hd : Pairwise (fun n m => Disjoint (s n) (s m))) (x : Lp ℂ 2 ν) (n : ℕ) :
    hillBorelIndicator ν (hillBorelPrefix s n) (hill_borel_prefix_measurable s hs n) x =
      ∑ j ∈ Finset.range n, hillBorelIndicator ν (s j) (hs j) x := by
  induction n with
  | zero =>
    simp only [hillBorelPrefix,Finset.range_zero,Finset.sum_empty,hill_borel_indicator_empty]; rfl
  | succ n ih =>
    rw [Finset.sum_range_succ,← ih]
    exact hill_borel_indicator_union ν _ _ _ _ (hill_borel_prefix_disjoint s hd n) x

omit [MeasurableSpace Ω] in
theorem hill_borel_prefix_eventual (s : ℕ → Set Ω) (t : Ω) :
    ∀ᶠ n in atTop, (t ∈ hillBorelPrefix s n ↔ t ∈ ⋃ j, s j) := by
  by_cases ht : t ∈ ⋃ j, s j
  · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp ht
    filter_upwards [eventually_ge_atTop (j+1)] with n hn
    exact iff_of_true ((hill_borel_prefix_mem s n t).mpr ⟨j,by omega,hj⟩) ht
  · apply Filter.Eventually.of_forall
    intro n
    refine iff_of_false ?_ ht
    intro h
    obtain ⟨j,_,hj⟩ := (hill_borel_prefix_mem s n t).mp h
    exact ht (Set.mem_iUnion.mpr ⟨j,hj⟩)

/-- Strong countable additivity on the entire measurable sigma algebra. -/
theorem hill_borel_indicator_countable (s : ℕ → Set Ω) (hs : ∀ n, MeasurableSet (s n))
    (hd : Pairwise (fun n m => Disjoint (s n) (s m))) (x : Lp ℂ 2 ν) :
    Tendsto (fun n => ∑ j ∈ Finset.range n, hillBorelIndicator ν (s j) (hs j) x) atTop
      (𝓝 (hillBorelIndicator ν (⋃ j, s j) (MeasurableSet.iUnion hs) x)) := by
  have h := hill_borel_indicator_eventual ν (hillBorelPrefix s) (⋃ j, s j)
    (hill_borel_prefix_measurable s hs) (MeasurableSet.iUnion hs) (hill_borel_prefix_eventual s) x
  simpa only [hill_borel_prefix_sum ν s hs hd x] using h

theorem hill_borel_indicator_compl (s : Set Ω) (hs : MeasurableSet s) :
    hillBorelIndicator ν sᶜ hs.compl = ContinuousLinearMap.id ℂ (Lp ℂ 2 ν) - hillBorelIndicator ν s hs := by
  have he : hillBorelIndicator ν (s ∪ sᶜ) (hs.union hs.compl) =
      hillBorelIndicator ν s hs + hillBorelIndicator ν sᶜ hs.compl := by
    apply ContinuousLinearMap.ext
    intro x
    exact hill_borel_indicator_union ν s sᶜ hs hs.compl disjoint_compl_right x
  have he' : ContinuousLinearMap.id ℂ (Lp ℂ 2 ν) =
      hillBorelIndicator ν s hs + hillBorelIndicator ν sᶜ hs.compl := by
    simpa only [Set.union_compl_self,hill_borel_indicator_univ] using he
  rw [he']
  abel

/-- The projection-valued resolution on every measurable set, constructed
on L². Nonmeasurable sets have an arbitrary zero extension; no assertion
is made about these sets. -/
noncomputable def hillBorelModelResolution : HillBorelResolution (H := Lp ℂ 2 ν) Ω := by
  classical
  let E : Set Ω → Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν := fun s =>
    if hs : MeasurableSet s then hillBorelIndicator ν s hs else 0
  have he (s : Set Ω) (hs : MeasurableSet s) : E s = hillBorelIndicator ν s hs := by
    simp [E,hs]
  exact {
    proj := E
    empty := by rw [he ∅ MeasurableSet.empty,hill_borel_indicator_empty]
    univ := by rw [he univ MeasurableSet.univ,hill_borel_indicator_univ]
    compl := by
      intro s hs
      rw [he sᶜ hs.compl,he s hs,hill_borel_indicator_compl]
    inter := by
      intro s t hs ht x
      rw [he s hs,he t ht,he (s∩t) (hs.inter ht)]
      exact hill_borel_indicator_inter ν s t hs ht x
    countable := by
      intro s hd hs x
      have h := hill_borel_indicator_countable ν s hs hd x
      have hsum : (fun n => ∑ j ∈ Finset.range n, E (s j) x) =
          (fun n => ∑ j ∈ Finset.range n, hillBorelIndicator ν (s j) (hs j) x) := by
        funext n
        apply Finset.sum_congr rfl
        intro j _
        rw [he (s j) (hs j)]
      rw [hsum,he (⋃ j, s j) (MeasurableSet.iUnion hs)]
      exact h }

theorem hill_borel_model_resolution_eq (s : Set Ω) (hs : MeasurableSet s) :
    (hillBorelModelResolution ν).proj s = hillBorelIndicator ν s hs := by
  classical
  simp [hillBorelModelResolution,hs]

theorem hill_borel_model_resolution_orthogonal (s : Set Ω) (hs : MeasurableSet s) (x y : Lp ℂ 2 ν) :
    inner ℂ ((hillBorelModelResolution ν).proj s x) y =
      inner ℂ x ((hillBorelModelResolution ν).proj s y) := by
  rw [hill_borel_model_resolution_eq ν s hs]
  exact hill_borel_indicator_symmetric ν s hs x y

end BorelProjectionCountable
end SAP

#print axioms SAP.hill_borel_l2_norm_square
#print axioms SAP.hill_borel_indicator_eventual
#print axioms SAP.hill_borel_prefix_mem
#print axioms SAP.hill_borel_prefix_measurable
#print axioms SAP.hill_borel_prefix_disjoint
#print axioms SAP.hill_borel_prefix_sum
#print axioms SAP.hill_borel_prefix_eventual
#print axioms SAP.hill_borel_indicator_countable
#print axioms SAP.hill_borel_indicator_compl
#print axioms SAP.hill_borel_model_resolution_eq
#print axioms SAP.hill_borel_model_resolution_orthogonal

namespace SAP
section BorelResolutionPushforward
variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Pushforward of a resolution along a measurable map. In particular this
constructs a joint resolution and its marginals in the multiplication model. -/
def hillBorelResolutionPush (E : HillBorelResolution (H := H) Ω)
    (f : Ω → Y) (hf : Measurable f) : HillBorelResolution (H := H) Y where
  proj s := E.proj (f ⁻¹' s)
  empty := by simpa using E.empty
  univ := by simpa using E.univ
  compl s hs := by simpa only [Set.preimage_compl] using E.compl (f ⁻¹' s) (hf hs)
  inter s t hs ht x := by
    simpa only [Set.preimage_inter] using E.inter (f ⁻¹' s) (f ⁻¹' t) (hf hs) (hf ht) x
  countable s hd hs x := by
    have hd' : Pairwise (fun n m => Disjoint (f ⁻¹' s n) (f ⁻¹' s m)) := by
      intro n m hnm
      apply Set.disjoint_left.mpr
      intro t hn hm
      exact Set.disjoint_left.mp (hd hnm) hn hm
    simpa only [Set.preimage_iUnion] using E.countable (fun n => f ⁻¹' s n) hd' (fun n => hf (hs n)) x

variable (ν : Measure Ω)

/-- Joint spectral projections on all measurable subsets of R², for a given
measurable multiplication representation. No spectral representation theorem
for the actual SAP graphs is hidden in this definition. -/
noncomputable def hillBorelModelJoint (f g : Ω → ℝ) (hf : Measurable f) (hg : Measurable g) :
    HillBorelResolution (H := Lp ℂ 2 ν) (ℝ × ℝ) :=
  hillBorelResolutionPush (hillBorelModelResolution ν) (fun a => (f a,g a)) (hf.prodMk hg)

noncomputable def hillBorelModelMarginal (f : Ω → ℝ) (hf : Measurable f) :
    HillBorelResolution (H := Lp ℂ 2 ν) ℝ :=
  hillBorelResolutionPush (hillBorelModelResolution ν) f hf

theorem hill_borel_model_joint_ae (f g : Ω → ℝ) (hf : Measurable f) (hg : Measurable g)
    (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) (x : Lp ℂ 2 ν) :
    ∀ᵐ t ∂ν, (hillBorelModelJoint ν f g hf hg).proj s x t =
      ((fun a => (f a,g a)) ⁻¹' s).indicator x t := by
  change ∀ᵐ t ∂ν, (hillBorelModelResolution ν).proj ((fun a => (f a,g a)) ⁻¹' s) x t = _
  rw [hill_borel_model_resolution_eq ν _ ((hf.prodMk hg) hs)]
  exact hill_borel_indicator_ae ν _ _ x

theorem hill_borel_model_joint_rectangle (f g : Ω → ℝ) (hf : Measurable f) (hg : Measurable g)
    (s t : Set ℝ) (hs : MeasurableSet s) (ht : MeasurableSet t) (x : Lp ℂ 2 ν) :
    (hillBorelModelJoint ν f g hf hg).proj (s ×ˢ t) x =
      (hillBorelModelMarginal ν f hf).proj s ((hillBorelModelMarginal ν g hg).proj t x) := by
  change (hillBorelModelResolution ν).proj ((fun a => (f a,g a)) ⁻¹' (s ×ˢ t)) x =
    (hillBorelModelResolution ν).proj (f ⁻¹' s) ((hillBorelModelResolution ν).proj (g ⁻¹' t) x)
  rw [hill_borel_model_resolution_eq ν _ ((hf.prodMk hg) (hs.prod ht)),
    hill_borel_model_resolution_eq ν _ (hf hs),hill_borel_model_resolution_eq ν _ (hg ht)]
  exact hill_borel_push_rectangle ν f g hf hg s t hs ht x

theorem hill_borel_model_joint_orthogonal (f g : Ω → ℝ) (hf : Measurable f) (hg : Measurable g)
    (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) (x y : Lp ℂ 2 ν) :
    inner ℂ ((hillBorelModelJoint ν f g hf hg).proj s x) y =
      inner ℂ x ((hillBorelModelJoint ν f g hf hg).proj s y) := by
  exact hill_borel_model_resolution_orthogonal ν _ ((hf.prodMk hg) hs) x y

/-- Support on the algebraic curve when the multiplication coordinates
satisfy the Burchnall–Chaundy identity almost everywhere. -/
theorem hill_borel_model_joint_curve (f g : Ω → ℝ) (hf : Measurable f) (hg : Measurable g)
    (R : ℝ[X]) (h : ∀ᵐ a ∂ν, (g a)^2 = R.eval (f a))
    (hs : MeasurableSet {p : ℝ × ℝ | p.2^2 = R.eval p.1}) :
    (hillBorelModelJoint ν f g hf hg).proj {p : ℝ × ℝ | p.2^2 = R.eval p.1} =
      ContinuousLinearMap.id ℂ (Lp ℂ 2 ν) := by
  apply ContinuousLinearMap.ext
  intro x
  change _ = (x : Lp ℂ 2 ν)
  apply Lp.ext
  filter_upwards [hill_borel_model_joint_ae ν f g hf hg _ hs x,h] with t ht he
  have hm : t ∈ (fun a => (f a,g a)) ⁻¹' {p : ℝ × ℝ | p.2^2 = R.eval p.1} := he
  simpa only [Set.indicator_of_mem hm] using ht

end BorelResolutionPushforward
end SAP

#print axioms SAP.hill_borel_model_joint_ae
#print axioms SAP.hill_borel_model_joint_rectangle
#print axioms SAP.hill_borel_model_joint_orthogonal
#print axioms SAP.hill_borel_model_joint_curve

namespace SAP
/-! S292: Cayley reduction of the actual closed graphs. No spectral
representation is assumed in this section. -/
section CayleyGraph
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

noncomputable def hillCayley (M : H →L[ℂ] H) : H →L[ℂ] H :=
  hillResolventFactor M Complex.I (-Complex.I)

noncomputable def hillCayleyBack (M : H →L[ℂ] H) : H →L[ℂ] H :=
  hillResolventFactor M (-Complex.I) Complex.I

theorem hill_resolvent_factor_apply_graph {G : Submodule ℂ (H × H)} {a z : ℂ}
    {M : H →L[ℂ] H} (hM : HillGraphInverse G a M) {x y : H} (h : (x,y)∈G) :
    hillResolventFactor M a z (y-a • x)=y-z • x := by
  have he := hM.2 (x,y) h
  change M (y-a • x)=x at he
  change (y-a • x)+(a-z) • M (y-a • x)=y-z • x
  rw [he,sub_smul]
  abel

theorem hill_resolvent_factor_pair_inverse {G : Submodule ℂ (H × H)} {a z : ℂ}
    {M N : H →L[ℂ] H} (hM : HillGraphInverse G a M) (hN : HillGraphInverse G z N) (f : H) :
    hillResolventFactor N z a (hillResolventFactor M a z f)=f := by
  have h := hM.1 f
  have h1 := hill_resolvent_factor_apply_graph (z:=z) hM h
  have h2 := hill_resolvent_factor_apply_graph (z:=a) hN h
  change hillResolventFactor M a z (f+a • M f-a • M f)=f+a • M f-z • M f at h1
  change hillResolventFactor N z a (f+a • M f-z • M f)=f+a • M f-a • M f at h2
  rw [add_sub_cancel_right] at h1 h2
  rw [h1,h2]

theorem hill_cayley_inverse {G : Submodule ℂ (H × H)} {M N : H →L[ℂ] H}
    (hM : HillGraphInverse G Complex.I M) (hN : HillGraphInverse G (-Complex.I) N) :
    Function.LeftInverse (hillCayleyBack N) (hillCayley M) ∧
      Function.RightInverse (hillCayleyBack N) (hillCayley M) := by
  exact ⟨hill_resolvent_factor_pair_inverse hM hN,hill_resolvent_factor_pair_inverse hN hM⟩

theorem hill_cayley_graph_iff {G : Submodule ℂ (H × H)} {M : H →L[ℂ] H}
    (hM : HillGraphInverse G Complex.I M) (x y : H) :
    (x,y)∈G ↔ hillCayley M (y-Complex.I • x)=y+Complex.I • x := by
  constructor
  · intro h
    simpa only [hillCayley,neg_smul,sub_neg_eq_add] using
      (hill_resolvent_factor_apply_graph (z:= -Complex.I) hM h)
  · intro h
    apply (hill_graph_inverse_graph_iff hM x y).mpr
    let d : ℂ := Complex.I-(-Complex.I)
    have hd : d≠0 := by
      intro hz
      have hh := congrArg Complex.im hz
      norm_num [d,Complex.sub_im,Complex.neg_im] at hh
    change (y-Complex.I • x)+d • M (y-Complex.I • x)=y+Complex.I • x at h
    have he : d • M (y-Complex.I • x)=d • x := by
      have hh : d • M (y-Complex.I • x) = (y+Complex.I • x)-(y-Complex.I • x) := by
        rw [← h]
        abel
      rw [hh]
      dsimp [d]
      rw [sub_smul,neg_smul]
      abel
    have hh := congrArg (fun t : H => d⁻¹ • t) he
    simpa only [smul_smul,inv_mul_cancel₀ hd,one_smul] using hh

theorem hill_cayley_recovers_resolvent (M : H →L[ℂ] H) (f : H) :
    (Complex.I-(-Complex.I))⁻¹ • (hillCayley M f-f)=M f := by
  have hd : Complex.I-(-Complex.I)≠0 := by
    intro h
    have hh := congrArg Complex.im h
    norm_num [Complex.sub_im,Complex.neg_im] at hh
  change (Complex.I-(-Complex.I))⁻¹ •
    (f+(Complex.I-(-Complex.I)) • M f-f)=M f
  rw [show f+(Complex.I-(-Complex.I)) • M f-f=(Complex.I-(-Complex.I)) • M f by abel,
    smul_smul,inv_mul_cancel₀ hd,one_smul]

theorem hill_cayley_preserver_iff {G : Submodule ℂ (H × H)} {M : H →L[ℂ] H}
    (hM : HillGraphInverse G Complex.I M) (T : H →L[ℂ] H) :
    HillGraphPreserver G T ↔ ∀ f, T (hillCayley M f)=hillCayley M (T f) := by
  constructor
  · intro h f
    have hc := (hill_graph_preservation_iff_resolvent hM T).mp h
    change T (f+(Complex.I-(-Complex.I)) • M f)=T f+(Complex.I-(-Complex.I)) • M (T f)
    rw [map_add,map_smul,hc]
  · intro h
    apply (hill_graph_preservation_iff_resolvent hM T).mpr
    intro f
    calc
      T (M f) = T ((Complex.I-(-Complex.I))⁻¹ • (hillCayley M f-f)) :=
        congrArg T (hill_cayley_recovers_resolvent M f).symm
      _ = (Complex.I-(-Complex.I))⁻¹ • (hillCayley M (T f)-T f) := by rw [map_smul,map_sub,h]
      _ = M (T f) := hill_cayley_recovers_resolvent M (T f)

theorem hill_resolvent_factors_commute {M N : H →L[ℂ] H}
    (h : ∀ f, M (N f)=N (M f)) (a z b w : ℂ) (f : H) :
    hillResolventFactor M a z (hillResolventFactor N b w f)=
      hillResolventFactor N b w (hillResolventFactor M a z f) := by
  change (f+(b-w) • N f)+(a-z) • M (f+(b-w) • N f)=
    (f+(a-z) • M f)+(b-w) • N (f+(a-z) • M f)
  simp only [map_add,map_smul,smul_add,smul_smul,h]
  rw [mul_comm (a-z) (b-w)]
  abel

theorem hill_cayley_pair_commutes {G K : Submodule ℂ (H × H)} {M N : H →L[ℂ] H}
    (h : HillStrongGraphCommutes G K) (hM : HillGraphInverse G Complex.I M)
    (hN : HillGraphInverse K Complex.I N) (f : H) :
    hillCayley M (hillCayley N f)=hillCayley N (hillCayley M f) :=
  hill_resolvent_factors_commute (hill_strong_graph_resolvents_commute h (by simp) (by simp) hM hN) _ _ _ _ f

end CayleyGraph

section CayleyUnitary
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem hill_cayley_inner {G : Submodule ℂ (H × H)} {M : H →L[ℂ] H}
    (hG : HillGraphSymmetric G) (hM : HillGraphInverse G Complex.I M) (f g : H) :
    inner ℂ (hillCayley M f) (hillCayley M g)=inner ℂ f g := by
  let x := M f
  let y := f+Complex.I • x
  let u := M g
  let v := g+Complex.I • u
  have hx : (x,y)∈G := hM.1 f
  have hu : (u,v)∈G := hM.1 g
  have hf : y-Complex.I • x=f := by dsimp [y]; abel
  have hg : v-Complex.I • u=g := by dsimp [v]; abel
  have h1 := (hill_cayley_graph_iff hM x y).mp hx
  have h2 := (hill_cayley_graph_iff hM u v).mp hu
  rw [hf] at h1
  rw [hg] at h2
  rw [h1,h2]
  trans inner ℂ (y-Complex.I • x) (v-Complex.I • u)
  swap
  · rw [hf,hg]
  have hs := hG (x,y) (u,v) hx hu
  change inner ℂ x v=inner ℂ y u at hs
  simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    inner_smul_left,inner_smul_right,hs]
  have hi : starRingEnd ℂ Complex.I = -Complex.I := by
    apply Complex.ext <;> simp
  rw [hi]
  ring

theorem hill_cayley_norm {G : Submodule ℂ (H × H)} {M : H →L[ℂ] H}
    (hG : HillGraphSymmetric G) (hM : HillGraphInverse G Complex.I M) (f : H) :
    ‖hillCayley M f‖=‖f‖ := by
  have he := hill_cayley_inner hG hM f f
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at he
  have hr := congrArg Complex.re he
  change ((↑‖hillCayley M f‖ : ℂ)^2).re = ((↑‖f‖ : ℂ)^2).re at hr
  rw [← Complex.ofReal_pow,← Complex.ofReal_pow] at hr
  change ‖hillCayley M f‖^2=‖f‖^2 at hr
  nlinarith [norm_nonneg (hillCayley M f),norm_nonneg f]

theorem hill_cayley_no_fixed_vector {G : Submodule ℂ (H × H)} {M : H →L[ℂ] H}
    (hM : HillGraphInverse G Complex.I M) (hv : ∀ y : H, ((0:H),y)∈G → y=0)
    (f : H) (hf : hillCayley M f=f) : f=0 := by
  have he := hill_cayley_recovers_resolvent M f
  rw [hf,sub_self,smul_zero] at he
  have h := hM.1 f
  rw [← he,smul_zero,add_zero] at h
  exact hv f h

end CayleyUnitary

/-! Actual SAP application: the resolvents, mutually inverse Cayley maps,
commutation and graph recovery are obtained without a representation premise. -/
theorem hill_s292_actual_cayley_pair {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hb : Ici (0:ℝ) ⊆ hillRealSpectrum hq) :
    ∃ (A : Finset ℝ) (m : ℕ) (P : ℝ → ℝ[X]) (hqs : HillSmooth q)
      (hf : ∀ j, HillSmooth (fun t => (P t).coeff j)),
      (∀ E, E∈A ↔ HillSimpleEdge hL hq hp E) ∧ A.card=2*m+1 ∧
      (∀ t, (P t).Monic ∧ (P t).natDegree=m) ∧
      let D := hillTestComplexCore
      let T := hillTestHermitianLax (hillTestLaxEnd m q P hqs hf)
      let K := hillSAPClosedCoreGraph D T
      let G := hillComplexL2Graph hq
      ∃ M N C F : HillComplexL2 →L[ℂ] HillComplexL2,
        HillGraphInverse G Complex.I M ∧ HillGraphInverse K Complex.I N ∧
        HillGraphInverse G (-Complex.I) C ∧ HillGraphInverse K (-Complex.I) F ∧
        Function.LeftInverse (hillCayleyBack C) (hillCayley M) ∧
        Function.RightInverse (hillCayleyBack C) (hillCayley M) ∧
        Function.LeftInverse (hillCayleyBack F) (hillCayley N) ∧
        Function.RightInverse (hillCayleyBack F) (hillCayley N) ∧
        (∀ f g, inner ℂ (hillCayley M f) (hillCayley M g)=inner ℂ f g) ∧
        (∀ f g, inner ℂ (hillCayley N f) (hillCayley N g)=inner ℂ f g) ∧
        (∀ f, hillCayley M (hillCayley N f)=hillCayley N (hillCayley M f)) ∧
        (∀ x y, (x,y)∈G ↔ hillCayley M (y-Complex.I • x)=y+Complex.I • x) ∧
        (∀ x y, (x,y)∈K ↔ hillCayley N (y-Complex.I • x)=y+Complex.I • x) := by
  obtain ⟨A,m,P,hqs,hf,hA,hcard,hm,_,hself,_,hstrong⟩ := hill_sap_actual_lax_operator_closure hL hq hp hb
  obtain ⟨M,N,hM,hN,_⟩ := hstrong Complex.I Complex.I (by simp) (by simp)
  obtain ⟨C,F,hC,hF,_⟩ := hstrong (-Complex.I) (-Complex.I) (by simp) (by simp)
  have hsG : HillGraphSymmetric (hillComplexL2Graph hq) :=
    fun _ _ hx hy => hill_complex_l2_pair_symmetry hq hx hy
  have hsK : HillGraphSymmetric (hillSAPClosedCoreGraph hillTestComplexCore
      (hillTestHermitianLax (hillTestLaxEnd m q P hqs hf))) := by
    intro x y hx hy
    have hy' := hy
    rw [← hself] at hy'
    exact (sub_eq_zero.mp ((Submodule.mem_adjoint_iff _ _).mp hy' x.1 x.2 hx)).symm
  exact ⟨A,m,P,hqs,hf,hA,hcard,hm,M,N,C,F,hM,hN,hC,hF,
    (hill_cayley_inverse hM hC).1,(hill_cayley_inverse hM hC).2,
    (hill_cayley_inverse hN hF).1,(hill_cayley_inverse hN hF).2,
    hill_cayley_inner hsG hM,hill_cayley_inner hsK hN,
    hill_cayley_pair_commutes hstrong hM hN,hill_cayley_graph_iff hM,hill_cayley_graph_iff hN⟩

end SAP

namespace SAP
section BorelTransport
variable {H V Y : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [MeasurableSpace Y]

/-- Transport of every measurable projection along an actual bounded
linear equivalence, specified by mutually inverse bounded maps. -/
noncomputable def hillTransportResolution (E : HillBorelResolution (H:=V) Y)
    (U : H →L[ℂ] V) (W : V →L[ℂ] H)
    (hWU : Function.LeftInverse W U) (hUW : Function.RightInverse W U) :
    HillBorelResolution (H:=H) Y where
  proj s := W.comp ((E.proj s).comp U)
  empty := by
    apply ContinuousLinearMap.ext
    intro x
    change W (E.proj ∅ (U x))=0
    rw [E.empty]
    simp
  univ := by
    apply ContinuousLinearMap.ext
    intro x
    change W (E.proj univ (U x))=x
    rw [E.univ]
    exact hWU x
  compl s hs := by
    apply ContinuousLinearMap.ext
    intro x
    change W (E.proj sᶜ (U x))=x-W (E.proj s (U x))
    rw [E.compl s hs]
    change W (U x-E.proj s (U x))=_
    rw [map_sub,hWU x]
  inter s t hs ht x := by
    change W (E.proj s (U (W (E.proj t (U x)))))=W (E.proj (s∩t) (U x))
    rw [hUW _,E.inter s t hs ht]
  countable s hd hs x := by
    have h := (W.continuous.tendsto (E.proj (⋃ j, s j) (U x))).comp (E.countable s hd hs (U x))
    change Tendsto (fun n => W (∑ j ∈ Finset.range n, E.proj (s j) (U x))) atTop
      (𝓝 (W (E.proj (⋃ j, s j) (U x)))) at h
    change Tendsto (fun n => ∑ j ∈ Finset.range n, W (E.proj (s j) (U x))) atTop
      (𝓝 (W (E.proj (⋃ j, s j) (U x))))
    simpa only [map_sum] using h

theorem hill_transport_resolution_apply (E : HillBorelResolution (H:=V) Y)
    (U : H →L[ℂ] V) (W : V →L[ℂ] H)
    (hWU : Function.LeftInverse W U) (hUW : Function.RightInverse W U) (s : Set Y) (x : H) :
    (hillTransportResolution E U W hWU hUW).proj s x=W (E.proj s (U x)) := rfl

theorem hill_transport_resolution_intertwines (E : HillBorelResolution (H:=V) Y)
    (U : H →L[ℂ] V) (W : V →L[ℂ] H)
    (hWU : Function.LeftInverse W U) (hUW : Function.RightInverse W U) (s : Set Y) (x : H) :
    U ((hillTransportResolution E U W hWU hUW).proj s x)=E.proj s (U x) :=
  hUW _

end BorelTransport

section BorelTransportInner
variable {H V Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [MeasurableSpace Y]

theorem hill_transport_resolution_orthogonal (E : HillBorelResolution (H:=V) Y)
    (U : H →L[ℂ] V) (W : V →L[ℂ] H)
    (hWU : Function.LeftInverse W U) (hUW : Function.RightInverse W U)
    (hU : ∀ x y, inner ℂ (U x) (U y)=inner ℂ x y)
    (hE : ∀ s, MeasurableSet s → ∀ x y, inner ℂ (E.proj s x) y=inner ℂ x (E.proj s y))
    (s : Set Y) (hs : MeasurableSet s) (x y : H) :
    inner ℂ ((hillTransportResolution E U W hWU hUW).proj s x) y=
      inner ℂ x ((hillTransportResolution E U W hWU hUW).proj s y) := by
  calc
    _ = inner ℂ (U ((hillTransportResolution E U W hWU hUW).proj s x)) (U y) := (hU _ _).symm
    _ = inner ℂ (E.proj s (U x)) (U y) := by rw [hill_transport_resolution_intertwines]
    _ = inner ℂ (U x) (E.proj s (U y)) := hE s hs _ _
    _ = inner ℂ (U x) (U ((hillTransportResolution E U W hWU hUW).proj s y)) := by rw [hill_transport_resolution_intertwines]
    _ = _ := hU _ _

end BorelTransportInner

section BoundedBorelMultipliers
variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)

/-- Actual multiplication by a measurable bounded complex function. -/
theorem hill_borel_multiplier_mem (a : Ω → ℂ) (ha : Measurable a)
    (C : ℝ) (hC : 0≤C) (hb : ∀ t, ‖a t‖≤C) (x : Lp ℂ 2 ν) :
    MemLp (fun t => a t*x t) 2 ν := by
  apply ((Lp.memLp x).const_smul (C:ℂ)).mono
    (ha.aestronglyMeasurable.mul (Lp.memLp x).aestronglyMeasurable)
  filter_upwards [] with t
  change ‖a t*x t‖ ≤ ‖(C:ℂ)*x t‖
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hC]
  exact mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _)

noncomputable def hillBorelMultiplier (a : Ω → ℂ) (ha : Measurable a)
    (C : ℝ) (hC : 0≤C) (hb : ∀ t, ‖a t‖≤C) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν := by
  let hm := hill_borel_multiplier_mem ν a ha C hC hb
  let F : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 ν := {
    toFun := fun x => (hm x).toLp (fun t => a t*x t)
    map_add' := by
      intro x y
      apply Lp.ext
      filter_upwards [(hm (x+y)).coeFn_toLp,(hm x).coeFn_toLp,(hm y).coeFn_toLp,
        Lp.coeFn_add x y,Lp.coeFn_add ((hm x).toLp _) ((hm y).toLp _)] with t h1 h2 h3 h4 h5
      rw [h1,h5,Pi.add_apply,h2,h3]
      change a t*((x+y : Lp ℂ 2 ν) t)=a t*x t+a t*y t
      rw [h4,Pi.add_apply,mul_add]
    map_smul' := by
      intro c x
      apply Lp.ext
      filter_upwards [(hm (c • x)).coeFn_toLp,(hm x).coeFn_toLp,Lp.coeFn_smul c x,
        Lp.coeFn_smul c ((hm x).toLp _)] with t h1 h2 h3 h4
      change ((hm (c • x)).toLp _) t = (c • (hm x).toLp _) t
      rw [h1,h4,Pi.smul_apply,h2]
      change a t*((c • x : Lp ℂ 2 ν) t)=c*(a t*x t)
      rw [h3,Pi.smul_apply]
      change a t*(c*x t)=c*(a t*x t)
      ring }
  refine F.mkContinuous C ?_
  intro x
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(hm x).coeFn_toLp] with t ht
  change ‖((hm x).toLp _) t‖ ≤ C*‖x t‖
  rw [ht,norm_mul]
  exact mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _)

theorem hill_borel_multiplier_ae (a : Ω → ℂ) (ha : Measurable a)
    (C : ℝ) (hC : 0≤C) (hb : ∀ t, ‖a t‖≤C) (x : Lp ℂ 2 ν) :
    ∀ᵐ t ∂ν, hillBorelMultiplier ν a ha C hC hb x t=a t*x t :=
  (hill_borel_multiplier_mem ν a ha C hC hb x).coeFn_toLp

theorem hill_borel_multiplier_comp_ae (a b : Ω → ℂ) (ha : Measurable a) (hb : Measurable b)
    (C D : ℝ) (hC : 0≤C) (hD : 0≤D) (hba : ∀ t, ‖a t‖≤C) (hbb : ∀ t, ‖b t‖≤D)
    (x : Lp ℂ 2 ν) :
    ∀ᵐ t ∂ν, hillBorelMultiplier ν a ha C hC hba (hillBorelMultiplier ν b hb D hD hbb x) t=
      (a t*b t)*x t := by
  filter_upwards [hill_borel_multiplier_ae ν a ha C hC hba (hillBorelMultiplier ν b hb D hD hbb x),
    hill_borel_multiplier_ae ν b hb D hD hbb x] with t h1 h2
  rw [h1,h2,mul_assoc]

theorem hill_borel_multiplier_commutes (a b : Ω → ℂ) (ha : Measurable a) (hb : Measurable b)
    (C D : ℝ) (hC : 0≤C) (hD : 0≤D) (hba : ∀ t, ‖a t‖≤C) (hbb : ∀ t, ‖b t‖≤D)
    (x : Lp ℂ 2 ν) :
    hillBorelMultiplier ν a ha C hC hba (hillBorelMultiplier ν b hb D hD hbb x)=
      hillBorelMultiplier ν b hb D hD hbb (hillBorelMultiplier ν a ha C hC hba x) := by
  apply Lp.ext
  filter_upwards [hill_borel_multiplier_comp_ae ν a b ha hb C D hC hD hba hbb x,
    hill_borel_multiplier_comp_ae ν b a hb ha D C hD hC hbb hba x] with t h1 h2
  rw [h1,h2,mul_comm (a t) (b t)]

theorem hill_borel_multiplier_product (a b : Ω → ℂ) (ha : Measurable a) (hb : Measurable b)
    (C D : ℝ) (hC : 0≤C) (hD : 0≤D) (hba : ∀ t, ‖a t‖≤C) (hbb : ∀ t, ‖b t‖≤D)
    (x : Lp ℂ 2 ν) :
    hillBorelMultiplier ν a ha C hC hba (hillBorelMultiplier ν b hb D hD hbb x)=
      hillBorelMultiplier ν (fun t => a t*b t) (ha.mul hb) (C*D) (mul_nonneg hC hD)
        (fun t => by rw [norm_mul]; exact mul_le_mul (hba t) (hbb t) (norm_nonneg _) hC) x := by
  apply Lp.ext
  filter_upwards [hill_borel_multiplier_comp_ae ν a b ha hb C D hC hD hba hbb x,
    hill_borel_multiplier_ae ν (fun t => a t*b t) (ha.mul hb) (C*D) (mul_nonneg hC hD)
        (fun t => by rw [norm_mul]; exact mul_le_mul (hba t) (hbb t) (norm_nonneg _) hC) x] with t h1 h2
  exact h1.trans h2.symm

/-- Bounded joint Borel functions act by their actual pullback multiplier. -/
noncomputable def hillBorelJointFunction (f g : Ω → ℝ) (hf : Measurable f) (hg : Measurable g)
    (a : ℝ × ℝ → ℂ) (ha : Measurable a) (C : ℝ) (hC : 0≤C)
    (hb : ∀ p, ‖a p‖≤C) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
  hillBorelMultiplier ν (fun t => a (f t,g t)) (ha.comp (hf.prodMk hg)) C hC (fun t => hb (f t,g t))

theorem hill_borel_joint_function_ae (f g : Ω → ℝ) (hf : Measurable f) (hg : Measurable g)
    (a : ℝ × ℝ → ℂ) (ha : Measurable a) (C : ℝ) (hC : 0≤C)
    (hb : ∀ p, ‖a p‖≤C) (x : Lp ℂ 2 ν) :
    ∀ᵐ t ∂ν, hillBorelJointFunction ν f g hf hg a ha C hC hb x t=a (f t,g t)*x t :=
  hill_borel_multiplier_ae ν _ _ C hC _ x

end BoundedBorelMultipliers
end SAP

#print axioms SAP.hill_resolvent_factor_apply_graph
#print axioms SAP.hill_resolvent_factor_pair_inverse
#print axioms SAP.hill_cayley_inverse
#print axioms SAP.hill_cayley_graph_iff
#print axioms SAP.hill_cayley_recovers_resolvent
#print axioms SAP.hill_cayley_preserver_iff
#print axioms SAP.hill_resolvent_factors_commute
#print axioms SAP.hill_cayley_pair_commutes
#print axioms SAP.hill_cayley_inner
#print axioms SAP.hill_cayley_norm
#print axioms SAP.hill_cayley_no_fixed_vector
#print axioms SAP.hill_s292_actual_cayley_pair
#print axioms SAP.hill_transport_resolution_apply
#print axioms SAP.hill_transport_resolution_intertwines
#print axioms SAP.hill_transport_resolution_orthogonal
#print axioms SAP.hill_borel_multiplier_mem
#print axioms SAP.hill_borel_multiplier_ae
#print axioms SAP.hill_borel_multiplier_comp_ae
#print axioms SAP.hill_borel_multiplier_commutes
#print axioms SAP.hill_borel_multiplier_product
#print axioms SAP.hill_borel_joint_function_ae

namespace SAP
/-! S293: continuous joint calculus, scalar spectral measures, and graph
recovery.  The existence of a simultaneous Borel multiplication model is
not an axiom of this file.  The final transport results explicitly take
such a model as input. -/
section JointCStar
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Inner-product preservation and a two-sided inverse determine the adjoint. -/
theorem hill_s293_adjoint_inverse (U V : H →L[ℂ] H)
    (hUV : Function.RightInverse V U)
    (hi : ∀ x y, inner ℂ (U x) (U y) = inner ℂ x y) : star U = V := by
  apply ContinuousLinearMap.ext
  intro x
  have h (y : H) : inner ℂ (U.adjoint x) y = inner ℂ (V x) y := by
    rw [ContinuousLinearMap.adjoint_inner_left]
    have he := hi (V x) y
    rw [hUV x] at he
    exact he
  have hz : inner ℂ (U.adjoint x-V x) (U.adjoint x-V x)=0 := by
    rw [inner_sub_left,h,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

omit [CompleteSpace H] in
theorem hill_s293_inverse_commutes (U V W : H →L[ℂ] H)
    (hl : Function.LeftInverse V U) (hr : Function.RightInverse V U)
    (hc : ∀ x, U (W x) = W (U x)) : ∀ x, V (W x) = W (V x) := by
  intro x
  apply hl.injective
  rw [hr, hc, hr]

theorem hill_s293_star_commutes (U V W : H →L[ℂ] H)
    (hl : Function.LeftInverse V U) (hr : Function.RightInverse V U)
    (hi : ∀ x y, inner ℂ (U x) (U y) = inner ℂ x y)
    (hc : ∀ x, U (W x) = W (U x)) : Commute (star U) W := by
  rw [hill_s293_adjoint_inverse U V hr hi]
  apply ContinuousLinearMap.ext
  exact hill_s293_inverse_commutes U V W hl hr hc

theorem hill_s293_unitary_left (U V : H →L[ℂ] H)
    (hl : Function.LeftInverse V U) (hr : Function.RightInverse V U)
    (hi : ∀ x y, inner ℂ (U x) (U y) = inner ℂ x y) : star U * U = 1 := by
  rw [hill_s293_adjoint_inverse U V hr hi]
  apply ContinuousLinearMap.ext
  exact hl

theorem hill_s293_unitary_right (U V : H →L[ℂ] H)
    (hr : Function.RightInverse V U)
    (hi : ∀ x y, inner ℂ (U x) (U y) = inner ℂ x y) : U * star U = 1 := by
  rw [hill_s293_adjoint_inverse U V hr hi]
  apply ContinuousLinearMap.ext
  exact hr

theorem hill_s293_unitary_normal (U V : H →L[ℂ] H)
    (hl : Function.LeftInverse V U) (hr : Function.RightInverse V U)
    (hi : ∀ x y, inner ℂ (U x) (U y) = inner ℂ x y) : IsStarNormal U := by
  constructor
  change star U * U = U * star U
  rw [hill_s293_unitary_left U V hl hr hi,hill_s293_unitary_right U V hr hi]

/-- The closed joint algebra, not the algebra of arbitrary operators. -/
noncomputable def hillS293JointAlgebra (U V : H →L[ℂ] H) : StarSubalgebra ℂ (H →L[ℂ] H) :=
  (StarAlgebra.adjoin ℂ ({U,V} : Set (H →L[ℂ] H))).topologicalClosure

theorem hill_s293_joint_left_mem (U V : H →L[ℂ] H) : U ∈ hillS293JointAlgebra U V := by
  have hm : U ∈ ({U,V} : Set (H →L[ℂ] H)) := by simp
  apply StarSubalgebra.le_topologicalClosure
  exact StarAlgebra.subset_adjoin ℂ ({U,V} : Set (H →L[ℂ] H)) hm

theorem hill_s293_joint_right_mem (U V : H →L[ℂ] H) : V ∈ hillS293JointAlgebra U V := by
  have hm : V ∈ ({U,V} : Set (H →L[ℂ] H)) := by simp
  apply StarSubalgebra.le_topologicalClosure
  exact StarAlgebra.subset_adjoin ℂ ({U,V} : Set (H →L[ℂ] H)) hm

theorem hill_s293_joint_closed (U V : H →L[ℂ] H) :
    IsClosed (↑(hillS293JointAlgebra U V) : Set (H →L[ℂ] H)) :=
  StarSubalgebra.isClosed_topologicalClosure _

theorem hill_s293_joint_commutative (U V : H →L[ℂ] H)
    (hU : IsStarNormal U) (hV : IsStarNormal V)
    (hc : Commute U V) (hs : Commute U (star V)) (ht : Commute V (star U)) :
    IsMulCommutative ↥(hillS293JointAlgebra U V) := by
  let s : Set (H →L[ℂ] H) := {U,V}
  have hn : ∀ x ∈ s, IsStarNormal x := by
    intro x hx
    simp only [s,Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hU
    · exact hV
  have hh : s.Pairwise Commute := by
    intro x hx y hy hxy
    simp only [s,Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact Commute.refl _
    · exact hc
    · exact hc.symm
    · exact Commute.refl _
  have hh' : s.Pairwise (fun x y => Commute x (star y)) := by
    intro x hx y hy hxy
    simp only [s,Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact hs
    · exact ht
    · exact (hxy rfl).elim
  let : IsMulCommutative ↥(StarAlgebra.adjoin ℂ s) :=
    StarAlgebra.isMulCommutative_adjoin ℂ hn hh hh'
  change IsMulCommutative ↥(StarAlgebra.adjoin ℂ s).topologicalClosure
  infer_instance

noncomputable def hillS293Coord1 (s : Set (ℂ × ℂ)) : C(s,ℂ) := ⟨fun p => p.val.1,continuous_fst.comp continuous_subtype_val⟩
noncomputable def hillS293Coord2 (s : Set (ℂ × ℂ)) : C(s,ℂ) := ⟨fun p => p.val.2,continuous_snd.comp continuous_subtype_val⟩

/-- Existence of an actual compact continuous joint star calculus.  The two
coordinates are the Gelfand transforms of the given bounded operators. -/
theorem hill_s293_continuous_joint_exists (U V : H →L[ℂ] H)
    (hU : IsStarNormal U) (hV : IsStarNormal V)
    (hc : Commute U V) (hs : Commute U (star V)) (ht : Commute V (star U)) :
    ∃ s : Set (ℂ × ℂ), IsCompact s ∧ ∃ Φ : C(s,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H),
      Φ (hillS293Coord1 s)=U ∧ Φ (hillS293Coord2 s)=V := by
  let S := hillS293JointAlgebra U V
  let : IsMulCommutative ↥S := hill_s293_joint_commutative U V hU hV hc hs ht
  let : IsClosed (↑S : Set (H →L[ℂ] H)) := hill_s293_joint_closed U V
  let : CStarAlgebra ↥S := StarSubalgebra.cstarAlgebra S
  let : CommCStarAlgebra ↥S := IsMulCommutative.instCommCStarAlgebra
  let X := ↥(WeakDual.characterSpace ℂ ↥S)
  let e := gelfandStarTransform ↥S
  let a : S := ⟨U,hill_s293_joint_left_mem U V⟩
  let b : S := ⟨V,hill_s293_joint_right_mem U V⟩
  let f : C(X,ℂ) := e a
  let g : C(X,ℂ) := e b
  let k : C(X,ℂ × ℂ) := ⟨fun x => (f x,g x),f.continuous.prodMk g.continuous⟩
  let s := Set.range k
  let p : C(X,s) := ⟨fun x => ⟨k x,⟨x,rfl⟩⟩,k.continuous.subtype_mk _⟩
  let Ψ : C(s,ℂ) →⋆ₐ[ℂ] C(X,ℂ) := ContinuousMap.compStarAlgHom' ℂ ℂ p
  let Φ := S.subtype.comp (e.symm.toStarAlgHom.comp Ψ)
  have h1 : Ψ (hillS293Coord1 s)=f := by ext x; rfl
  have h2 : Ψ (hillS293Coord2 s)=g := by ext x; rfl
  refine ⟨s,isCompact_range k.continuous,Φ,?_,?_⟩
  · change (↑(e.symm (Ψ (hillS293Coord1 s))) : H →L[ℂ] H)=U
    rw [h1]
    change (↑(e.symm (e a)) : H →L[ℂ] H)=U
    rw [e.symm_apply_apply]
  · change (↑(e.symm (Ψ (hillS293Coord2 s))) : H →L[ℂ] H)=V
    rw [h2]
    change (↑(e.symm (e b)) : H →L[ℂ] H)=V
    rw [e.symm_apply_apply]

/-- Actual commuting unitary maps supply all normality and star-commutation
hypotheses of the continuous joint calculus. -/
theorem hill_s293_unitary_joint_exists (U V A B : H →L[ℂ] H)
    (hA : Function.LeftInverse A U) (hA' : Function.RightInverse A U)
    (hB : Function.LeftInverse B V) (hB' : Function.RightInverse B V)
    (hU : ∀ x y, inner ℂ (U x) (U y) = inner ℂ x y)
    (hV : ∀ x y, inner ℂ (V x) (V y) = inner ℂ x y)
    (hc : ∀ x, U (V x) = V (U x)) :
    ∃ s : Set (ℂ × ℂ), IsCompact s ∧ ∃ Φ : C(s,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H),
      Φ (hillS293Coord1 s)=U ∧ Φ (hillS293Coord2 s)=V := by
  have hcomm : Commute U V := by
    apply ContinuousLinearMap.ext
    exact hc
  exact hill_s293_continuous_joint_exists U V
    (hill_s293_unitary_normal U A hA hA' hU) (hill_s293_unitary_normal V B hB hB' hV)
    hcomm (hill_s293_star_commutes V B U hB hB' hV (fun x => (hc x).symm)).symm
    (hill_s293_star_commutes U A V hA hA' hU hc).symm

end JointCStar

section ScalarMeasure
variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The real quadratic functional of a continuous operator calculus.  Its
positivity is proved from the star calculus in the next section. -/
noncomputable def hillS293PositiveFunctional
    (F : CompactlySupportedContinuousMap X ℝ →ₗ[ℝ] ℝ)
    (hF : Monotone F) : CompactlySupportedContinuousMap X ℝ →ₚ[ℝ] ℝ :=
  { toLinearMap := F, monotone' := hF }

noncomputable def hillS293ScalarMeasure
    (F : CompactlySupportedContinuousMap X ℝ →ₗ[ℝ] ℝ) (hF : Monotone F) : Measure X :=
  RealRMK.rieszMeasure (hillS293PositiveFunctional F hF)

theorem hill_s293_scalar_integral (F : CompactlySupportedContinuousMap X ℝ →ₗ[ℝ] ℝ)
    (hF : Monotone F) (f : CompactlySupportedContinuousMap X ℝ) :
    ∫ x, f x ∂hillS293ScalarMeasure F hF = F f :=
  RealRMK.integral_rieszMeasure (hillS293PositiveFunctional F hF) f

theorem hill_s293_scalar_finite (F : CompactlySupportedContinuousMap X ℝ →ₗ[ℝ] ℝ)
    (hF : Monotone F) : IsFiniteMeasure (hillS293ScalarMeasure F hF) := by
  unfold hillS293ScalarMeasure
  infer_instance

theorem hill_s293_scalar_regular (F : CompactlySupportedContinuousMap X ℝ →ₗ[ℝ] ℝ)
    (hF : Monotone F) : (hillS293ScalarMeasure F hF).Regular := by
  unfold hillS293ScalarMeasure
  infer_instance

theorem hill_s293_scalar_unique (F : CompactlySupportedContinuousMap X ℝ →ₗ[ℝ] ℝ)
    (hF : Monotone F) (ν : Measure X) [ν.Regular]
    (h : ∀ f : CompactlySupportedContinuousMap X ℝ, ∫ x, f x ∂ν = F f) :
    ν = hillS293ScalarMeasure F hF := by
  let : (hillS293ScalarMeasure F hF).Regular := hill_s293_scalar_regular F hF
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  rw [h,hill_s293_scalar_integral]

end ScalarMeasure

section GraphModel
variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)

/-- A graph on L² is the actual pointwise multiplication relation.  Its
membership includes exactly the square-integrability domain restriction. -/
def HillS293MultiplicationGraph (a : Ω → ℂ) : Set (Lp ℂ 2 ν × Lp ℂ 2 ν) :=
  {p | ∀ᵐ t ∂ν, p.2 t = a t * p.1 t}

theorem hill_s293_multiplier_graph_single (a : Ω → ℂ) (x y z : Lp ℂ 2 ν)
    (hy : (x,y) ∈ HillS293MultiplicationGraph ν a)
    (hz : (x,z) ∈ HillS293MultiplicationGraph ν a) : y=z := by
  apply Lp.ext
  filter_upwards [hy,hz] with t ht hu
  exact ht.trans hu.symm

theorem hill_s293_multiplier_graph_domain (a : Ω → ℂ) (x : Lp ℂ 2 ν) :
    (∃ y, (x,y) ∈ HillS293MultiplicationGraph ν a) ↔ MemLp (fun t => a t*x t) 2 ν := by
  constructor
  · rintro ⟨y,hy⟩
    have hm : MemLp (fun t => y t) 2 ν := Lp.memLp y
    change ∀ᵐ t ∂ν, y t = a t * x t at hy
    exact (memLp_congr_ae hy).mp hm
  · intro h
    exact ⟨h.toLp _,h.coeFn_toLp⟩

theorem hill_s293_multiplier_graph_value (a : Ω → ℂ) (x : Lp ℂ 2 ν)
    (h : MemLp (fun t => a t*x t) 2 ν) (y : Lp ℂ 2 ν) :
    (x,y) ∈ HillS293MultiplicationGraph ν a ↔ y=h.toLp _ := by
  constructor
  · intro hy
    exact hill_s293_multiplier_graph_single ν a x y _ hy h.coeFn_toLp
  · rintro rfl
    exact h.coeFn_toLp

theorem hill_s293_multiplier_graph_add (a : Ω → ℂ) {x y u v : Lp ℂ 2 ν}
    (h : (x,y) ∈ HillS293MultiplicationGraph ν a)
    (k : (u,v) ∈ HillS293MultiplicationGraph ν a) :
    (x+u,y+v) ∈ HillS293MultiplicationGraph ν a := by
  filter_upwards [h,k,Lp.coeFn_add x u,Lp.coeFn_add y v] with t ht hu hx hy
  change (y+v : Lp ℂ 2 ν) t = a t*(x+u : Lp ℂ 2 ν) t
  rw [hx,hy,Pi.add_apply,Pi.add_apply,ht,hu,mul_add]

theorem hill_s293_multiplier_graph_smul (a : Ω → ℂ) (c : ℂ) {x y : Lp ℂ 2 ν}
    (h : (x,y) ∈ HillS293MultiplicationGraph ν a) :
    (c • x,c • y) ∈ HillS293MultiplicationGraph ν a := by
  filter_upwards [h,Lp.coeFn_smul c x,Lp.coeFn_smul c y] with t ht hx hy
  change (c • y : Lp ℂ 2 ν) t = a t*(c • x : Lp ℂ 2 ν) t
  rw [hx,hy,Pi.smul_apply,Pi.smul_apply,ht]
  change c*(a t*x t)=a t*(c*x t)
  ring

theorem hill_s293_multiplier_graph_zero (a : Ω → ℂ) :
    (0,0) ∈ HillS293MultiplicationGraph ν a := by
  filter_upwards [Lp.coeFn_zero ℂ 2 ν] with t ht
  change (0 : Lp ℂ 2 ν) t = a t*(0 : Lp ℂ 2 ν) t
  rw [ht,Pi.zero_apply,mul_zero]

noncomputable def hillS293GraphSubmodule (a : Ω → ℂ) : Submodule ℂ (Lp ℂ 2 ν × Lp ℂ 2 ν) where
  carrier := HillS293MultiplicationGraph ν a
  zero_mem' := hill_s293_multiplier_graph_zero ν a
  add_mem' := by
    rintro ⟨x,y⟩ ⟨u,v⟩ h k
    exact hill_s293_multiplier_graph_add ν a h k
  smul_mem' := by
    rintro c ⟨x,y⟩ h
    exact hill_s293_multiplier_graph_smul ν a c h

theorem hill_s293_bounded_graph (a : Ω → ℂ) (ha : Measurable a) (C : ℝ)
    (hC : 0≤C) (hb : ∀ t, ‖a t‖≤C) (x y : Lp ℂ 2 ν) :
    (x,y) ∈ HillS293MultiplicationGraph ν a ↔ y = hillBorelMultiplier ν a ha C hC hb x := by
  constructor
  · intro h
    exact hill_s293_multiplier_graph_single ν a x y _ h
      (hill_borel_multiplier_ae ν a ha C hC hb x)
  · rintro rfl
    exact hill_borel_multiplier_ae ν a ha C hC hb x

/-- The exact domain of a product is expressed by the intermediate L²
vector.  This is not a claim that all unbounded products have full domain. -/
theorem hill_s293_graph_product (a b : Ω → ℂ) (x y z : Lp ℂ 2 ν)
    (h : (x,y) ∈ HillS293MultiplicationGraph ν b)
    (k : (y,z) ∈ HillS293MultiplicationGraph ν a) :
    (x,z) ∈ HillS293MultiplicationGraph ν (fun t => a t*b t) := by
  change ∀ᵐ t ∂ν, z t = (a t*b t)*x t
  filter_upwards [h,k] with t ht hu
  rw [hu,ht,mul_assoc]

theorem hill_s293_graph_square (a : Ω → ℂ) (x y z : Lp ℂ 2 ν)
    (h : (x,y) ∈ HillS293MultiplicationGraph ν a)
    (k : (y,z) ∈ HillS293MultiplicationGraph ν a) :
    (x,z) ∈ HillS293MultiplicationGraph ν (fun t => a t^2) := by
  simpa only [pow_two] using hill_s293_graph_product ν a a x y z h k

theorem hill_s293_graph_ae_congr (a b : Ω → ℂ) (h : a =ᵐ[ν] b) :
    HillS293MultiplicationGraph ν a = HillS293MultiplicationGraph ν b := by
  ext p
  constructor
  · intro hp
    filter_upwards [hp,h] with t ht hu
    exact ht.trans (congrArg (fun c : ℂ => c*p.1 t) hu)
  · intro hp
    filter_upwards [hp,h] with t ht hu
    exact ht.trans (congrArg (fun c : ℂ => c*p.1 t) hu.symm)

/-- A bounded measurable cutoff commutes on the *actual* domain of every
unbounded multiplication graph. -/
theorem hill_s293_graph_cutoff (a b : Ω → ℂ) (hb : Measurable b) (C : ℝ)
    (hC : 0≤C) (hbb : ∀ t, ‖b t‖≤C) {x y : Lp ℂ 2 ν}
    (h : (x,y) ∈ HillS293MultiplicationGraph ν a) :
    (hillBorelMultiplier ν b hb C hC hbb x,hillBorelMultiplier ν b hb C hC hbb y) ∈
      HillS293MultiplicationGraph ν a := by
  filter_upwards [h,hill_borel_multiplier_ae ν b hb C hC hbb x,
    hill_borel_multiplier_ae ν b hb C hC hbb y] with t ht hx hy
  change hillBorelMultiplier ν b hb C hC hbb y t = a t*hillBorelMultiplier ν b hb C hC hbb x t
  rw [hx,hy,ht]
  ring

end GraphModel

section CayleyScalar
/-- Scalar Cayley transform and its inverse. -/
noncomputable def hillS293CayleyScalar (r : ℝ) : ℂ :=
  ((r:ℂ)+Complex.I)/((r:ℂ)-Complex.I)

theorem hill_s293_real_sub_I_ne (r : ℝ) : (r:ℂ)-Complex.I ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp at hi

theorem hill_s293_cayley_scalar_ne_one (r : ℝ) : hillS293CayleyScalar r ≠ 1 := by
  intro h
  have he := (div_eq_iff (hill_s293_real_sub_I_ne r)).mp h
  have hi := congrArg Complex.im he
  simp at hi
  norm_num at hi

theorem hill_s293_cayley_scalar_graph (r : ℝ) (x y : ℂ) :
    hillS293CayleyScalar r * (y-Complex.I*x) = y+Complex.I*x ↔ y=(r:ℂ)*x := by
  unfold hillS293CayleyScalar
  rw [div_mul_eq_mul_div,div_eq_iff (hill_s293_real_sub_I_ne r)]
  constructor
  · intro h
    have he : (2*Complex.I)*(y-(r:ℂ)*x)=0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by simp))
  · rintro rfl
    ring

theorem hill_s293_cayley_scalar_injective : Function.Injective hillS293CayleyScalar := by
  intro r s h
  have he : hillS293CayleyScalar r * ((s:ℂ)-Complex.I*1) = (s:ℂ)+Complex.I*1 := by
    rw [h]
    exact (hill_s293_cayley_scalar_graph s 1 (s:ℂ)).mpr (by simp)
  have hs := (hill_s293_cayley_scalar_graph r 1 (s:ℂ)).mp he
  simp only [mul_one] at hs
  exact_mod_cast hs.symm

end CayleyScalar

section ActualGraphTransfer
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)

/-- Exact transfer of a closed unbounded graph from a representation of
its bounded Cayley transform.  No domain condition is lost. -/
theorem hill_s293_cayley_model_graph {G : Submodule ℂ (H × H)} {M : H →L[ℂ] H}
    (hM : HillGraphInverse G Complex.I M) (U : H →L[ℂ] Lp ℂ 2 ν)
    (hU : Function.Injective U) (a : Ω → ℝ)
    (h : ∀ x : H, ∀ᵐ t ∂ν, U (hillCayley M x) t = hillS293CayleyScalar (a t)*U x t)
    (x y : H) : (x,y) ∈ G ↔ (U x,U y) ∈ HillS293MultiplicationGraph ν (fun t => (a t:ℂ)) := by
  rw [hill_cayley_graph_iff hM]
  constructor
  · intro hg
    have he : U (hillCayley M (y-Complex.I • x)) = U (y+Complex.I • x) := congrArg U hg
    have hh := h (y-Complex.I • x)
    rw [he,map_sub,map_smul,map_add,map_smul] at hh
    filter_upwards [hh,Lp.coeFn_sub (U y) (Complex.I • U x),Lp.coeFn_add (U y) (Complex.I • U x),
      Lp.coeFn_smul Complex.I (U x)] with t ht hs ha hc
    rw [hs,ha,Pi.add_apply,Pi.sub_apply,hc,Pi.smul_apply] at ht
    exact (hill_s293_cayley_scalar_graph (a t) (U x t) (U y t)).mp ht.symm
  · intro hg
    apply hU
    apply Lp.ext
    have hh := h (y-Complex.I • x)
    have he : U (y-Complex.I • x) = U y-Complex.I • U x := by rw [map_sub,map_smul]
    rw [he] at hh
    filter_upwards [hh,hg,Lp.coeFn_sub (U y) (Complex.I • U x),Lp.coeFn_add (U y) (Complex.I • U x),
      Lp.coeFn_smul Complex.I (U x)] with t ht hg hs ha hc
    rw [map_add,map_smul,ha,Pi.add_apply,hc,Pi.smul_apply]
    rw [hs,Pi.sub_apply,hc,Pi.smul_apply] at ht
    exact ht.trans ((hill_s293_cayley_scalar_graph (a t) (U x t) (U y t)).mpr hg)

/-- In the represented case the exact original graph domain is recovered
from the L² integrability of the unbounded spectral coordinate. -/
theorem hill_s293_cayley_model_domain {G : Submodule ℂ (H × H)} {M : H →L[ℂ] H}
    (hM : HillGraphInverse G Complex.I M) (U : H →L[ℂ] Lp ℂ 2 ν)
    (hU : Function.Bijective U) (a : Ω → ℝ)
    (h : ∀ x : H, ∀ᵐ t ∂ν, U (hillCayley M x) t = hillS293CayleyScalar (a t)*U x t)
    (x : H) : (∃ y, (x,y) ∈ G) ↔ MemLp (fun t => (a t:ℂ)*U x t) 2 ν := by
  rw [← hill_s293_multiplier_graph_domain ν (fun t => (a t:ℂ)) (U x)]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨U y,(hill_s293_cayley_model_graph ν hM U hU.1 a h x y).mp hy⟩
  · rintro ⟨z,hz⟩
    obtain ⟨y,rfl⟩ := hU.2 z
    exact ⟨y,(hill_s293_cayley_model_graph ν hM U hU.1 a h x y).mpr hz⟩

/-- All joint bounded Borel functions are operators on the original Hilbert
space once a common representation is obtained. -/
noncomputable def hillS293JointTransport (U : H →L[ℂ] Lp ℂ 2 ν)
    (W : Lp ℂ 2 ν →L[ℂ] H) (a b : Ω → ℝ) (ha : Measurable a) (hb : Measurable b)
    (f : ℝ × ℝ → ℂ) (hf : Measurable f) (C : ℝ) (hC : 0≤C) (h : ∀ p, ‖f p‖≤C) : H →L[ℂ] H :=
  W.comp ((hillBorelJointFunction ν a b ha hb f hf C hC h).comp U)

theorem hill_s293_joint_transport_ae (U : H →L[ℂ] Lp ℂ 2 ν)
    (W : Lp ℂ 2 ν →L[ℂ] H) (hUW : Function.RightInverse W U)
    (a b : Ω → ℝ) (ha : Measurable a) (hb : Measurable b)
    (f : ℝ × ℝ → ℂ) (hf : Measurable f) (C : ℝ) (hC : 0≤C) (h : ∀ p, ‖f p‖≤C) (x : H) :
    ∀ᵐ t ∂ν, U (hillS293JointTransport ν U W a b ha hb f hf C hC h x) t = f (a t,b t)*U x t := by
  change ∀ᵐ t ∂ν, U (W (hillBorelJointFunction ν a b ha hb f hf C hC h (U x))) t = _
  rw [hUW]
  exact hill_borel_joint_function_ae ν a b ha hb f hf C hC h (U x)

theorem hill_s293_joint_transport_commutes (U : H →L[ℂ] Lp ℂ 2 ν)
    (W : Lp ℂ 2 ν →L[ℂ] H) (hWU : Function.LeftInverse W U) (hUW : Function.RightInverse W U)
    (a b : Ω → ℝ) (ha : Measurable a) (hb : Measurable b)
    (f g : ℝ × ℝ → ℂ) (hf : Measurable f) (hg : Measurable g)
    (C D : ℝ) (hC : 0≤C) (hD : 0≤D) (h : ∀ p, ‖f p‖≤C) (k : ∀ p, ‖g p‖≤D) (x : H) :
    hillS293JointTransport ν U W a b ha hb f hf C hC h (hillS293JointTransport ν U W a b ha hb g hg D hD k x) =
    hillS293JointTransport ν U W a b ha hb g hg D hD k (hillS293JointTransport ν U W a b ha hb f hf C hC h x) := by
  apply hWU.injective
  apply Lp.ext
  filter_upwards [hill_s293_joint_transport_ae ν U W hUW a b ha hb f hf C hC h
      (hillS293JointTransport ν U W a b ha hb g hg D hD k x),
    hill_s293_joint_transport_ae ν U W hUW a b ha hb g hg D hD k x,
    hill_s293_joint_transport_ae ν U W hUW a b ha hb g hg D hD k
      (hillS293JointTransport ν U W a b ha hb f hf C hC h x),
    hill_s293_joint_transport_ae ν U W hUW a b ha hb f hf C hC h x] with t h1 h2 h3 h4
  rw [h1,h2,h3,h4]
  ring

end ActualGraphTransfer
end SAP

namespace SAP
/-! The cyclic construction below uses the actual Riesz--Markov measure
of a vector, the density of continuous functions in its L² space and the
extension of the orbit map.  No spectral resolution is assumed. -/
section CyclicSpectral
variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

noncomputable def hillS293RealLift (f : C(X,ℝ)) : C(X,ℂ) :=
  ⟨fun t => (f t : ℂ),Complex.continuous_ofReal.comp f.continuous⟩

noncomputable def hillS293VectorFunctional (Φ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H) :
    CompactlySupportedContinuousMap X ℝ →ₗ[ℝ] ℝ where
  toFun f := (inner ℂ v (Φ (hillS293RealLift f.toContinuousMap) v)).re
  map_add' f g := by
    have he : hillS293RealLift (f+g).toContinuousMap =
        hillS293RealLift f.toContinuousMap+hillS293RealLift g.toContinuousMap := by
      ext t
      change ((f t+g t:ℝ):ℂ) = (f t:ℂ)+(g t:ℂ)
      exact_mod_cast (rfl : (f t+g t:ℝ)=f t+g t)
    change (inner ℂ v (Φ (hillS293RealLift (f+g).toContinuousMap) v)).re = _
    rw [he,map_add]
    change (inner ℂ v (Φ (hillS293RealLift f.toContinuousMap) v+
      Φ (hillS293RealLift g.toContinuousMap) v)).re = _
    rw [inner_add_right,Complex.add_re]
  map_smul' r f := by
    have he : hillS293RealLift (r • f).toContinuousMap =
        (r:ℂ) • hillS293RealLift f.toContinuousMap := by
      ext t
      change ((r*f t:ℝ):ℂ)=(r:ℂ)*(f t:ℂ)
      exact_mod_cast (rfl : (r*f t:ℝ)=r*f t)
    change (inner ℂ v (Φ (hillS293RealLift (r • f).toContinuousMap) v)).re = _
    rw [he,map_smul]
    change (inner ℂ v ((r:ℂ) • Φ (hillS293RealLift f.toContinuousMap) v)).re =
      r*(inner ℂ v (Φ (hillS293RealLift f.toContinuousMap) v)).re
    rw [inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem hill_s293_real_inner_square (A : H →L[ℂ] H) (v : H) :
    (inner ℂ v ((star A * A) v)).re=‖A v‖^2 := by
  change (inner ℂ v (A.adjoint (A v))).re=‖A v‖^2
  rw [ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]
  change ((↑‖A v‖ : ℂ)^2).re=‖A v‖^2
  rw [← Complex.ofReal_pow]
  rfl

omit [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem hill_s293_vector_functional_nonnegative (Φ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H)
    (f : CompactlySupportedContinuousMap X ℝ) (hf : 0≤f) :
    0≤hillS293VectorFunctional Φ v f := by
  let g : C(X,ℂ) := ⟨fun t => (Real.sqrt (f t):ℂ),
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp f.continuous)⟩
  have he : hillS293RealLift f.toContinuousMap=star g*g := by
    ext t
    change (f t:ℂ)=star ((Real.sqrt (f t):ℝ):ℂ)*(Real.sqrt (f t):ℂ)
    rw [show star ((Real.sqrt (f t):ℝ):ℂ)=(Real.sqrt (f t):ℂ) by simp,
      ← Complex.ofReal_mul,← pow_two,Real.sq_sqrt (show 0≤f t from hf t)]
  change 0≤(inner ℂ v (Φ (hillS293RealLift f.toContinuousMap) v)).re
  rw [he,map_mul,map_star,hill_s293_real_inner_square]
  positivity

omit [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem hill_s293_vector_functional_monotone (Φ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H) :
    Monotone (hillS293VectorFunctional Φ v) := by
  intro f g h
  have hp := hill_s293_vector_functional_nonnegative Φ v (g-f) (sub_nonneg.mpr h)
  rw [map_sub] at hp
  exact sub_nonneg.mp hp

noncomputable def hillS293VectorMeasure (Φ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H) : Measure X :=
  hillS293ScalarMeasure (hillS293VectorFunctional Φ v) (hill_s293_vector_functional_monotone Φ v)

instance hillS293VectorMeasureFinite (Φ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H) :
    IsFiniteMeasure (hillS293VectorMeasure Φ v) :=
  hill_s293_scalar_finite _ _

instance hillS293VectorMeasureRegular (Φ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H) :
    (hillS293VectorMeasure Φ v).Regular :=
  hill_s293_scalar_regular _ _

theorem hill_s293_vector_measure_integral (Φ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H)
    (f : CompactlySupportedContinuousMap X ℝ) :
    ∫ t, f t ∂hillS293VectorMeasure Φ v = (inner ℂ v (Φ (hillS293RealLift f.toContinuousMap) v)).re :=
  hill_s293_scalar_integral _ _ f

noncomputable def hillS293Orbit (Φ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H) : C(X,ℂ) →ₗ[ℂ] H where
  toFun f := Φ f v
  map_add' f g := by rw [map_add]; rfl
  map_smul' c f := by rw [map_smul]; rfl

theorem hill_s293_orbit_square (Φ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H) (f : C(X,ℂ)) :
    ‖Φ f v‖^2=∫ t, ‖f t‖^2 ∂hillS293VectorMeasure Φ v := by
  let g : C(X,ℝ) := ⟨fun t => ‖f t‖^2,f.continuous.norm.pow 2⟩
  let k : CompactlySupportedContinuousMap X ℝ := CompactlySupportedContinuousMap.continuousMapEquiv g
  have hk : ∀ t, k t=‖f t‖^2 := fun t => CompactlySupportedContinuousMap.continuousMapEquiv_apply_toFun g t
  have he : hillS293RealLift k.toContinuousMap=star f*f := by
    ext t
    change (k t:ℂ)=star (f t)*f t
    rw [hk,mul_comm,show star (f t)=starRingEnd ℂ (f t) by rfl,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have h := hill_s293_vector_measure_integral Φ v k
  rw [he,map_mul,map_star,hill_s293_real_inner_square] at h
  rw [← h]
  exact integral_congr_ae (Filter.Eventually.of_forall hk)

noncomputable def hillS293ContinuousLp (Φ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H) :
    C(X,ℂ) →L[ℂ] Lp ℂ 2 (hillS293VectorMeasure Φ v) :=
  ContinuousMap.toLp 2 (hillS293VectorMeasure Φ v) ℂ

theorem hill_s293_continuous_lp_dense (Φ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H) :
    DenseRange (hillS293ContinuousLp Φ v) :=
  ContinuousMap.toLp_denseRange ℂ (hillS293VectorMeasure Φ v) ℂ (by norm_num)

theorem hill_s293_orbit_norm (Φ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H) (f : C(X,ℂ)) :
    ‖hillS293Orbit Φ v f‖=‖hillS293ContinuousLp Φ v f‖ := by
  have h := hill_s293_orbit_square Φ v f
  have hl := hill_borel_l2_norm_square (hillS293VectorMeasure Φ v) (hillS293ContinuousLp Φ v f)
  have he : (∫ t, ‖hillS293ContinuousLp Φ v f t‖^2 ∂hillS293VectorMeasure Φ v) =
      ∫ t, ‖f t‖^2 ∂hillS293VectorMeasure Φ v := by
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (hillS293VectorMeasure Φ v) f] with t ht
    change hillS293ContinuousLp Φ v f t=f t at ht
    rw [ht]
  rw [he] at hl
  change ‖hillS293Orbit Φ v f‖^2 = _ at h
  nlinarith [norm_nonneg (hillS293Orbit Φ v f),norm_nonneg (hillS293ContinuousLp Φ v f)]

/-- Extend the concrete orbit map using the density of continuous functions in
L² of the constructed vector measure, not a postulated unitary representation. -/
noncomputable def hillS293Cyclic (Φ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H) :
    Lp ℂ 2 (hillS293VectorMeasure Φ v) →L[ℂ] H :=
  (hillS293Orbit Φ v).extendOfNorm (hillS293ContinuousLp Φ v).toLinearMap

theorem hill_s293_cyclic_on_continuous (Φ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H) (f : C(X,ℂ)) :
    hillS293Cyclic Φ v (hillS293ContinuousLp Φ v f)=Φ f v := by
  exact LinearMap.extendOfNorm_eq (f:=hillS293Orbit Φ v) (e:=(hillS293ContinuousLp Φ v).toLinearMap) (hill_s293_continuous_lp_dense Φ v)
    ⟨1,fun g => by
      change ‖hillS293Orbit Φ v g‖ ≤ 1 * ‖hillS293ContinuousLp Φ v g‖
      rw [hill_s293_orbit_norm Φ v g,one_mul]⟩ f

theorem hill_s293_cyclic_norm (Φ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H)
    (z : Lp ℂ 2 (hillS293VectorMeasure Φ v)) : ‖hillS293Cyclic Φ v z‖=‖z‖ := by
  have hc : IsClosed {z : Lp ℂ 2 (hillS293VectorMeasure Φ v) | ‖hillS293Cyclic Φ v z‖=‖z‖} :=
    isClosed_eq (hillS293Cyclic Φ v).continuous.norm continuous_norm
  have hs : Set.range (hillS293ContinuousLp Φ v) ⊆ {z | ‖hillS293Cyclic Φ v z‖=‖z‖} := by
    rintro _ ⟨f,rfl⟩
    change ‖hillS293Cyclic Φ v (hillS293ContinuousLp Φ v f)‖=‖hillS293ContinuousLp Φ v f‖
    rw [hill_s293_cyclic_on_continuous]
    exact hill_s293_orbit_norm Φ v f
  exact closure_minimal hs hc (hill_s293_continuous_lp_dense Φ v z)

noncomputable def hillS293CyclicIsometry (Φ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H) :
    Lp ℂ 2 (hillS293VectorMeasure Φ v) →ₗᵢ[ℂ] H :=
  { toLinearMap := (hillS293Cyclic Φ v).toLinearMap, norm_map' := hill_s293_cyclic_norm Φ v }

theorem hill_s293_cyclic_inner (Φ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H)
    (x y : Lp ℂ 2 (hillS293VectorMeasure Φ v)) :
    inner ℂ (hillS293Cyclic Φ v x) (hillS293Cyclic Φ v y)=inner ℂ x y :=
  (hillS293CyclicIsometry Φ v).inner_map_map x y

theorem hill_s293_cyclic_one (Φ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H) :
    hillS293Cyclic Φ v (hillS293ContinuousLp Φ v 1)=v := by
  rw [hill_s293_cyclic_on_continuous,map_one]
  rfl

theorem hill_s293_continuous_multiplier (Φ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H)
    (f g : C(X,ℂ)) (C : ℝ) (hC : 0≤C) (hf : ∀ t, ‖f t‖≤C) :
    hillBorelMultiplier (hillS293VectorMeasure Φ v) f f.continuous.measurable C hC hf
      (hillS293ContinuousLp Φ v g)=hillS293ContinuousLp Φ v (f*g) := by
  apply Lp.ext
  filter_upwards [hill_borel_multiplier_ae (hillS293VectorMeasure Φ v) f f.continuous.measurable C hC hf
      (hillS293ContinuousLp Φ v g),
    ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (hillS293VectorMeasure Φ v) g,
    ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (hillS293VectorMeasure Φ v) (f*g)] with t h1 h2 h3
  change hillS293ContinuousLp Φ v g t=g t at h2
  change hillS293ContinuousLp Φ v (f*g) t=f t*g t at h3
  rw [h1,h2,h3]

theorem hill_s293_cyclic_intertwines (Φ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H)
    (f : C(X,ℂ)) (C : ℝ) (hC : 0≤C) (hf : ∀ t, ‖f t‖≤C)
    (z : Lp ℂ 2 (hillS293VectorMeasure Φ v)) :
    Φ f (hillS293Cyclic Φ v z)=hillS293Cyclic Φ v
      (hillBorelMultiplier (hillS293VectorMeasure Φ v) f f.continuous.measurable C hC hf z) := by
  let J := hillS293Cyclic Φ v
  let M := hillBorelMultiplier (hillS293VectorMeasure Φ v) f f.continuous.measurable C hC hf
  have hc : IsClosed {z | Φ f (J z)=J (M z)} :=
    isClosed_eq ((Φ f).continuous.comp J.continuous) (J.continuous.comp M.continuous)
  have hs : Set.range (hillS293ContinuousLp Φ v) ⊆ {z | Φ f (J z)=J (M z)} := by
    rintro _ ⟨g,rfl⟩
    change Φ f (J (hillS293ContinuousLp Φ v g))=J (M (hillS293ContinuousLp Φ v g))
    dsimp only [J,M]
    rw [hill_s293_cyclic_on_continuous,hill_s293_continuous_multiplier,
      hill_s293_cyclic_on_continuous,map_mul]
    rfl
  exact closure_minimal hs hc (hill_s293_continuous_lp_dense Φ v z)

end CyclicSpectral

section StrongConstruction
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Construct a bounded linear operator from pointwise norm convergence of a
uniformly bounded sequence of actual bounded linear operators. -/
theorem hill_s293_strong_operator_exists (F : ℕ → H →L[ℂ] H) (l : H → H) (C : ℝ)
    (hb : ∀ n x, ‖F n x‖≤C*‖x‖) (hl : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (l x))) :
    ∃ A : H →L[ℂ] H, (∀ x, A x=l x) ∧ ∀ x, ‖A x‖≤C*‖x‖ := by
  let T : H →ₗ[ℂ] H := {
    toFun := l
    map_add' := by
      intro x y
      exact tendsto_nhds_unique (hl (x+y)) (by simpa only [map_add] using (hl x).add (hl y))
    map_smul' := by
      intro c x
      exact tendsto_nhds_unique (hl (c • x))
        (by simpa only [map_smul, RingHom.id_apply] using (tendsto_const_nhds (x:=c)).smul (hl x)) }
  have ht : ∀ x, ‖T x‖≤C*‖x‖ := by
    intro x
    exact le_of_tendsto ((hl x).norm) (Filter.Eventually.of_forall (fun n => hb n x))
  exact ⟨T.mkContinuous C ht,fun _ => rfl,ht⟩

end StrongConstruction

section BorelLimit
variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)

theorem hill_s293_indicator_bound (s : Set Ω) (hs : MeasurableSet s) (z : Lp ℂ 2 ν) :
    ‖hillBorelIndicator ν s hs z‖≤‖z‖ := by
  rw [← one_mul ‖z‖]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hill_borel_indicator_ae ν s hs z] with t ht
  rw [ht,one_mul]
  by_cases h : t∈s <;> simp [Set.indicator,h]

theorem hill_s293_multiplier_bound (f : Ω → ℂ) (hf : Measurable f) (C : ℝ) (hC : 0≤C)
    (hb : ∀ t, ‖f t‖≤C) (z : Lp ℂ 2 ν) :
    ‖hillBorelMultiplier ν f hf C hC hb z‖≤C*‖z‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hill_borel_multiplier_ae ν f hf C hC hb z] with t ht
  rw [ht,norm_mul]
  exact mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _)

/-- Actual L² dominated convergence for bounded measurable multipliers
with eventual pointwise equality to an indicator.  This includes the
continuous distance cutoffs of every closed set of a metric space. -/
theorem hill_s293_multiplier_indicator_limit (f : ℕ → Ω → ℂ) (hf : ∀ n, Measurable (f n))
    (hb : ∀ n t, ‖f n t‖≤1) (s : Set Ω) (hs : MeasurableSet s)
    (he : ∀ t, ∀ᶠ n in atTop, f n t=s.indicator (fun _ => (1:ℂ)) t) (x : Lp ℂ 2 ν) :
    Tendsto (fun n => hillBorelMultiplier ν (f n) (hf n) 1 zero_le_one (hb n) x) atTop
      (𝓝 (hillBorelIndicator ν s hs x)) := by
  classical
  let d : ℕ → Ω → ℂ := fun n t => f n t*x t-s.indicator x t
  let y : ℕ → Lp ℂ 2 ν := fun n => hillBorelMultiplier ν (f n) (hf n) 1 zero_le_one (hb n) x-
    hillBorelIndicator ν s hs x
  have hd (n : ℕ) : MemLp (d n) 2 ν :=
    (hill_borel_multiplier_mem ν (f n) (hf n) 1 zero_le_one (hb n) x).sub
      (MemLp.indicator hs.nullMeasurableSet (Lp.memLp x))
  have hAE (n : ℕ) : ∀ᵐ t ∂ν, y n t=d n t := by
    filter_upwards [Lp.coeFn_sub (hillBorelMultiplier ν (f n) (hf n) 1 zero_le_one (hb n) x)
        (hillBorelIndicator ν s hs x),hill_borel_multiplier_ae ν (f n) (hf n) 1 zero_le_one (hb n) x,
        hill_borel_indicator_ae ν s hs x] with t h1 h2 h3
    simp only [y,d,h1,Pi.sub_apply,h2,h3]
  have hdom (n : ℕ) (t : Ω) : ‖d n t‖^2≤4*‖x t‖^2 := by
    have hi : ‖s.indicator x t‖≤‖x t‖ := by
      by_cases h : t∈s <;> simp [Set.indicator,h]
    have h : ‖d n t‖≤2*‖x t‖ := by
      calc
        ‖d n t‖ ≤ ‖f n t*x t‖+‖s.indicator x t‖ := norm_sub_le _ _
        _ ≤ 1*‖x t‖+‖x t‖ := by rw [norm_mul]; exact add_le_add (mul_le_mul_of_nonneg_right (hb n t) (norm_nonneg _)) hi
        _ = 2*‖x t‖ := by ring
    nlinarith [norm_nonneg (d n t),norm_nonneg (x t)]
  have hpt (t : Ω) : Tendsto (fun n => ‖d n t‖^2) atTop (𝓝 (0:ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [he t] with n hn
    by_cases ht : t∈s <;> simp [d,hn,Set.indicator,ht]
  have hi0 := (memLp_two_iff_integrable_sq_norm (Lp.memLp x).aestronglyMeasurable).mp (Lp.memLp x)
  have hi : Tendsto (fun n => ∫ t, ‖d n t‖^2 ∂ν) atTop (𝓝 (0:ℝ)) := by
    simpa using (tendsto_integral_of_dominated_convergence (μ:=ν) (fun t => 4*‖x t‖^2)
      (fun n => (hd n).aestronglyMeasurable.norm.pow 2) (hi0.const_mul 4)
      (fun n => Filter.Eventually.of_forall (fun t => by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact hdom n t))
      (Filter.Eventually.of_forall hpt))
  have hy (n : ℕ) : ‖y n‖^2=∫ t, ‖d n t‖^2 ∂ν := by
    rw [hill_borel_l2_norm_square]
    apply integral_congr_ae
    filter_upwards [hAE n] with t ht
    rw [ht]
  have hsquare : Tendsto (fun n => ‖y n‖^2) atTop (𝓝 (0:ℝ)) := by simpa only [hy] using hi
  have hn := Real.continuous_sqrt.continuousAt.tendsto.comp hsquare
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero,y] using hn

end BorelLimit
end SAP

namespace SAP
section ConstructedResolution
variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (Φ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H))

def HillS293GoodSet (s : Set X) (hs : MeasurableSet s) : Prop :=
  ∃ A : H →L[ℂ] H, ∀ v (z : Lp ℂ 2 (hillS293VectorMeasure Φ v)),
    A (hillS293Cyclic Φ v z) = hillS293Cyclic Φ v (hillBorelIndicator (hillS293VectorMeasure Φ v) s hs z)

theorem hill_s293_good_empty : HillS293GoodSet Φ ∅ MeasurableSet.empty := by
  refine ⟨0,fun v z => ?_⟩
  rw [hill_borel_indicator_empty]
  simp

theorem hill_s293_good_compl (s : Set X) (hs : MeasurableSet s) (h : HillS293GoodSet Φ s hs) :
    HillS293GoodSet Φ sᶜ hs.compl := by
  obtain ⟨A,hA⟩ := h
  refine ⟨ContinuousLinearMap.id ℂ H-A,fun v z => ?_⟩
  rw [hill_borel_indicator_compl]
  change hillS293Cyclic Φ v z-A (hillS293Cyclic Φ v z) =
    hillS293Cyclic Φ v (z-hillBorelIndicator (hillS293VectorMeasure Φ v) s hs z)
  rw [map_sub,hA]

set_option maxHeartbeats 4000000 in
/-- All closed sets admit projections by continuous distance cutoffs. -/
theorem hill_s293_good_closed (s : Set X) (hs : IsClosed s) : HillS293GoodSet Φ s hs.measurableSet := by
  classical
  by_cases hn : s.Nonempty
  · let f : ℕ → C(X,ℂ) := fun n => ⟨fun t => (↑(max 0 (1-(n:ℝ)*Metric.infDist t s)):ℂ),
      Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt s))))⟩
    have hb (n : ℕ) (t : X) : ‖f n t‖≤1 := by
      change ‖(↑(max 0 (1-(n:ℝ)*Metric.infDist t s)):ℂ)‖≤1
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _)]
      exact max_le (by norm_num) (by nlinarith [mul_nonneg (Nat.cast_nonneg n) (Metric.infDist_nonneg (x:=t) (s:=s))])
    have he (t : X) : ∀ᶠ n in atTop, f n t=s.indicator (fun _ => (1:ℂ)) t := by
      by_cases ht : t∈s
      · exact Filter.Eventually.of_forall (fun n => by simp [f,Metric.infDist_zero_of_mem ht,ht])
      · have hd : 0<Metric.infDist t s := (hs.notMem_iff_infDist_pos hn).mp ht
        obtain ⟨N,hN⟩ := exists_nat_gt (1 / Metric.infDist t s)
        filter_upwards [eventually_ge_atTop N] with n hnn
        have hc : (N:ℝ)≤(n:ℝ) := by exact_mod_cast hnn
        have hh : 1≤(n:ℝ)*Metric.infDist t s := (div_le_iff₀ hd).mp (le_trans hN.le hc)
        have hz : 1-(n:ℝ)*Metric.infDist t s≤0 := by linarith
        simp [f,max_eq_left hz,ht]
    let F : ℕ → H →L[ℂ] H := fun n => Φ (f n)
    let l : H → H := fun v => hillS293Cyclic Φ v (hillBorelIndicator (hillS293VectorMeasure Φ v) s hs.measurableSet (hillS293ContinuousLp Φ v 1))
    have hlim (v : H) (z : Lp ℂ 2 (hillS293VectorMeasure Φ v)) :
        Tendsto (fun n => F n (hillS293Cyclic Φ v z)) atTop
          (𝓝 (hillS293Cyclic Φ v (hillBorelIndicator (hillS293VectorMeasure Φ v) s hs.measurableSet z))) := by
      have h := (hillS293Cyclic Φ v).continuous.continuousAt.tendsto.comp
        (hill_s293_multiplier_indicator_limit (hillS293VectorMeasure Φ v) (fun n => f n) (fun n => (f n).continuous.measurable) hb s hs.measurableSet he z)
      have eq : (fun n => F n (hillS293Cyclic Φ v z)) = (fun n => hillS293Cyclic Φ v
        (hillBorelMultiplier (hillS293VectorMeasure Φ v) (f n) (f n).continuous.measurable 1 zero_le_one (hb n) z)) :=
        funext (fun n => hill_s293_cyclic_intertwines Φ v (f n) 1 zero_le_one (hb n) z)
      rw [eq]
      exact h
    have hl (v : H) : Tendsto (fun n => F n v) atTop (𝓝 (l v)) := by
      have h := hlim v (hillS293ContinuousLp Φ v 1)
      rw [hill_s293_cyclic_one] at h
      exact h
    have hbound (n : ℕ) (v : H) : ‖F n v‖≤1*‖v‖ := by
      let z := hillS293ContinuousLp Φ v 1
      have hz : hillS293Cyclic Φ v z=v := hill_s293_cyclic_one Φ v
      have hnorm : ‖z‖=‖v‖ := by rw [← hill_s293_cyclic_norm Φ v z,hz]
      calc
        ‖F n v‖ = ‖F n (hillS293Cyclic Φ v z)‖ := congrArg (fun x => ‖F n x‖) hz.symm
        _ = ‖hillS293Cyclic Φ v (hillBorelMultiplier (hillS293VectorMeasure Φ v) (f n) (f n).continuous.measurable 1 zero_le_one (hb n) z)‖ := by rw [show F n=Φ (f n) by rfl,hill_s293_cyclic_intertwines]
        _ = ‖hillBorelMultiplier (hillS293VectorMeasure Φ v) (f n) (f n).continuous.measurable 1 zero_le_one (hb n) z‖ := hill_s293_cyclic_norm Φ v _
        _ ≤ 1*‖z‖ := hill_s293_multiplier_bound _ _ _ _ _ _ _
        _ = 1*‖v‖ := by rw [hnorm]
    obtain ⟨A,hA,_⟩ := hill_s293_strong_operator_exists F l 1 hbound hl
    refine ⟨A,fun v z => ?_⟩
    rw [hA]
    exact tendsto_nhds_unique (hl (hillS293Cyclic Φ v z)) (hlim v z)
  · have he : s=∅ := Set.not_nonempty_iff_eq_empty.mp hn
    subst s
    exact hill_s293_good_empty Φ

set_option maxHeartbeats 4000000 in
theorem hill_s293_good_countable (s : ℕ → Set X) (hs : ∀ n, MeasurableSet (s n))
    (hd : Pairwise (fun n m => Disjoint (s n) (s m))) (hg : ∀ n, HillS293GoodSet Φ (s n) (hs n)) :
    HillS293GoodSet Φ (⋃ n,s n) (MeasurableSet.iUnion hs) := by
  classical
  choose A hA using hg
  let F : ℕ → H →L[ℂ] H := fun n => ∑ j ∈ Finset.range n,A j
  let l : H → H := fun v => hillS293Cyclic Φ v (hillBorelIndicator (hillS293VectorMeasure Φ v) (⋃ n,s n) (MeasurableSet.iUnion hs) (hillS293ContinuousLp Φ v 1))
  have hF (n : ℕ) (v : H) (z : Lp ℂ 2 (hillS293VectorMeasure Φ v)) :
      F n (hillS293Cyclic Φ v z) = hillS293Cyclic Φ v (hillBorelIndicator (hillS293VectorMeasure Φ v) (hillBorelPrefix s n) (hill_borel_prefix_measurable s hs n) z) := by
    rw [hill_borel_prefix_sum _ s hs hd z n,map_sum]
    change (∑ j ∈ Finset.range n,A j) (hillS293Cyclic Φ v z)=_
    rw [sum_apply]
    exact Finset.sum_congr rfl (fun j _ => hA j v z)
  have hlim (v : H) (z : Lp ℂ 2 (hillS293VectorMeasure Φ v)) :
      Tendsto (fun n => F n (hillS293Cyclic Φ v z)) atTop
        (𝓝 (hillS293Cyclic Φ v (hillBorelIndicator (hillS293VectorMeasure Φ v) (⋃ n,s n) (MeasurableSet.iUnion hs) z))) := by
    have h := (hillS293Cyclic Φ v).continuous.continuousAt.tendsto.comp
      (hill_borel_indicator_eventual (hillS293VectorMeasure Φ v) (hillBorelPrefix s) (⋃ n,s n)
        (hill_borel_prefix_measurable s hs) (MeasurableSet.iUnion hs) (hill_borel_prefix_eventual s) z)
    rw [show (fun n => F n (hillS293Cyclic Φ v z)) = _ from funext (fun n => hF n v z)]
    exact h
  have hl (v : H) : Tendsto (fun n => F n v) atTop (𝓝 (l v)) := by
    have h := hlim v (hillS293ContinuousLp Φ v 1)
    rw [hill_s293_cyclic_one] at h
    exact h
  have hb (n : ℕ) (v : H) : ‖F n v‖≤1*‖v‖ := by
    let z := hillS293ContinuousLp Φ v 1
    have hz : hillS293Cyclic Φ v z=v := hill_s293_cyclic_one Φ v
    have hnorm : ‖z‖=‖v‖ := by rw [← hill_s293_cyclic_norm Φ v z,hz]
    calc
      ‖F n v‖ = ‖F n (hillS293Cyclic Φ v z)‖ := congrArg (fun x => ‖F n x‖) hz.symm
      _ = ‖hillS293Cyclic Φ v (hillBorelIndicator (hillS293VectorMeasure Φ v) (hillBorelPrefix s n) (hill_borel_prefix_measurable s hs n) z)‖ := congrArg norm (hF n v z)
      _ = ‖hillBorelIndicator (hillS293VectorMeasure Φ v) (hillBorelPrefix s n) (hill_borel_prefix_measurable s hs n) z‖ := hill_s293_cyclic_norm Φ v _
      _ ≤ ‖z‖ := hill_s293_indicator_bound _ _ _ _
      _ = 1*‖v‖ := by rw [hnorm,one_mul]
  obtain ⟨B,hB,_⟩ := hill_s293_strong_operator_exists F l 1 hb hl
  refine ⟨B,fun v z => ?_⟩
  rw [hB]
  exact tendsto_nhds_unique (hl (hillS293Cyclic Φ v z)) (hlim v z)

/-- The entire Borel sigma algebra, not just the rectangle algebra. -/
theorem hill_s293_good_all (s : Set X) (hs : MeasurableSet s) : HillS293GoodSet Φ s hs := by
  classical
  have he : ‹MeasurableSpace X› = MeasurableSpace.generateFrom {s : Set X | IsClosed s} :=
    (BorelSpace.measurable_eq (α := X)).trans borel_eq_generateFrom_isClosed
  have hp : IsPiSystem {s : Set X | IsClosed s} := fun a ha b hb _ => ha.inter hb
  refine MeasurableSpace.induction_on_inter (C:=fun s hs => HillS293GoodSet Φ s hs) he hp ?_ ?_ ?_ ?_ s hs
  · exact hill_s293_good_empty Φ
  · exact fun s hs => hill_s293_good_closed Φ s hs
  · exact fun s hs h => hill_s293_good_compl Φ s hs h
  · exact fun s hd hs h => hill_s293_good_countable Φ s hs hd h

noncomputable def hillS293Projection (s : Set X) : H →L[ℂ] H := by
  classical
  exact if hs : MeasurableSet s then Classical.choose (hill_s293_good_all Φ s hs) else 0

theorem hill_s293_projection_model (s : Set X) (hs : MeasurableSet s) (v : H)
    (z : Lp ℂ 2 (hillS293VectorMeasure Φ v)) :
    hillS293Projection Φ s (hillS293Cyclic Φ v z)=hillS293Cyclic Φ v (hillBorelIndicator (hillS293VectorMeasure Φ v) s hs z) := by
  classical
  unfold hillS293Projection
  rw [dite_eq_left hs]
  exact Classical.choose_spec (hill_s293_good_all Φ s hs) v z

theorem hill_s293_projection_apply (s : Set X) (hs : MeasurableSet s) (v : H) :
    hillS293Projection Φ s v=hillS293Cyclic Φ v (hillBorelIndicator (hillS293VectorMeasure Φ v) s hs (hillS293ContinuousLp Φ v 1)) := by
  have h := hill_s293_projection_model Φ s hs v (hillS293ContinuousLp Φ v 1)
  rw [hill_s293_cyclic_one] at h
  exact h

theorem hill_s293_projection_empty : hillS293Projection Φ ∅=0 := by
  ext v
  rw [hill_s293_projection_apply Φ ∅ MeasurableSet.empty,hill_borel_indicator_empty]
  simp

theorem hill_s293_projection_univ : hillS293Projection Φ Set.univ=ContinuousLinearMap.id ℂ H := by
  ext v
  rw [hill_s293_projection_apply Φ Set.univ MeasurableSet.univ,hill_borel_indicator_univ]
  exact hill_s293_cyclic_one Φ v

theorem hill_s293_projection_compl (s : Set X) (hs : MeasurableSet s) :
    hillS293Projection Φ sᶜ=ContinuousLinearMap.id ℂ H-hillS293Projection Φ s := by
  ext v
  rw [hill_s293_projection_apply Φ sᶜ hs.compl,hill_borel_indicator_compl (hillS293VectorMeasure Φ v) s hs]
  change hillS293Cyclic Φ v ((hillS293ContinuousLp Φ v 1)-_) = v-hillS293Projection Φ s v
  rw [map_sub,hill_s293_cyclic_one,hill_s293_projection_apply Φ s hs]
  rfl

theorem hill_s293_projection_inter (s t : Set X) (hs : MeasurableSet s) (ht : MeasurableSet t) (v : H) :
    hillS293Projection Φ s (hillS293Projection Φ t v)=hillS293Projection Φ (s∩t) v := by
  rw [hill_s293_projection_apply Φ t ht,hill_s293_projection_model Φ s hs,hill_borel_indicator_inter]
  exact (hill_s293_projection_apply Φ (s∩t) (hs.inter ht) v).symm

theorem hill_s293_projection_countable (s : ℕ → Set X) (hd : Pairwise (fun n m => Disjoint (s n) (s m)))
    (hs : ∀ n, MeasurableSet (s n)) (v : H) :
    Tendsto (fun n => ∑ j ∈ Finset.range n,hillS293Projection Φ (s j) v) atTop
      (𝓝 (hillS293Projection Φ (⋃ j,s j) v)) := by
  let z := hillS293ContinuousLp Φ v 1
  have h := (hillS293Cyclic Φ v).continuous.continuousAt.tendsto.comp
    (hill_borel_indicator_countable (hillS293VectorMeasure Φ v) s hs hd z)
  have he (n : ℕ) : ∑ j ∈ Finset.range n,hillS293Projection Φ (s j) v =
      hillS293Cyclic Φ v (∑ j ∈ Finset.range n,hillBorelIndicator (hillS293VectorMeasure Φ v) (s j) (hs j) z) := by
    rw [map_sum]
    exact Finset.sum_congr rfl (fun j _ => hill_s293_projection_apply Φ (s j) (hs j) v)
  rw [hill_s293_projection_apply Φ (⋃ j,s j) (MeasurableSet.iUnion hs)]
  change Tendsto (fun n => hillS293Cyclic Φ v (∑ j ∈ Finset.range n, hillBorelIndicator (hillS293VectorMeasure Φ v) (s j) (hs j) z)) atTop
    (𝓝 (hillS293Cyclic Φ v (hillBorelIndicator (hillS293VectorMeasure Φ v) (⋃ j,s j) (MeasurableSet.iUnion hs) z))) at h
  simpa only [he] using h

noncomputable def hillS293Resolution : HillBorelResolution (H:=H) X where
  proj := hillS293Projection Φ
  empty := hill_s293_projection_empty Φ
  univ := hill_s293_projection_univ Φ
  compl := hill_s293_projection_compl Φ
  inter := hill_s293_projection_inter Φ
  countable := hill_s293_projection_countable Φ

theorem hill_s293_projection_contraction (s : Set X) (hs : MeasurableSet s) (v : H) :
    ‖hillS293Projection Φ s v‖≤‖v‖ := by
  rw [hill_s293_projection_apply Φ s hs,hill_s293_cyclic_norm]
  exact (hill_s293_indicator_bound _ _ _ _).trans_eq (by rw [← hill_s293_cyclic_norm Φ v (hillS293ContinuousLp Φ v 1),hill_s293_cyclic_one])

theorem hill_s293_projection_diagonal (s : Set X) (hs : MeasurableSet s) (v : H) :
    inner ℂ (hillS293Projection Φ s v) v=inner ℂ v (hillS293Projection Φ s v) := by
  let z := hillS293ContinuousLp Φ v 1
  let J := hillS293Cyclic Φ v
  let I := hillBorelIndicator (hillS293VectorMeasure Φ v) s hs
  have h : hillS293Projection Φ s v=J (I z) := hill_s293_projection_apply Φ s hs v
  have hz : J z=v := hill_s293_cyclic_one Φ v
  calc
    inner ℂ (hillS293Projection Φ s v) v = inner ℂ (J (I z)) (J z) := by rw [h,hz]
    _ = inner ℂ (I z) z := hill_s293_cyclic_inner Φ v _ _
    _ = inner ℂ z (I z) := hill_borel_indicator_symmetric _ _ _ _ _
    _ = inner ℂ (J z) (J (I z)) := (hill_s293_cyclic_inner Φ v _ _).symm
    _ = inner ℂ v (hillS293Projection Φ s v) := by rw [hz,h]

theorem hill_s293_projection_symmetric (s : Set X) (hs : MeasurableSet s) (x y : H) :
    inner ℂ (hillS293Projection Φ s x) y=inner ℂ x (hillS293Projection Φ s y) := by
  let P := hillS293Projection Φ s
  have hd (v : H) : inner ℂ (P v) v=inner ℂ v (P v) := hill_s293_projection_diagonal Φ s hs v
  have ha := hd (x+y)
  simp only [map_add,inner_add_left,inner_add_right] at ha
  have hb := hd (x+Complex.I • y)
  simp only [map_add,map_smul,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right] at hb
  rw [show starRingEnd ℂ Complex.I = -Complex.I by simp] at hb
  have hc : inner ℂ (P x) y+inner ℂ (P y) x=inner ℂ x (P y)+inner ℂ y (P x) := by
    linear_combination ha-hd x-hd y
  have he : Complex.I*(inner ℂ (P x) y-inner ℂ x (P y))-Complex.I*(inner ℂ (P y) x-inner ℂ y (P x))=0 := by
    linear_combination hb-hd x-hd y+Complex.I_sq*(inner ℂ (P y) y-inner ℂ y (P y))
  have hz : (2*Complex.I)*(inner ℂ (P x) y-inner ℂ x (P y))=0 := by linear_combination he+Complex.I*hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero))

end ConstructedResolution
end SAP

namespace SAP
section ActualJointResolution
set_option maxHeartbeats 4000000 in
/-- The compact Cayley resolution exists for the actual Hill and Lax graphs.
The coordinate identities and cyclic projection identities refer to the SAME
continuous calculus. No joint spectral representation is a premise. -/
theorem hill_s293_actual_joint_resolution {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hb : Ici (0:ℝ) ⊆ hillRealSpectrum hq) :
    ∃ (A : Finset ℝ) (m : ℕ) (P : ℝ → ℝ[X]) (hqs : HillSmooth q)
      (hf : ∀ j, HillSmooth (fun t => (P t).coeff j)),
      (∀ E, E∈A ↔ HillSimpleEdge hL hq hp E) ∧ A.card=2*m+1 ∧
      (∀ t, (P t).Monic ∧ (P t).natDegree=m) ∧
      let D := hillTestComplexCore
      let T := hillTestHermitianLax (hillTestLaxEnd m q P hqs hf)
      let K := hillSAPClosedCoreGraph D T
      let G := hillComplexL2Graph hq
      ∃ M N : HillComplexL2 →L[ℂ] HillComplexL2,
        HillGraphInverse G Complex.I M ∧ HillGraphInverse K Complex.I N ∧
        ∃ (s : Set (ℂ × ℂ)) (hs : IsCompact s),
          letI : CompactSpace s := isCompact_iff_compactSpace.mp hs
          ∃ Φ : C(s,ℂ) →⋆ₐ[ℂ] (HillComplexL2 →L[ℂ] HillComplexL2),
            Φ (hillS293Coord1 s)=hillCayley M ∧ Φ (hillS293Coord2 s)=hillCayley N ∧
            ∃ E : HillBorelResolution (H:=HillComplexL2) s,
              (∀ u, MeasurableSet u → ∀ x y, inner ℂ (E.proj u x) y=inner ℂ x (E.proj u y)) ∧
              (∀ (u : Set s) (hu : MeasurableSet u) (v : HillComplexL2)
                (z : Lp ℂ 2 (hillS293VectorMeasure Φ v)),
                E.proj u (hillS293Cyclic Φ v z)=hillS293Cyclic Φ v
                  (hillBorelIndicator (hillS293VectorMeasure Φ v) u hu z)) := by
  obtain ⟨A,m,P,hqs,hf,hA,hcard,hm,M,N,C,F,hM,hN,_,_,h1,h2,h3,h4,h5,h6,h7,_,_⟩ :=
    hill_s292_actual_cayley_pair hL hq hp hb
  obtain ⟨s,hs,Φ,hΦ1,hΦ2⟩ := hill_s293_unitary_joint_exists (hillCayley M) (hillCayley N)
    (hillCayleyBack C) (hillCayleyBack F) h1 h2 h3 h4 h5 h6 h7
  let : CompactSpace s := isCompact_iff_compactSpace.mp hs
  refine ⟨A,m,P,hqs,hf,hA,hcard,hm,M,N,hM,hN,s,hs,Φ,hΦ1,hΦ2,hillS293Resolution Φ,?_,?_⟩
  · exact hill_s293_projection_symmetric Φ
  · exact hill_s293_projection_model Φ

end ActualJointResolution
end SAP

#print axioms SAP.hill_s293_adjoint_inverse
#print axioms SAP.hill_s293_inverse_commutes
#print axioms SAP.hill_s293_star_commutes
#print axioms SAP.hill_s293_unitary_left
#print axioms SAP.hill_s293_unitary_right
#print axioms SAP.hill_s293_unitary_normal
#print axioms SAP.hill_s293_joint_left_mem
#print axioms SAP.hill_s293_joint_right_mem
#print axioms SAP.hill_s293_joint_closed
#print axioms SAP.hill_s293_joint_commutative
#print axioms SAP.hill_s293_continuous_joint_exists
#print axioms SAP.hill_s293_unitary_joint_exists
#print axioms SAP.hill_s293_scalar_integral
#print axioms SAP.hill_s293_scalar_finite
#print axioms SAP.hill_s293_scalar_regular
#print axioms SAP.hill_s293_scalar_unique
#print axioms SAP.hill_s293_multiplier_graph_single
#print axioms SAP.hill_s293_multiplier_graph_domain
#print axioms SAP.hill_s293_multiplier_graph_value
#print axioms SAP.hill_s293_multiplier_graph_add
#print axioms SAP.hill_s293_multiplier_graph_smul
#print axioms SAP.hill_s293_multiplier_graph_zero
#print axioms SAP.hill_s293_bounded_graph
#print axioms SAP.hill_s293_graph_product
#print axioms SAP.hill_s293_graph_square
#print axioms SAP.hill_s293_graph_ae_congr
#print axioms SAP.hill_s293_graph_cutoff
#print axioms SAP.hill_s293_real_sub_I_ne
#print axioms SAP.hill_s293_cayley_scalar_ne_one
#print axioms SAP.hill_s293_cayley_scalar_graph
#print axioms SAP.hill_s293_cayley_scalar_injective
#print axioms SAP.hill_s293_cayley_model_graph
#print axioms SAP.hill_s293_cayley_model_domain
#print axioms SAP.hill_s293_joint_transport_ae
#print axioms SAP.hill_s293_joint_transport_commutes
#print axioms SAP.hill_s293_real_inner_square
#print axioms SAP.hill_s293_vector_functional_nonnegative
#print axioms SAP.hill_s293_vector_functional_monotone
#print axioms SAP.hill_s293_vector_measure_integral
#print axioms SAP.hill_s293_orbit_square
#print axioms SAP.hill_s293_continuous_lp_dense
#print axioms SAP.hill_s293_orbit_norm
#print axioms SAP.hill_s293_cyclic_on_continuous
#print axioms SAP.hill_s293_cyclic_norm
#print axioms SAP.hill_s293_cyclic_inner
#print axioms SAP.hill_s293_cyclic_one
#print axioms SAP.hill_s293_continuous_multiplier
#print axioms SAP.hill_s293_cyclic_intertwines
#print axioms SAP.hill_s293_strong_operator_exists
#print axioms SAP.hill_s293_indicator_bound
#print axioms SAP.hill_s293_multiplier_bound
#print axioms SAP.hill_s293_multiplier_indicator_limit
#print axioms SAP.hill_s293_good_empty
#print axioms SAP.hill_s293_good_compl
#print axioms SAP.hill_s293_good_closed
#print axioms SAP.hill_s293_good_countable
#print axioms SAP.hill_s293_good_all
#print axioms SAP.hill_s293_projection_model
#print axioms SAP.hill_s293_projection_apply
#print axioms SAP.hill_s293_projection_empty
#print axioms SAP.hill_s293_projection_univ
#print axioms SAP.hill_s293_projection_compl
#print axioms SAP.hill_s293_projection_inter
#print axioms SAP.hill_s293_projection_countable
#print axioms SAP.hill_s293_projection_contraction
#print axioms SAP.hill_s293_projection_diagonal
#print axioms SAP.hill_s293_projection_symmetric
#print axioms SAP.hill_s293_actual_joint_resolution


/-! S294. Borel integration via the cyclic measures constructed in S293.
The bounded calculus is obtained by simple functions and strong convergence.
The unbounded calculus is its closed graph, not a postulated spectral model. -/
namespace SAP
section S294Borel
variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (Φ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H))

/-- The operator acts as the given multiplier in every constructed cyclic space. -/
def HillS294Rep (f : X → ℂ) (A : H →L[ℂ] H) : Prop :=
  ∀ v (z : Lp ℂ 2 (hillS293VectorMeasure Φ v)),
    ∃ w : Lp ℂ 2 (hillS293VectorMeasure Φ v),
      A (hillS293Cyclic Φ v z)=hillS293Cyclic Φ v w ∧
      (z,w) ∈ HillS293MultiplicationGraph (hillS293VectorMeasure Φ v) f

theorem hill_s294_rep_unique {f : X → ℂ} {A B : H →L[ℂ] H}
    (hA : HillS294Rep Φ f A) (hB : HillS294Rep Φ f B) : A=B := by
  ext v
  let z := hillS293ContinuousLp Φ v 1
  obtain ⟨a,ha,hfa⟩ := hA v z
  obtain ⟨b,hb,hfb⟩ := hB v z
  have hab := hill_s293_multiplier_graph_single _ f z a b hfa hfb
  rw [hill_s293_cyclic_one] at ha hb
  rw [ha,hb,hab]

theorem hill_s294_rep_congr {f g : X → ℂ} {A : H →L[ℂ] H}
    (hA : HillS294Rep Φ f A) (hfg : ∀ v : H, f =ᵐ[hillS293VectorMeasure Φ v] g) :
    HillS294Rep Φ g A := by
  intro v z
  obtain ⟨w,hw,h⟩ := hA v z
  refine ⟨w,hw,?_⟩
  rw [← hill_s293_graph_ae_congr _ f g (hfg v)]
  exact h

theorem hill_s294_rep_zero : HillS294Rep Φ (fun _ => 0) 0 := by
  intro v z
  refine ⟨0,by simp,?_⟩
  filter_upwards [Lp.coeFn_zero ℂ 2 (hillS293VectorMeasure Φ v)] with t ht
  change (0 : Lp ℂ 2 (hillS293VectorMeasure Φ v)) t = 0*z t
  rw [ht,Pi.zero_apply,zero_mul]

theorem hill_s294_rep_one : HillS294Rep Φ (fun _ => 1) (ContinuousLinearMap.id ℂ H) := by
  intro v z
  refine ⟨z,rfl,?_⟩
  change ∀ᵐ t ∂hillS293VectorMeasure Φ v, z t = 1 * z t
  exact Filter.Eventually.of_forall (fun t => (one_mul (z t)).symm)

theorem hill_s294_rep_add {f g : X → ℂ} {A B : H →L[ℂ] H}
    (hA : HillS294Rep Φ f A) (hB : HillS294Rep Φ g B) :
    HillS294Rep Φ (fun t => f t+g t) (A+B) := by
  intro v z
  obtain ⟨a,ha,hfa⟩ := hA v z
  obtain ⟨b,hb,hfb⟩ := hB v z
  refine ⟨a+b,?_,?_⟩
  · change A (hillS293Cyclic Φ v z)+B (hillS293Cyclic Φ v z)=_
    rw [ha,hb,map_add]
  · filter_upwards [hfa,hfb,Lp.coeFn_add a b] with t ht hu hv
    rw [hv,Pi.add_apply,ht,hu,add_mul]

theorem hill_s294_rep_smul {f : X → ℂ} {A : H →L[ℂ] H}
    (hA : HillS294Rep Φ f A) (c : ℂ) :
    HillS294Rep Φ (fun t => c*f t) (c • A) := by
  intro v z
  obtain ⟨a,ha,hfa⟩ := hA v z
  refine ⟨c • a,?_,?_⟩
  · change c • A (hillS293Cyclic Φ v z)=_
    rw [ha,map_smul]
  · filter_upwards [hfa,Lp.coeFn_smul c a] with t ht hu
    rw [hu,Pi.smul_apply,ht]
    change c*(f t*z t)=(c*f t)*z t
    ring

theorem hill_s294_rep_sub {f g : X → ℂ} {A B : H →L[ℂ] H}
    (hA : HillS294Rep Φ f A) (hB : HillS294Rep Φ g B) :
    HillS294Rep Φ (fun t => f t-g t) (A-B) := by
  have h := hill_s294_rep_add Φ hA (hill_s294_rep_smul Φ hB (-1))
  simpa only [neg_one_mul,neg_one_smul,sub_eq_add_neg] using h

theorem hill_s294_rep_mul {f g : X → ℂ} {A B : H →L[ℂ] H}
    (hA : HillS294Rep Φ f A) (hB : HillS294Rep Φ g B) :
    HillS294Rep Φ (fun t => f t*g t) (A.comp B) := by
  intro v z
  obtain ⟨b,hb,hfb⟩ := hB v z
  obtain ⟨a,ha,hfa⟩ := hA v b
  refine ⟨a,?_,hill_s293_graph_product _ f g z b a hfb hfa⟩
  change A (B (hillS293Cyclic Φ v z))=_
  rw [hb,ha]

theorem hill_s294_rep_commute {f g : X → ℂ} {A B : H →L[ℂ] H}
    (hA : HillS294Rep Φ f A) (hB : HillS294Rep Φ g B) : A.comp B=B.comp A := by
  apply hill_s294_rep_unique Φ (hill_s294_rep_mul Φ hA hB)
  exact hill_s294_rep_congr Φ (hill_s294_rep_mul Φ hB hA)
    (fun _ => Filter.Eventually.of_forall (fun t => mul_comm _ _))

theorem hill_s294_rep_sum {ι : Type*} (s : Finset ι) (f : ι → X → ℂ)
    (A : ι → H →L[ℂ] H) (h : ∀ i ∈ s, HillS294Rep Φ (f i) (A i)) :
    HillS294Rep Φ (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hill_s294_rep_zero Φ
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact hill_s294_rep_add Φ (h i (Finset.mem_insert_self i s))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem hill_s294_rep_indicator (s : Set X) (hs : MeasurableSet s) :
    HillS294Rep Φ (s.indicator (fun _ => (1:ℂ))) (hillS293Projection Φ s) := by
  intro v z
  refine ⟨hillBorelIndicator (hillS293VectorMeasure Φ v) s hs z,
    hill_s293_projection_model Φ s hs v z,?_⟩
  filter_upwards [hill_borel_indicator_ae (hillS293VectorMeasure Φ v) s hs z] with t ht
  change hillBorelIndicator (hillS293VectorMeasure Φ v) s hs z t=
    s.indicator (fun _ => (1:ℂ)) t*z t
  rw [ht]
  by_cases h : t∈s <;> simp [Set.indicator,h]

theorem hill_s294_rep_continuous (f : C(X,ℂ)) : HillS294Rep Φ f (Φ f) := by
  have hb (t : X) : ‖f t‖≤‖f‖ := ContinuousMap.norm_coe_le_norm f t
  intro v z
  refine ⟨hillBorelMultiplier (hillS293VectorMeasure Φ v) f f.continuous.measurable ‖f‖
    (norm_nonneg _) hb z,hill_s293_cyclic_intertwines Φ v f ‖f‖ (norm_nonneg _) hb z,?_⟩
  exact hill_borel_multiplier_ae _ _ _ _ _ _ _

theorem hill_s294_rep_simple (f : SimpleFunc X ℂ) :
    ∃ A : H →L[ℂ] H, HillS294Rep Φ f A := by
  classical
  let s (c : ℂ) := f ⁻¹' ({c} : Set ℂ)
  let a (c : ℂ) : X → ℂ := fun t => c*(s c).indicator (fun _ => (1:ℂ)) t
  let A (c : ℂ) := c • hillS293Projection Φ (s c)
  have h (c : ℂ) : HillS294Rep Φ (a c) (A c) :=
    hill_s294_rep_smul Φ (hill_s294_rep_indicator Φ (s c) (f.measurableSet_preimage _)) c
  have he (t : X) : (∑ c ∈ f.range, a c t)=f t := by
    have ht : f t ∈ f.range := SimpleFunc.mem_range_self f t
    rw [Finset.sum_eq_single (f t)]
    · simp [a,s,Set.indicator]
    · intro c _ hc
      have hn : f t ≠ c := Ne.symm hc
      simp [a,s,Set.indicator,hn]
    · exact fun hn => (hn ht).elim
  refine ⟨∑ c ∈ f.range, A c,?_⟩
  exact hill_s294_rep_congr Φ (hill_s294_rep_sum Φ f.range a A (fun c _ => h c))
    (fun _ => Filter.Eventually.of_forall he)

theorem hill_s294_rep_bounded_model {f : X → ℂ} {A : H →L[ℂ] H}
    (hA : HillS294Rep Φ f A) (hf : Measurable f) (C : ℝ) (hC : 0≤C)
    (hb : ∀ t, ‖f t‖≤C) (v : H) (z : Lp ℂ 2 (hillS293VectorMeasure Φ v)) :
    A (hillS293Cyclic Φ v z)=hillS293Cyclic Φ v
      (hillBorelMultiplier (hillS293VectorMeasure Φ v) f hf C hC hb z) := by
  obtain ⟨w,hw,hfw⟩ := hA v z
  rw [hw,(hill_s293_bounded_graph _ f hf C hC hb z w).mp hfw]

theorem hill_s294_rep_bound {f : X → ℂ} {A : H →L[ℂ] H}
    (hA : HillS294Rep Φ f A) (hf : Measurable f) (C : ℝ) (hC : 0≤C)
    (hb : ∀ t, ‖f t‖≤C) (v : H) : ‖A v‖≤C*‖v‖ := by
  let z := hillS293ContinuousLp Φ v 1
  have hz : hillS293Cyclic Φ v z=v := hill_s293_cyclic_one Φ v
  have hn : ‖z‖=‖v‖ := by rw [← hill_s293_cyclic_norm Φ v z,hz]
  calc
    ‖A v‖ = ‖A (hillS293Cyclic Φ v z)‖ := by rw [hz]
    _ = ‖hillS293Cyclic Φ v (hillBorelMultiplier (hillS293VectorMeasure Φ v) f hf C hC hb z)‖ := by
      rw [hill_s294_rep_bounded_model Φ hA hf C hC hb]
    _ = ‖hillBorelMultiplier (hillS293VectorMeasure Φ v) f hf C hC hb z‖ := hill_s293_cyclic_norm Φ v _
    _ ≤ C*‖z‖ := hill_s293_multiplier_bound _ _ _ _ _ _ _
    _ = C*‖v‖ := by rw [hn]

end S294Borel

section S294Dominated
variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)

set_option maxHeartbeats 4000000 in
/-- Dominated convergence for arbitrary uniformly bounded measurable
multipliers, not just characteristic functions. -/
theorem hill_s294_multiplier_limit (f : ℕ → Ω → ℂ) (g : Ω → ℂ)
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g) (C : ℝ) (hC : 0≤C)
    (hb : ∀ n t, ‖f n t‖≤C) (hc : ∀ t, ‖g t‖≤C)
    (he : ∀ᵐ t ∂ν, Tendsto (fun n => f n t) atTop (𝓝 (g t))) (x : Lp ℂ 2 ν) :
    Tendsto (fun n => hillBorelMultiplier ν (f n) (hf n) C hC (hb n) x) atTop
      (𝓝 (hillBorelMultiplier ν g hg C hC hc x)) := by
  let d : ℕ → Ω → ℂ := fun n t => f n t*x t-g t*x t
  let y : ℕ → Lp ℂ 2 ν := fun n => hillBorelMultiplier ν (f n) (hf n) C hC (hb n) x-
    hillBorelMultiplier ν g hg C hC hc x
  have hd (n : ℕ) : MemLp (d n) 2 ν :=
    (hill_borel_multiplier_mem ν (f n) (hf n) C hC (hb n) x).sub
      (hill_borel_multiplier_mem ν g hg C hC hc x)
  have hAE (n : ℕ) : ∀ᵐ t ∂ν, y n t=d n t := by
    filter_upwards [Lp.coeFn_sub (hillBorelMultiplier ν (f n) (hf n) C hC (hb n) x)
        (hillBorelMultiplier ν g hg C hC hc x),hill_borel_multiplier_ae ν (f n) (hf n) C hC (hb n) x,
        hill_borel_multiplier_ae ν g hg C hC hc x] with t h1 h2 h3
    simp only [y,d,h1,Pi.sub_apply,h2,h3]
  have hdom (n : ℕ) (t : Ω) : ‖d n t‖^2≤(2*C)^2*‖x t‖^2 := by
    have h : ‖d n t‖≤2*C*‖x t‖ := by
      calc
        ‖d n t‖ ≤ ‖f n t*x t‖+‖g t*x t‖ := norm_sub_le _ _
        _ ≤ C*‖x t‖+C*‖x t‖ := by
          simp only [norm_mul]
          exact add_le_add (mul_le_mul_of_nonneg_right (hb n t) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (hc t) (norm_nonneg _))
        _ = 2*C*‖x t‖ := by ring
    have hh := mul_le_mul h h (norm_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hC) (norm_nonneg _))
    nlinarith only [hh]
  have hpt : ∀ᵐ t ∂ν, Tendsto (fun n => ‖d n t‖^2) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [he] with t ht
    have hh := ((ht.mul tendsto_const_nhds).sub tendsto_const_nhds :
      Tendsto (fun n => f n t*x t-g t*x t) atTop (𝓝 (g t*x t-g t*x t)))
    rw [sub_self] at hh
    simpa only [d,norm_zero,zero_pow (by decide : (2:ℕ)≠0)] using hh.norm.pow 2
  have hi0 := (memLp_two_iff_integrable_sq_norm (Lp.memLp x).aestronglyMeasurable).mp (Lp.memLp x)
  have hi : Tendsto (fun n => ∫ t, ‖d n t‖^2 ∂ν) atTop (𝓝 (0:ℝ)) := by
    simpa using (tendsto_integral_of_dominated_convergence (μ:=ν) (fun t => (2*C)^2*‖x t‖^2)
      (fun n => (hd n).aestronglyMeasurable.norm.pow 2) (hi0.const_mul ((2*C)^2))
      (fun n => Filter.Eventually.of_forall (fun t => by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact hdom n t)) hpt)
  have hy (n : ℕ) : ‖y n‖^2=∫ t, ‖d n t‖^2 ∂ν := by
    rw [hill_borel_l2_norm_square]
    apply integral_congr_ae
    filter_upwards [hAE n] with t ht
    rw [ht]
  have hsquare : Tendsto (fun n => ‖y n‖^2) atTop (𝓝 (0:ℝ)) := by simpa only [hy] using hi
  have hn := Real.continuous_sqrt.continuousAt.tendsto.comp hsquare
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero,y] using hn

end S294Dominated

section S294BoundedExistence
variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (Φ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H))

set_option maxHeartbeats 6000000 in
/-- Every bounded Borel function has an actual operator on the original
Hilbert space. The proof constructs it from finite spectral sums. -/
theorem hill_s294_bounded_exists (f : X → ℂ) (hf : Measurable f) (C : ℝ)
    (hC : 0≤C) (hb : ∀ t, ‖f t‖≤C) :
    ∃ A : H →L[ℂ] H, HillS294Rep Φ f A := by
  classical
  let s := Metric.closedBall (0:ℂ) C
  have h0 : (0:ℂ)∈s := by simpa [s,Metric.mem_closedBall] using hC
  let g (n : ℕ) := SimpleFunc.approxOn f hf s 0 h0 n
  have hg (n : ℕ) : Measurable (g n : X → ℂ) := (g n).measurable
  have hbg (n : ℕ) (t : X) : ‖g n t‖≤C := by
    have h := SimpleFunc.approxOn_mem hf h0 n t
    simpa [s,Metric.mem_closedBall,dist_zero_right] using h
  have ht (t : X) : Tendsto (fun n => g n t) atTop (𝓝 (f t)) := by
    apply SimpleFunc.tendsto_approxOn hf h0
    apply subset_closure
    simpa [s,Metric.mem_closedBall,dist_zero_right] using hb t
  choose F hF using fun n => hill_s294_rep_simple Φ (g n)
  let l (v : H) := hillS293Cyclic Φ v (hillBorelMultiplier (hillS293VectorMeasure Φ v) f hf C hC hb
    (hillS293ContinuousLp Φ v 1))
  have hlim (v : H) (z : Lp ℂ 2 (hillS293VectorMeasure Φ v)) :
      Tendsto (fun n => F n (hillS293Cyclic Φ v z)) atTop
        (𝓝 (hillS293Cyclic Φ v (hillBorelMultiplier (hillS293VectorMeasure Φ v) f hf C hC hb z))) := by
    have h := (hillS293Cyclic Φ v).continuous.continuousAt.tendsto.comp
      (hill_s294_multiplier_limit (hillS293VectorMeasure Φ v) (fun n => g n) f hg hf C hC hbg hb
        (Filter.Eventually.of_forall ht) z)
    have he : (fun n => F n (hillS293Cyclic Φ v z))=(fun n => hillS293Cyclic Φ v
        (hillBorelMultiplier (hillS293VectorMeasure Φ v) (g n) (hg n) C hC (hbg n) z)) :=
      funext (fun n => hill_s294_rep_bounded_model Φ (hF n) (hg n) C hC (hbg n) v z)
    rw [he]
    exact h
  have hl (v : H) : Tendsto (fun n => F n v) atTop (𝓝 (l v)) := by
    have h := hlim v (hillS293ContinuousLp Φ v 1)
    rw [hill_s293_cyclic_one] at h
    exact h
  obtain ⟨A,hA,_⟩ := hill_s293_strong_operator_exists F l C
    (fun n v => hill_s294_rep_bound Φ (hF n) (hg n) C hC (hbg n) v) hl
  refine ⟨A,fun v z => ⟨hillBorelMultiplier (hillS293VectorMeasure Φ v) f hf C hC hb z,?_,?_⟩⟩
  · rw [hA]
    exact tendsto_nhds_unique (hl (hillS293Cyclic Φ v z)) (hlim v z)
  · exact hill_borel_multiplier_ae _ _ _ _ _ _ _

noncomputable def hillS294Bounded (f : X → ℂ) (hf : Measurable f) (C : ℝ)
    (hC : 0≤C) (hb : ∀ t, ‖f t‖≤C) : H →L[ℂ] H :=
  Classical.choose (hill_s294_bounded_exists Φ f hf C hC hb)

theorem hill_s294_bounded_rep (f : X → ℂ) (hf : Measurable f) (C : ℝ)
    (hC : 0≤C) (hb : ∀ t, ‖f t‖≤C) : HillS294Rep Φ f (hillS294Bounded Φ f hf C hC hb) :=
  Classical.choose_spec (hill_s294_bounded_exists Φ f hf C hC hb)

theorem hill_s294_bounded_independent (f : X → ℂ) (hf : Measurable f) (C D : ℝ)
    (hC : 0≤C) (hD : 0≤D) (hc : ∀ t, ‖f t‖≤C) (hd : ∀ t, ‖f t‖≤D) :
    hillS294Bounded Φ f hf C hC hc=hillS294Bounded Φ f hf D hD hd :=
  hill_s294_rep_unique Φ (hill_s294_bounded_rep Φ f hf C hC hc) (hill_s294_bounded_rep Φ f hf D hD hd)

theorem hill_s294_rep_injective {f : X → ℂ} {A : H →L[ℂ] H}
    (hA : HillS294Rep Φ f A) (hn : ∀ v : H, ∀ᵐ t ∂hillS293VectorMeasure Φ v, f t ≠ 0) :
    Function.Injective A := by
  have hz (v : H) (hv : A v=0) : v=0 := by
    let z := hillS293ContinuousLp Φ v 1
    obtain ⟨w,hw,hfw⟩ := hA v z
    rw [hill_s293_cyclic_one,hv] at hw
    have hw0 : w=0 := (hillS293CyclicIsometry Φ v).injective (by change hillS293Cyclic Φ v w = hillS293Cyclic Φ v 0; rw [← hw,map_zero])
    have hz0 : z=0 := by
      apply Lp.ext
      filter_upwards [hfw,hn v,Lp.coeFn_zero ℂ 2 (hillS293VectorMeasure Φ v)] with t ht ht0 hzero
      change w t=f t*z t at ht
      rw [hw0,hzero,Pi.zero_apply] at ht
      have hzt := (mul_eq_zero.mp ht.symm).resolve_left ht0
      exact hzt.trans (by rw [hzero,Pi.zero_apply])
    have h := hill_s293_cyclic_one Φ v
    change hillS293Cyclic Φ v z=v at h
    rw [hz0,map_zero] at h
    exact h.symm
  intro x y he
  apply sub_eq_zero.mp
  apply hz
  rw [map_sub,he,sub_self]

/-- Equality of represented operators determines the multiplier almost
surely in each of the actual vector measures. -/
theorem hill_s294_rep_ae_eq {f g : X → ℂ} {A : H →L[ℂ] H}
    (hA : HillS294Rep Φ f A) (hB : HillS294Rep Φ g A) (v : H) :
    f =ᵐ[hillS293VectorMeasure Φ v] g := by
  let z := hillS293ContinuousLp Φ v 1
  obtain ⟨a,ha,hfa⟩ := hA v z
  obtain ⟨b,hb,hfb⟩ := hB v z
  have he : a=b := (hillS293CyclicIsometry Φ v).injective (ha.symm.trans hb)
  filter_upwards [hfa,hfb,ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (hillS293VectorMeasure Φ v) (1:C(X,ℂ))] with t ht hu hz
  change z t=1 at hz
  change a t=f t*z t at ht
  change b t=g t*z t at hu
  rw [he,hz,mul_one] at ht
  rw [hz,mul_one] at hu
  exact ht.symm.trans hu

end S294BoundedExistence
end SAP

namespace SAP
section S294UnboundedScalar
variable {X : Type*} [MeasurableSpace X]

/-- The bounded pair (a,b) encodes an arbitrary finite complex multiplier
as a/b.  In particular b is nowhere zero, including at large |f|. -/
noncomputable def hillS294Scale (f : X → ℂ) (t : X) : ℂ := ((1+‖f t‖:ℝ):ℂ)⁻¹
noncomputable def hillS294Numerator (f : X → ℂ) (t : X) : ℂ := f t*hillS294Scale f t

omit [MeasurableSpace X] in
theorem hill_s294_scale_ne (f : X → ℂ) (t : X) : hillS294Scale f t≠0 := by
  unfold hillS294Scale
  apply inv_ne_zero
  exact_mod_cast (show (1+‖f t‖:ℝ)≠0 by positivity)

theorem hill_s294_scale_measurable (f : X → ℂ) (hf : Measurable f) :
    Measurable (hillS294Scale f) := by
  unfold hillS294Scale
  exact (Complex.continuous_ofReal.measurable.comp (measurable_const.add hf.norm)).inv

theorem hill_s294_numerator_measurable (f : X → ℂ) (hf : Measurable f) :
    Measurable (hillS294Numerator f) := hf.mul (hill_s294_scale_measurable f hf)

omit [MeasurableSpace X] in
theorem hill_s294_scale_bound (f : X → ℂ) (t : X) : ‖hillS294Scale f t‖≤1 := by
  unfold hillS294Scale
  rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤1+‖f t‖)]
  rw [inv_eq_one_div]
  exact (div_le_iff₀ (by positivity : 0<1+‖f t‖)).mpr (by linarith [norm_nonneg (f t)])

omit [MeasurableSpace X] in
theorem hill_s294_numerator_bound (f : X → ℂ) (t : X) : ‖hillS294Numerator f t‖≤1 := by
  unfold hillS294Numerator hillS294Scale
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤1+‖f t‖)]
  rw [← div_eq_mul_inv]
  exact (div_le_iff₀ (by positivity : 0<1+‖f t‖)).mpr (by linarith)

omit [MeasurableSpace X] in
theorem hill_s294_fraction_scalar (f : X → ℂ) (t : X) (x y : ℂ) :
    hillS294Scale f t*y=hillS294Numerator f t*x ↔ y=f t*x := by
  unfold hillS294Numerator
  constructor
  · intro h
    apply (mul_left_cancel₀ (hill_s294_scale_ne f t))
    calc
      hillS294Scale f t*y = (f t*hillS294Scale f t)*x := h
      _ = hillS294Scale f t*(f t*x) := by ring
  · rintro rfl
    ring

noncomputable def hillS294Cut (f : X → ℂ) (n : ℕ) : Set X := {t | ‖f t‖≤n}

theorem hill_s294_cut_measurable (f : X → ℂ) (hf : Measurable f) (n : ℕ) :
    MeasurableSet (hillS294Cut f n) := measurableSet_le hf.norm measurable_const

omit [MeasurableSpace X] in
theorem hill_s294_cut_eventual (f : X → ℂ) (t : X) :
    ∀ᶠ n : ℕ in atTop, t∈hillS294Cut f n := by
  obtain ⟨N,hN⟩ := exists_nat_gt ‖f t‖
  filter_upwards [eventually_ge_atTop N] with n hn
  exact hN.le.trans (by exact_mod_cast hn)

noncomputable def hillS294CutInverse (f : X → ℂ) (n : ℕ) : X → ℂ :=
  (hillS294Cut f n).indicator (fun t => ((1+‖f t‖:ℝ):ℂ))

theorem hill_s294_cut_inverse_measurable (f : X → ℂ) (hf : Measurable f) (n : ℕ) :
    Measurable (hillS294CutInverse f n) :=
  (Complex.continuous_ofReal.measurable.comp (measurable_const.add hf.norm)).indicator
    (hill_s294_cut_measurable f hf n)

omit [MeasurableSpace X] in
theorem hill_s294_cut_inverse_bound (f : X → ℂ) (n : ℕ) (t : X) :
    ‖hillS294CutInverse f n t‖≤1+(n:ℝ) := by
  classical
  by_cases h : t∈hillS294Cut f n
  · rw [hillS294CutInverse,Set.indicator_of_mem h,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact add_le_add_right h 1
  · rw [hillS294CutInverse,Set.indicator_of_notMem h,norm_zero]
    positivity

omit [MeasurableSpace X] in
theorem hill_s294_cut_inverse_product (f : X → ℂ) (n : ℕ) (t : X) :
    hillS294CutInverse f n t*hillS294Scale f t=(hillS294Cut f n).indicator (fun _ => (1:ℂ)) t := by
  classical
  by_cases h : t∈hillS294Cut f n
  · rw [hillS294CutInverse,Set.indicator_of_mem h,Set.indicator_of_mem h,hillS294Scale,mul_inv_cancel₀]
    exact_mod_cast (show (1+‖f t‖:ℝ)≠0 by positivity)
  · simp [hillS294CutInverse,Set.indicator_of_notMem h]

end S294UnboundedScalar

section S294UnboundedGraph
variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (Φ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H))

noncomputable def hillS294B (f : X → ℂ) (hf : Measurable f) : H →L[ℂ] H :=
  hillS294Bounded Φ (hillS294Scale f) (hill_s294_scale_measurable f hf) 1 zero_le_one (hill_s294_scale_bound f)
noncomputable def hillS294A (f : X → ℂ) (hf : Measurable f) : H →L[ℂ] H :=
  hillS294Bounded Φ (hillS294Numerator f) (hill_s294_numerator_measurable f hf) 1 zero_le_one (hill_s294_numerator_bound f)

theorem hill_s294_B_rep (f : X → ℂ) (hf : Measurable f) : HillS294Rep Φ (hillS294Scale f) (hillS294B Φ f hf) :=
  hill_s294_bounded_rep Φ _ _ _ _ _

theorem hill_s294_A_rep (f : X → ℂ) (hf : Measurable f) : HillS294Rep Φ (hillS294Numerator f) (hillS294A Φ f hf) :=
  hill_s294_bounded_rep Φ _ _ _ _ _

theorem hill_s294_B_injective (f : X → ℂ) (hf : Measurable f) : Function.Injective (hillS294B Φ f hf) :=
  hill_s294_rep_injective Φ (hill_s294_B_rep Φ f hf) (fun _ => Filter.Eventually.of_forall (hill_s294_scale_ne f))

/-- Actual unbounded graph on the original H. Its definition involves
only bounded operators already constructed, not an existence assumption. -/
noncomputable def hillS294Graph (f : X → ℂ) (hf : Measurable f) : Submodule ℂ (H × H) where
  carrier := {p | hillS294B Φ f hf p.2=hillS294A Φ f hf p.1}
  zero_mem' := by simp
  add_mem' := by
    rintro ⟨x,y⟩ ⟨u,v⟩ hx hu
    change hillS294B Φ f hf (y+v)=hillS294A Φ f hf (x+u)
    rw [map_add,map_add,hx,hu]
  smul_mem' := by
    rintro c ⟨x,y⟩ hx
    change hillS294B Φ f hf (c • y)=hillS294A Φ f hf (c • x)
    rw [map_smul,map_smul,hx]

theorem hill_s294_graph_closed (f : X → ℂ) (hf : Measurable f) :
    IsClosed (↑(hillS294Graph Φ f hf) : Set (H × H)) :=
  isClosed_eq ((hillS294B Φ f hf).continuous.comp continuous_snd) ((hillS294A Φ f hf).continuous.comp continuous_fst)

theorem hill_s294_graph_single (f : X → ℂ) (hf : Measurable f) (x y z : H)
    (hy : (x,y)∈hillS294Graph Φ f hf) (hz : (x,z)∈hillS294Graph Φ f hf) : y=z := by
  apply hill_s294_B_injective Φ f hf
  exact hy.trans hz.symm

theorem hill_s294_graph_cyclic (f : X → ℂ) (hf : Measurable f) (v : H)
    (z w : Lp ℂ 2 (hillS293VectorMeasure Φ v)) :
    (hillS293Cyclic Φ v z,hillS293Cyclic Φ v w)∈hillS294Graph Φ f hf ↔
      (z,w)∈HillS293MultiplicationGraph (hillS293VectorMeasure Φ v) f := by
  obtain ⟨a,ha,haz⟩ := hill_s294_A_rep Φ f hf v z
  obtain ⟨b,hb,hbw⟩ := hill_s294_B_rep Φ f hf v w
  change hillS294B Φ f hf (hillS293Cyclic Φ v w)=hillS294A Φ f hf (hillS293Cyclic Φ v z) ↔ _
  rw [ha,hb]
  constructor
  · intro h
    have he := (hillS293CyclicIsometry Φ v).injective h
    change ∀ᵐ t ∂hillS293VectorMeasure Φ v, w t = f t * z t
    filter_upwards [haz,hbw] with t ht hu
    change a t=hillS294Numerator f t*z t at ht
    change b t=hillS294Scale f t*w t at hu
    apply (hill_s294_fraction_scalar f t (z t) (w t)).mp
    rw [← hu,← ht,he]
  · intro h
    apply congrArg (hillS293Cyclic Φ v)
    apply Lp.ext
    filter_upwards [haz,hbw,h] with t ht hu hv
    change a t=hillS294Numerator f t*z t at ht
    change b t=hillS294Scale f t*w t at hu
    change w t=f t*z t at hv
    rw [hu,ht]
    exact (hill_s294_fraction_scalar f t (z t) (w t)).mpr hv

theorem hill_s294_projection_cut_limit (f : X → ℂ) (hf : Measurable f) (v : H) :
    Tendsto (fun n => hillS293Projection Φ (hillS294Cut f n) v) atTop (𝓝 v) := by
  let z := hillS293ContinuousLp Φ v 1
  have h := (hillS293Cyclic Φ v).continuous.continuousAt.tendsto.comp
    (hill_borel_indicator_eventual (hillS293VectorMeasure Φ v) (hillS294Cut f) Set.univ
      (hill_s294_cut_measurable f hf) MeasurableSet.univ
      (fun t => (hill_s294_cut_eventual f t).mono (fun n hn => by simp [hn])) z)
  have he : (fun n => hillS293Projection Φ (hillS294Cut f n) v)=
      (fun n => hillS293Cyclic Φ v (hillBorelIndicator (hillS293VectorMeasure Φ v) (hillS294Cut f n)
        (hill_s294_cut_measurable f hf n) z)) := by
    funext n
    exact hill_s293_projection_apply Φ _ (hill_s294_cut_measurable f hf n) v
  rw [he]
  -- The univ indicator acts as the identity on L².
  have hzu : hillBorelIndicator (hillS293VectorMeasure Φ v) Set.univ MeasurableSet.univ z=z := by
    apply Lp.ext
    filter_upwards [hill_borel_indicator_ae (hillS293VectorMeasure Φ v) Set.univ MeasurableSet.univ z] with t ht
    simpa using ht
  rw [hzu,hill_s293_cyclic_one] at h
  exact h

noncomputable def hillS294InverseCutOperator (f : X → ℂ) (hf : Measurable f) (n : ℕ) : H →L[ℂ] H :=
  hillS294Bounded Φ (hillS294CutInverse f n) (hill_s294_cut_inverse_measurable f hf n) (1+(n:ℝ))
    (by positivity) (hill_s294_cut_inverse_bound f n)

theorem hill_s294_inverse_cut_rep (f : X → ℂ) (hf : Measurable f) (n : ℕ) :
    HillS294Rep Φ (hillS294CutInverse f n) (hillS294InverseCutOperator Φ f hf n) :=
  hill_s294_bounded_rep Φ _ _ _ _ _

theorem hill_s294_inverse_cut_operator_product (f : X → ℂ) (hf : Measurable f) (n : ℕ) :
    (hillS294InverseCutOperator Φ f hf n).comp (hillS294B Φ f hf)=hillS293Projection Φ (hillS294Cut f n) := by
  apply hill_s294_rep_unique Φ _ (hill_s294_rep_indicator Φ _ (hill_s294_cut_measurable f hf n))
  exact hill_s294_rep_congr Φ (hill_s294_rep_mul Φ (hill_s294_inverse_cut_rep Φ f hf n) (hill_s294_B_rep Φ f hf))
    (fun _ => Filter.Eventually.of_forall (hill_s294_cut_inverse_product f n))

theorem hill_s294_cyclic_range_closed (v : H) : IsClosed (Set.range (hillS293Cyclic Φ v)) := by
  exact (hillS293CyclicIsometry Φ v).isometry.isClosedEmbedding.isClosed_range

set_option maxHeartbeats 4000000 in
/-- No orthogonal summation or global multiplicity representation is
needed: the cutoff inverses force y back into the same cyclic space as x. -/
theorem hill_s294_graph_cyclic_range (f : X → ℂ) (hf : Measurable f) (v : H)
    (z : Lp ℂ 2 (hillS293VectorMeasure Φ v)) (y : H)
    (hy : (hillS293Cyclic Φ v z,y)∈hillS294Graph Φ f hf) :
    y∈Set.range (hillS293Cyclic Φ v) := by
  have hmem (n : ℕ) : hillS293Projection Φ (hillS294Cut f n) y∈Set.range (hillS293Cyclic Φ v) := by
    obtain ⟨w,hw,_⟩ := hill_s294_A_rep Φ f hf v z
    obtain ⟨u,hu,_⟩ := hill_s294_inverse_cut_rep Φ f hf n v w
    refine ⟨u,?_⟩
    rw [← hu,← hw]
    change hillS294B Φ f hf y=hillS294A Φ f hf (hillS293Cyclic Φ v z) at hy
    rw [← hy,← hill_s294_inverse_cut_operator_product Φ f hf n]
    rfl
  exact (hill_s294_cyclic_range_closed Φ v).mem_of_tendsto (hill_s294_projection_cut_limit Φ f hf y)
    (Filter.Eventually.of_forall hmem)

theorem hill_s294_graph_cyclic_domain (f : X → ℂ) (hf : Measurable f) (v : H)
    (z : Lp ℂ 2 (hillS293VectorMeasure Φ v)) :
    (∃ y, (hillS293Cyclic Φ v z,y)∈hillS294Graph Φ f hf) ↔
      MemLp (fun t => f t*z t) 2 (hillS293VectorMeasure Φ v) := by
  rw [← hill_s293_multiplier_graph_domain (hillS293VectorMeasure Φ v) f z]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨w,rfl⟩ := hill_s294_graph_cyclic_range Φ f hf v z y hy
    exact ⟨w,(hill_s294_graph_cyclic Φ f hf v z w).mp hy⟩
  · rintro ⟨w,hw⟩
    exact ⟨hillS293Cyclic Φ v w,(hill_s294_graph_cyclic Φ f hf v z w).mpr hw⟩

/-- Exact L² domain for every vector in the original Hilbert space, for
an arbitrary measurable finite-valued complex multiplier. -/
theorem hill_s294_graph_domain (f : X → ℂ) (hf : Measurable f) (v : H) :
    (∃ y, (v,y)∈hillS294Graph Φ f hf) ↔ MemLp f 2 (hillS293VectorMeasure Φ v) := by
  let z := hillS293ContinuousLp Φ v 1
  have hz : hillS293Cyclic Φ v z=v := hill_s293_cyclic_one Φ v
  have he : (fun t => f t*z t)=ᵐ[hillS293VectorMeasure Φ v] f := by
    filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (hillS293VectorMeasure Φ v) (1:C(X,ℂ))] with t ht
    change z t=1 at ht
    rw [ht,mul_one]
  rw [← memLp_congr_ae he,← hill_s294_graph_cyclic_domain Φ f hf v z,hz]

theorem hill_s294_graph_cut_dense (f : X → ℂ) (hf : Measurable f) (v : H) (n : ℕ) :
    ∃ y, (hillS293Projection Φ (hillS294Cut f n) v,y)∈hillS294Graph Φ f hf := by
  let ν := hillS293VectorMeasure Φ v
  let z := hillS293ContinuousLp Φ v 1
  let w := hillBorelIndicator ν (hillS294Cut f n) (hill_s294_cut_measurable f hf n) z
  have hx : hillS293Projection Φ (hillS294Cut f n) v=hillS293Cyclic Φ v w :=
    hill_s293_projection_apply Φ _ (hill_s294_cut_measurable f hf n) v
  rw [hx,hill_s294_graph_cyclic_domain]
  have hmeas : Measurable ((hillS294Cut f n).indicator f) := hf.indicator (hill_s294_cut_measurable f hf n)
  have hb (t : X) : ‖(hillS294Cut f n).indicator f t‖≤(n:ℝ) := by
    by_cases h : t∈hillS294Cut f n
    · rw [Set.indicator_of_mem h]; exact h
    · simp [Set.indicator_of_notMem h]
  have hm := hill_borel_multiplier_mem ν ((hillS294Cut f n).indicator f) hmeas (n:ℝ) (Nat.cast_nonneg n) hb z
  have he : (fun t => (hillS294Cut f n).indicator f t * z t) =ᵐ[ν] (fun t => f t*w t) := by
    filter_upwards [hill_borel_indicator_ae ν (hillS294Cut f n) (hill_s294_cut_measurable f hf n) z] with t ht
    change w t=(hillS294Cut f n).indicator z t at ht
    rw [ht]
    by_cases h : t∈hillS294Cut f n <;> simp [Set.indicator,h]
  exact (memLp_congr_ae he).mp hm

theorem hill_s294_graph_dense_domain (f : X → ℂ) (hf : Measurable f) :
    Dense {x : H | ∃ y, (x,y)∈hillS294Graph Φ f hf} := by
  intro v
  apply isClosed_closure.mem_of_tendsto (hill_s294_projection_cut_limit Φ f hf v)
  exact Filter.Eventually.of_forall (fun n => subset_closure (hill_s294_graph_cut_dense Φ f hf v n))

theorem hill_s294_graph_ae_congr (f g : X → ℂ) (hf : Measurable f) (hg : Measurable g)
    (he : ∀ v : H, f=ᵐ[hillS293VectorMeasure Φ v] g) : hillS294Graph Φ f hf=hillS294Graph Φ g hg := by
  have hA : hillS294A Φ f hf=hillS294A Φ g hg := by
    apply hill_s294_rep_unique Φ _ (hill_s294_A_rep Φ g hg)
    exact hill_s294_rep_congr Φ (hill_s294_A_rep Φ f hf) (fun v => (he v).mono (fun t h => by simp [hillS294Numerator,hillS294Scale,h]))
  have hB : hillS294B Φ f hf=hillS294B Φ g hg := by
    apply hill_s294_rep_unique Φ _ (hill_s294_B_rep Φ g hg)
    exact hill_s294_rep_congr Φ (hill_s294_B_rep Φ f hf) (fun v => (he v).mono (fun t h => by simp [hillS294Scale,h]))
  ext p
  change hillS294B Φ f hf p.2=hillS294A Φ f hf p.1 ↔ hillS294B Φ g hg p.2=hillS294A Φ g hg p.1
  rw [hA,hB]

end S294UnboundedGraph
end SAP

namespace SAP
section S294CayleyRecovery
variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (Φ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H))

/-- If U has no fixed nonzero vector, its spectral projection at 1 vanishes.
This excludes the actual Cayley pole, not merely a pole in a model. -/
theorem hill_s294_fixed_projection_zero (f : C(X,ℂ)) (hfixed : ∀ v : H, Φ f v=v → v=0) :
    hillS293Projection Φ (f ⁻¹' ({1}:Set ℂ))=0 := by
  classical
  let s := f ⁻¹' ({1}:Set ℂ)
  have hs : MeasurableSet s := f.continuous.measurable (measurableSet_singleton 1)
  have hP := hill_s294_rep_indicator Φ s hs
  have hU := hill_s294_rep_continuous Φ f
  have he : (Φ f).comp (hillS293Projection Φ s)=hillS293Projection Φ s := by
    apply hill_s294_rep_unique Φ _ hP
    apply hill_s294_rep_congr Φ (hill_s294_rep_mul Φ hU hP)
    intro v
    apply Filter.Eventually.of_forall
    intro t
    by_cases h : t∈s
    · have ht : f t=1 := h
      simp [Set.indicator,h,ht]
    · simp [Set.indicator,h]
  ext v
  apply hfixed
  exact congrArg (fun A : H →L[ℂ] H => A v) he

theorem hill_s294_pole_ae (f : C(X,ℂ)) (hfixed : ∀ v : H, Φ f v=v → v=0) (v : H) :
    ∀ᵐ t ∂hillS293VectorMeasure Φ v, f t≠1 := by
  classical
  let s := f ⁻¹' ({1}:Set ℂ)
  have hs : MeasurableSet s := f.continuous.measurable (measurableSet_singleton 1)
  have hz : hillS293Projection Φ s=0 := hill_s294_fixed_projection_zero Φ f hfixed
  have hP := hill_s294_rep_indicator Φ s hs
  rw [hz] at hP
  have he := hill_s294_rep_ae_eq Φ hP (hill_s294_rep_zero Φ) v
  filter_upwards [he] with t ht
  intro h
  have hmem : t∈s := h
  rw [Set.indicator_of_mem hmem] at ht
  exact one_ne_zero ht

theorem hill_s294_unitary_scalar_ae (f : C(X,ℂ)) (hunit : star (Φ f)*Φ f=1) (v : H) :
    ∀ᵐ t ∂hillS293VectorMeasure Φ v, star (f t)*f t=1 := by
  have hr := hill_s294_rep_continuous Φ (star f*f)
  rw [map_mul,map_star,hunit] at hr
  exact hill_s294_rep_ae_eq Φ hr (hill_s294_rep_one Φ) v

noncomputable def hillS294RealInverse (c : ℂ) : ℝ := (Complex.I*(c+1)/(c-1)).re

theorem hill_s294_real_inverse_measurable : Measurable hillS294RealInverse := by
  unfold hillS294RealInverse
  exact Complex.continuous_re.measurable.comp ((measurable_const.mul (measurable_id.add measurable_const)).div
    (measurable_id.sub measurable_const))

theorem hill_s294_inverse_im_zero (c : ℂ) (hu : star c*c=1) : (Complex.I*(c+1)/(c-1)).im=0 := by
  have hs := congrArg Complex.re hu
  change ((starRingEnd ℂ) c*c).re=1 at hs
  rw [Complex.mul_re,Complex.conj_re,Complex.conj_im] at hs
  rw [Complex.div_im]
  simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im]
  rw [show (0*(c.re+1)-1*(c.im+0))= -c.im by ring,
    show (0*(c.im+0)+1*(c.re+1))=c.re+1 by ring,
    sub_zero]
  rw [← sub_div]
  have hnum : (c.re+1)*(c.re-1)-(-c.im)*c.im=0 := by nlinarith only [hs]
  rw [hnum,zero_div]

theorem hill_s294_real_inverse_identity (c : ℂ) (hu : star c*c=1) (hc : c≠1) :
    (c-1)*(hillS294RealInverse c:ℂ)=Complex.I*(c+1) := by
  have hi := hill_s294_inverse_im_zero c hu
  have he : (hillS294RealInverse c:ℂ)=Complex.I*(c+1)/(c-1) := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using hi.symm
  rw [he,mul_comm,div_mul_cancel₀ _ (sub_ne_zero.mpr hc)]

theorem hill_s294_real_inverse_cayley (c : ℂ) (hu : star c*c=1) (hc : c≠1) :
    hillS293CayleyScalar (hillS294RealInverse c)=c := by
  have h := hill_s294_real_inverse_identity c hu hc
  unfold hillS293CayleyScalar
  apply (div_eq_iff (hill_s293_real_sub_I_ne _)).mpr
  linear_combination -h

set_option maxHeartbeats 4000000 in
/-- Transfer the actual Cayley equation to the closed graph of the real
coordinate of its Borel resolution. Both directions hold on all H. -/
theorem hill_s294_cayley_actual_graph {G : Submodule ℂ (H × H)} {M : H →L[ℂ] H}
    (hM : HillGraphInverse G Complex.I M) (hv : ∀ y : H, ((0:H),y)∈G → y=0)
    (f : C(X,ℂ)) (hΦ : Φ f=hillCayley M) (hunit : star (Φ f)*Φ f=1) :
    G=hillS294Graph Φ (fun t => (hillS294RealInverse (f t):ℂ))
      (Complex.continuous_ofReal.measurable.comp (hill_s294_real_inverse_measurable.comp f.continuous.measurable)) := by
  let r : X → ℂ := fun t => (hillS294RealInverse (f t):ℂ)
  have hr : Measurable r := Complex.continuous_ofReal.measurable.comp
    (hill_s294_real_inverse_measurable.comp f.continuous.measurable)
  let U := Φ f
  let D := U-ContinuousLinearMap.id ℂ H
  let C := Complex.I • (U+ContinuousLinearMap.id ℂ H)
  let A := hillS294A Φ r hr
  let B := hillS294B Φ r hr
  have hd : HillS294Rep Φ (fun t => f t-1) D :=
    hill_s294_rep_sub Φ (hill_s294_rep_continuous Φ f) (hill_s294_rep_one Φ)
  have hc : HillS294Rep Φ (fun t => Complex.I*(f t+1)) C :=
    hill_s294_rep_smul Φ (hill_s294_rep_add Φ (hill_s294_rep_continuous Φ f) (hill_s294_rep_one Φ)) Complex.I
  have ha : HillS294Rep Φ (hillS294Numerator r) A := hill_s294_A_rep Φ r hr
  have hb : HillS294Rep Φ (hillS294Scale r) B := hill_s294_B_rep Φ r hr
  have hfixed (v : H) (he : Φ f v=v) : v=0 := by
    rw [hΦ] at he
    exact hill_cayley_no_fixed_vector hM hv v he
  have hpole := hill_s294_pole_ae Φ f hfixed
  have hD : Function.Injective D := hill_s294_rep_injective Φ hd (fun v => (hpole v).mono (fun _ h => sub_ne_zero.mpr h))
  have hB : Function.Injective B := hill_s294_B_injective Φ r hr
  have hDA : D.comp A=C.comp B := by
    apply hill_s294_rep_unique Φ _ (hill_s294_rep_mul Φ hc hb)
    apply hill_s294_rep_congr Φ (hill_s294_rep_mul Φ hd ha)
    intro v
    filter_upwards [hpole v,hill_s294_unitary_scalar_ae Φ f hunit v] with t ht hu
    have h := hill_s294_real_inverse_identity (f t) hu ht
    change (f t-1)*hillS294Numerator r t=Complex.I*(f t+1)*hillS294Scale r t
    unfold hillS294Numerator
    rw [← mul_assoc,show (f t-1)*r t=Complex.I*(f t+1) from h]
  have hDB : D.comp B=B.comp D := hill_s294_rep_commute Φ hd hb
  have hCB : C.comp B=B.comp C := hill_s294_rep_commute Φ hc hb
  have he (x y : H) : (x,y)∈G ↔ D y=C x := by
    rw [hill_cayley_graph_iff hM,← hΦ,map_sub,map_smul]
    change U y-Complex.I • U x=y+Complex.I • x ↔ U y-y=Complex.I • (U x+x)
    rw [smul_add]
    constructor
    · intro h
      calc
        U y-y = (U y-Complex.I • U x)-y+Complex.I • U x := by abel
        _ = (y+Complex.I • x)-y+Complex.I • U x := by rw [h]
        _ = Complex.I • U x+Complex.I • x := by abel
    · intro h
      calc
        U y-Complex.I • U x = (U y-y)-Complex.I • U x+y := by abel
        _ = (Complex.I • U x+Complex.I • x)-Complex.I • U x+y := by rw [h]
        _ = y+Complex.I • x := by abel
  ext p
  change (p.1,p.2)∈G ↔ B p.2=A p.1
  rw [he]
  constructor
  · intro h
    apply hD
    calc
      D (B p.2) = B (D p.2) := congrArg (fun F : H →L[ℂ] H => F p.2) hDB
      _ = B (C p.1) := by rw [h]
      _ = C (B p.1) := congrArg (fun F : H →L[ℂ] H => F p.1) hCB.symm
      _ = D (A p.1) := congrArg (fun F : H →L[ℂ] H => F p.1) hDA.symm
  · intro h
    apply hB
    calc
      B (D p.2) = D (B p.2) := congrArg (fun F : H →L[ℂ] H => F p.2) hDB.symm
      _ = D (A p.1) := by rw [h]
      _ = C (B p.1) := congrArg (fun F : H →L[ℂ] H => F p.1) hDA
      _ = B (C p.1) := congrArg (fun F : H →L[ℂ] H => F p.1) hCB

end S294CayleyRecovery

section S294RealJoint
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (s : Set (ℂ × ℂ)) [CompactSpace s]

noncomputable def hillS294RealJoint (t : s) : ℝ × ℝ :=
  (hillS294RealInverse t.val.1,hillS294RealInverse t.val.2)

omit [CompactSpace s] in
theorem hill_s294_real_joint_measurable : Measurable (hillS294RealJoint s) :=
  (hill_s294_real_inverse_measurable.comp (hillS293Coord1 s).continuous.measurable).prodMk
    (hill_s294_real_inverse_measurable.comp (hillS293Coord2 s).continuous.measurable)

variable (Φ : C(s,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H))

noncomputable def hillS294RealResolution : HillBorelResolution (H:=H) (ℝ × ℝ) :=
  hillBorelResolutionPush (hillS293Resolution Φ) (hillS294RealJoint s) (hill_s294_real_joint_measurable s)

theorem hill_s294_real_resolution_symmetric (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) (x y : H) :
    inner ℂ ((hillS294RealResolution s Φ).proj B x) y=inner ℂ x ((hillS294RealResolution s Φ).proj B y) :=
  hill_s293_projection_symmetric Φ _ ((hill_s294_real_joint_measurable s) hB) x y

noncomputable def hillS294RealGraph (f : ℝ × ℝ → ℂ) (hf : Measurable f) : Submodule ℂ (H × H) :=
  hillS294Graph Φ (f ∘ hillS294RealJoint s) (hf.comp (hill_s294_real_joint_measurable s))

theorem hill_s294_real_graph_closed (f : ℝ × ℝ → ℂ) (hf : Measurable f) :
    IsClosed (↑(hillS294RealGraph s Φ f hf) : Set (H × H)) := hill_s294_graph_closed Φ _ _

theorem hill_s294_real_graph_domain (f : ℝ × ℝ → ℂ) (hf : Measurable f) (v : H) :
    (∃ y, (v,y)∈hillS294RealGraph s Φ f hf) ↔ MemLp (f ∘ hillS294RealJoint s) 2 (hillS293VectorMeasure Φ v) :=
  hill_s294_graph_domain Φ _ _ v

theorem hill_s294_real_graph_dense (f : ℝ × ℝ → ℂ) (hf : Measurable f) :
    Dense {x : H | ∃ y, (x,y)∈hillS294RealGraph s Φ f hf} := hill_s294_graph_dense_domain Φ _ _

theorem hill_s294_real_projection_rep (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) :
    HillS294Rep Φ ((hillS294RealJoint s ⁻¹' B).indicator (fun _ => (1:ℂ)))
      ((hillS294RealResolution s Φ).proj B) :=
  hill_s294_rep_indicator Φ _ ((hill_s294_real_joint_measurable s) hB)

end S294RealJoint
end SAP

namespace SAP
open Polynomial
section S294GraphAlgebra
variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (Φ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H))

theorem hill_s294_graph_one (x : H) : (x,x)∈hillS294Graph Φ (fun _ => 1) measurable_const := by
  let z := hillS293ContinuousLp Φ x 1
  have h : (hillS293Cyclic Φ x z,hillS293Cyclic Φ x z)∈hillS294Graph Φ (fun _ => 1) measurable_const := by
    apply (hill_s294_graph_cyclic Φ _ _ x z z).mpr
    change ∀ᵐ t ∂hillS293VectorMeasure Φ x, z t = 1 * z t
    exact Filter.Eventually.of_forall (fun t => (one_mul (z t)).symm)
  simpa only [z,hill_s293_cyclic_one] using h

theorem hill_s294_graph_zero (x : H) : (x,0)∈hillS294Graph Φ (fun _ => 0) measurable_const := by
  let z := hillS293ContinuousLp Φ x 1
  have h : (hillS293Cyclic Φ x z,hillS293Cyclic Φ x 0)∈hillS294Graph Φ (fun _ => 0) measurable_const := by
    apply (hill_s294_graph_cyclic Φ _ _ x z 0).mpr
    filter_upwards [Lp.coeFn_zero ℂ 2 (hillS293VectorMeasure Φ x)] with t ht
    change (0 : Lp ℂ 2 (hillS293VectorMeasure Φ x)) t=0*z t
    rw [ht,Pi.zero_apply,zero_mul]
  simpa only [z,hill_s293_cyclic_one,map_zero] using h

theorem hill_s294_graph_sum_value {f g : X → ℂ} (hf : Measurable f) (hg : Measurable g) {x y w : H}
    (hy : (x,y)∈hillS294Graph Φ f hf) (hw : (x,w)∈hillS294Graph Φ g hg) :
    (x,y+w)∈hillS294Graph Φ (fun t => f t+g t) (hf.add hg) := by
  let z := hillS293ContinuousLp Φ x 1
  have hx : hillS293Cyclic Φ x z=x := hill_s293_cyclic_one Φ x
  rw [← hx] at hy hw ⊢
  obtain ⟨u,rfl⟩ := hill_s294_graph_cyclic_range Φ f hf x z y hy
  obtain ⟨v,rfl⟩ := hill_s294_graph_cyclic_range Φ g hg x z w hw
  have hu := (hill_s294_graph_cyclic Φ f hf x z u).mp hy
  have hv := (hill_s294_graph_cyclic Φ g hg x z v).mp hw
  rw [← map_add]
  apply (hill_s294_graph_cyclic Φ _ _ x z (u+v)).mpr
  filter_upwards [hu,hv,Lp.coeFn_add u v] with t ht hs ha
  change (u+v : Lp ℂ 2 (hillS293VectorMeasure Φ x)) t=(f t+g t)*z t
  rw [ha,Pi.add_apply,ht,hs,add_mul]

theorem hill_s294_graph_scalar_value {f : X → ℂ} (hf : Measurable f) (c : ℂ) {x y : H}
    (hy : (x,y)∈hillS294Graph Φ f hf) :
    (x,c • y)∈hillS294Graph Φ (fun t => c*f t) (measurable_const.mul hf) := by
  let z := hillS293ContinuousLp Φ x 1
  have hx : hillS293Cyclic Φ x z=x := hill_s293_cyclic_one Φ x
  rw [← hx] at hy ⊢
  obtain ⟨w,rfl⟩ := hill_s294_graph_cyclic_range Φ f hf x z y hy
  have hw := (hill_s294_graph_cyclic Φ f hf x z w).mp hy
  rw [← map_smul]
  apply (hill_s294_graph_cyclic Φ _ _ x z (c • w)).mpr
  filter_upwards [hw,Lp.coeFn_smul c w] with t ht hu
  change (c • w : Lp ℂ 2 (hillS293VectorMeasure Φ x)) t=(c*f t)*z t
  rw [hu,Pi.smul_apply,ht]
  change c*(f t*z t)=(c*f t)*z t
  ring

theorem hill_s294_graph_product_value {f g : X → ℂ} (hf : Measurable f) (hg : Measurable g) {x y w : H}
    (hy : (x,y)∈hillS294Graph Φ g hg) (hw : (y,w)∈hillS294Graph Φ f hf) :
    (x,w)∈hillS294Graph Φ (fun t => f t*g t) (hf.mul hg) := by
  let z := hillS293ContinuousLp Φ x 1
  have hx : hillS293Cyclic Φ x z=x := hill_s293_cyclic_one Φ x
  rw [← hx] at hy ⊢
  obtain ⟨u,rfl⟩ := hill_s294_graph_cyclic_range Φ g hg x z y hy
  obtain ⟨v,rfl⟩ := hill_s294_graph_cyclic_range Φ f hf x u w hw
  exact (hill_s294_graph_cyclic Φ _ _ x z v).mpr (hill_s293_graph_product _ f g z u v
    ((hill_s294_graph_cyclic Φ g hg x z u).mp hy) ((hill_s294_graph_cyclic Φ f hf x u v).mp hw))

theorem hill_s294_graph_bounded_value (f : X → ℂ) (hf : Measurable f) (C : ℝ) (hC : 0≤C)
    (hb : ∀ t, ‖f t‖≤C) (x : H) (y : H) :
    (x,y)∈hillS294Graph Φ f hf ↔ y=hillS294Bounded Φ f hf C hC hb x := by
  let z := hillS293ContinuousLp Φ x 1
  have hx : hillS293Cyclic Φ x z=x := hill_s293_cyclic_one Φ x
  obtain ⟨w,hw,hfw⟩ := hill_s294_bounded_rep Φ f hf C hC hb x z
  rw [hx] at hw
  have h : (x,hillS294Bounded Φ f hf C hC hb x)∈hillS294Graph Φ f hf := by
    rw [hw]
    have hh := (hill_s294_graph_cyclic Φ f hf x z w).mpr hfw
    simpa only [hx] using hh
  constructor
  · intro hy
    exact hill_s294_graph_single Φ f hf x y _ hy h
  · rintro rfl
    exact h

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
theorem hill_s294_square_memLp (ν : Measure X) (f : X → ℂ) (hf : Measurable f) (z : Lp ℂ 2 ν)
    (h : MemLp (fun t => f t^2*z t) 2 ν) : MemLp (fun t => f t*z t) 2 ν := by
  apply ((Lp.memLp z).norm.add h.norm).mono (hf.aestronglyMeasurable.mul (Lp.memLp z).aestronglyMeasurable)
  filter_upwards [] with t
  change ‖f t*z t‖ ≤ ‖‖z t‖ + ‖f t^2*z t‖‖
  rw [Real.norm_eq_abs,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),norm_mul,norm_mul,norm_pow]
  have hh : ‖f t‖≤1+‖f t‖^2 := by nlinarith [sq_nonneg (‖f t‖-1)]
  nlinarith only [mul_le_mul_of_nonneg_right hh (norm_nonneg (z t))]

/-- Unlike a general product, the square has exactly the full spectral
L² domain of f². No intermediate-domain assumption remains. -/
theorem hill_s294_graph_square_exact (f : X → ℂ) (hf : Measurable f) :
    HillSquareGraphSet (hillS294Graph Φ f hf) =
      (↑(hillS294Graph Φ (fun t => f t^2) (hf.pow_const 2)) : Set (H × H)) := by
  ext p
  constructor
  · rintro ⟨u,hu,hv⟩
    have hh := hill_s294_graph_product_value Φ hf hf hu hv
    have he := hill_s294_graph_ae_congr Φ (fun t => f t*f t) (fun t => f t^2)
      (hf.mul hf) (hf.pow_const 2)
      (fun _ => Filter.Eventually.of_forall (fun t => (pow_two (f t)).symm))
    rw [he] at hh
    rcases p with ⟨x,y⟩
    exact hh
  · intro h
    let z := hillS293ContinuousLp Φ p.1 1
    have hx : hillS293Cyclic Φ p.1 z=p.1 := hill_s293_cyclic_one Φ p.1
    have h' : (hillS293Cyclic Φ p.1 z,p.2)∈hillS294Graph Φ (fun t => f t^2) (hf.pow_const 2) := by rw [hx]; exact h
    obtain ⟨w,hw⟩ := hill_s294_graph_cyclic_range Φ _ (hf.pow_const 2) p.1 z p.2 h'
    rw [← hw] at h'
    have hwf := (hill_s294_graph_cyclic Φ _ (hf.pow_const 2) p.1 z w).mp h'
    have hm : MemLp (fun t => f t^2*z t) 2 (hillS293VectorMeasure Φ p.1) :=
      (hill_s293_multiplier_graph_domain _ _ z).mp ⟨w,hwf⟩
    have hm' := hill_s294_square_memLp (hillS293VectorMeasure Φ p.1) f hf z hm
    let u := hm'.toLp _
    have hu : (z,u)∈HillS293MultiplicationGraph (hillS293VectorMeasure Φ p.1) f := hm'.coeFn_toLp
    have hv : (u,w)∈HillS293MultiplicationGraph (hillS293VectorMeasure Φ p.1) f := by
      change ∀ᵐ t ∂hillS293VectorMeasure Φ p.1, w t = f t * u t
      filter_upwards [hu,hwf] with t ht hs
      rw [ht,hs,pow_two,mul_assoc]
    refine ⟨hillS293Cyclic Φ p.1 u,?_,?_⟩
    · have hh := (hill_s294_graph_cyclic Φ f hf p.1 z u).mpr hu
      simpa only [hx] using hh
    · rw [← hw]
      exact (hill_s294_graph_cyclic Φ f hf p.1 u w).mpr hv

set_option maxHeartbeats 4000000 in
/-- Every polynomial in the actual core operator agrees with the
unbounded Borel graph, without using a domain-extension premise. -/
theorem hill_s294_core_polynomial (D : Submodule ℂ H) (S : D →ₗ[ℂ] D)
    (a : X → ℂ) (ha : Measurable a) (hS : ∀ x : D, ((x:H),(S x:H))∈hillS294Graph Φ a ha)
    (P : ℂ[X]) (x : D) :
    ((x:H),(aeval S P x:H))∈hillS294Graph Φ (fun t => P.eval (a t))
      (P.continuous.measurable.comp ha) := by
  have hpow (n : ℕ) : ((x:H),((S^n) x:H))∈hillS294Graph Φ (fun t => a t^n) (ha.pow_const n) := by
    induction n with
    | zero => simpa using hill_s294_graph_one Φ (x:H)
    | succ n ih =>
      have hh := hill_s294_graph_product_value Φ ha (ha.pow_const n) ih (hS ((S^n) x))
      simpa only [pow_succ',mul_apply_eq_comp] using hh
  have hmono (n : ℕ) (c : ℂ) :
      ((x:H),(aeval S (Polynomial.monomial n c) x:H))∈hillS294Graph Φ (fun t => (Polynomial.monomial n c).eval (a t))
        ((Polynomial.monomial n c).continuous.measurable.comp ha) := by
    have hh := hill_s294_graph_scalar_value Φ (ha.pow_const n) c (hpow n)
    simpa only [Polynomial.aeval_monomial,Polynomial.eval_monomial,Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc,one_mul,LinearMap.smul_apply,Submodule.coe_smul_of_tower] using hh
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    have hh := hill_s294_graph_sum_value Φ (f := fun t => P.eval (a t))
      (g := fun t => Q.eval (a t)) (P.continuous.measurable.comp ha)
      (Q.continuous.measurable.comp ha) hP hQ
    have he := hill_s294_graph_ae_congr Φ
      (fun t => P.eval (a t)+Q.eval (a t)) (fun t => (P+Q).eval (a t))
      ((P.continuous.measurable.comp ha).add (Q.continuous.measurable.comp ha))
      ((P+Q).continuous.measurable.comp ha)
      (fun _ => Filter.Eventually.of_forall (fun t => by
        change P.eval (a t) + Q.eval (a t) = (P + Q).eval (a t)
        rw [Polynomial.eval_add]))
    rw [he] at hh
    simpa only [map_add,LinearMap.add_apply,Submodule.coe_add] using hh
  | monomial n c => exact hmono n c

/-- A Borel multiplier whose graph contains (x,0) on a dense set is
zero in every actual vector measure. -/
theorem hill_s294_dense_annihilator (f : X → ℂ) (hf : Measurable f) (D : Set H) (hD : Dense D)
    (h : ∀ x∈D, (x,(0:H))∈hillS294Graph Φ f hf) (v : H) :
    ∀ᵐ t ∂hillS293VectorMeasure Φ v, f t=0 := by
  have hz : hillS294A Φ f hf=0 := by
    ext x
    have hc : IsClosed {x : H | hillS294A Φ f hf x=0} := isClosed_eq (hillS294A Φ f hf).continuous continuous_const
    have hs : D ⊆ {x : H | hillS294A Φ f hf x=0} := by
      intro y hy
      have hh := h y hy
      change hillS294B Φ f hf 0=hillS294A Φ f hf y at hh
      rw [map_zero] at hh
      exact hh.symm
    exact closure_minimal hs hc (hD x)
  have hr := hill_s294_A_rep Φ f hf
  rw [hz] at hr
  have he := hill_s294_rep_ae_eq Φ hr (hill_s294_rep_zero Φ) v
  filter_upwards [he] with t ht
  exact (mul_eq_zero.mp ht).resolve_right (hill_s294_scale_ne f t)

theorem hill_s294_common_core_curve (D : Submodule ℂ H) (hD : Dense (↑D : Set H))
    (S T : D →ₗ[ℂ] D) (P : ℂ[X]) (a b : X → ℂ) (ha : Measurable a) (hb : Measurable b)
    (hS : ∀ x : D, ((x:H),(S x:H))∈hillS294Graph Φ a ha)
    (hT : ∀ x : D, ((x:H),(T x:H))∈hillS294Graph Φ b hb)
    (hpoly : ∀ x : D, T (T x)=aeval S P x) (v : H) :
    ∀ᵐ t ∂hillS293VectorMeasure Φ v, b t^2=P.eval (a t) := by
  let f : X → ℂ := fun t => b t^2-P.eval (a t)
  have hf : Measurable f := (hb.pow_const 2).sub (P.continuous.measurable.comp ha)
  have hzero (x : H) (hx : x∈D) : (x,(0:H))∈hillS294Graph Φ f hf := by
    let y : D := ⟨x,hx⟩
    have h1 := hill_s294_graph_product_value Φ hb hb (hT y) (hT (T y))
    have h2 := hill_s294_core_polynomial Φ D S a ha hS P y
    have h3 := hill_s294_graph_scalar_value Φ (f := fun t => P.eval (a t))
      (P.continuous.measurable.comp ha) (-1) h2
    have h4 := hill_s294_graph_sum_value Φ (f := fun t => b t*b t)
      (g := fun t => (-1:ℂ)*P.eval (a t)) (hb.mul hb)
      (measurable_const.mul (P.continuous.measurable.comp ha)) h1 h3
    have he := hill_s294_graph_ae_congr Φ
      (fun t => b t*b t+(-1:ℂ)*P.eval (a t)) f
      ((hb.mul hb).add (measurable_const.mul (P.continuous.measurable.comp ha))) hf
      (fun _ => Filter.Eventually.of_forall (fun t => by simp only [f,pow_two,neg_one_mul,sub_eq_add_neg]))
    rw [he,hpoly y,neg_one_smul,add_neg_cancel] at h4
    change (x,(0:H))∈hillS294Graph Φ f hf at h4
    exact h4
  exact (hill_s294_dense_annihilator Φ f hf D hD hzero v).mono (fun _ h => sub_eq_zero.mp h)

end S294GraphAlgebra
end SAP

namespace SAP
open Polynomial
section S294ActualJoint

/-- The joint spectral curve is a closed Borel subset of the real plane. -/
def HillS294Curve (R : ℝ[X]) : Set (ℝ × ℝ) := {p | p.2^2=R.eval p.1}

theorem hill_s294_curve_closed (R : ℝ[X]) : IsClosed (HillS294Curve R) :=
  isClosed_eq (continuous_snd.pow 2) (R.continuous.comp continuous_fst)

theorem hill_s294_curve_measurable (R : ℝ[X]) : MeasurableSet (HillS294Curve R) :=
  (hill_s294_curve_closed R).measurableSet

section GenericCurve
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (s : Set (ℂ × ℂ)) [CompactSpace s]
variable (Φ : C(s,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H))

noncomputable def hillS294First (t : ℝ × ℝ) : ℂ := (t.1:ℂ)
noncomputable def hillS294Second (t : ℝ × ℝ) : ℂ := (t.2:ℂ)
noncomputable def hillS294Polynomial (R : ℝ[X]) (t : ℝ × ℝ) : ℂ := ((R.eval t.1 : ℝ):ℂ)

theorem hill_s294_first_measurable : Measurable hillS294First :=
  Complex.continuous_ofReal.measurable.comp measurable_fst

theorem hill_s294_second_measurable : Measurable hillS294Second :=
  Complex.continuous_ofReal.measurable.comp measurable_snd

theorem hill_s294_polynomial_measurable (R : ℝ[X]) : Measurable (hillS294Polynomial R) :=
  Complex.continuous_ofReal.measurable.comp (R.continuous.measurable.comp measurable_fst)

theorem hill_s294_polynomial_complex_eval (R : ℝ[X]) (x : ℝ) :
    (R.map Complex.ofRealHom).eval (x:ℂ)=((R.eval x : ℝ):ℂ) := by
  simpa using (Polynomial.eval_map_apply Complex.ofRealHom x)

theorem hill_s294_real_curve_concentration (R : ℝ[X])
    (h : ∀ v : H, ∀ᵐ t ∂hillS293VectorMeasure Φ v,
      (hillS294Second (hillS294RealJoint s t))^2=hillS294Polynomial R (hillS294RealJoint s t)) :
    (hillS294RealResolution s Φ).proj (HillS294Curve R)=ContinuousLinearMap.id ℂ H := by
  apply hill_s294_rep_unique Φ _ (hill_s294_rep_one Φ)
  apply hill_s294_rep_congr Φ (hill_s294_real_projection_rep s Φ _ (hill_s294_curve_measurable R))
  intro v
  filter_upwards [h v] with t ht
  have hm : hillS294RealJoint s t∈HillS294Curve R := by
    change ((hillS294RealJoint s t).2:ℂ)^2=((R.eval (hillS294RealJoint s t).1 : ℝ):ℂ) at ht
    change (hillS294RealJoint s t).2^2=R.eval (hillS294RealJoint s t).1
    exact_mod_cast ht
  rw [Set.indicator_of_mem (show t∈hillS294RealJoint s ⁻¹' HillS294Curve R from hm)]

theorem hill_s294_real_square_identity (R : ℝ[X])
    (h : ∀ v : H, ∀ᵐ t ∂hillS293VectorMeasure Φ v,
      (hillS294Second (hillS294RealJoint s t))^2=hillS294Polynomial R (hillS294RealJoint s t)) :
    HillSquareGraphSet (hillS294RealGraph s Φ hillS294Second hill_s294_second_measurable) =
      (↑(hillS294RealGraph s Φ (hillS294Polynomial R) (hill_s294_polynomial_measurable R)) : Set (H × H)) := by
  unfold hillS294RealGraph
  rw [hill_s294_graph_square_exact]
  exact congrArg (fun G : Submodule ℂ (H × H) => (↑G : Set (H × H)))
    (hill_s294_graph_ae_congr Φ _ _ _ _ h)

end GenericCurve

set_option maxHeartbeats 8000000 in
/-- S294 target: the full real joint Borel graph calculus of the concrete
Hill and Lax operators. The core polynomial identity supplies concentration
on the actual spectral curve, and the square equality includes domains. -/
theorem hill_s294_actual_real_joint_calculus {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (hb : Ici (0:ℝ) ⊆ hillRealSpectrum hq) :
    ∃ (A : Finset ℝ) (m : ℕ) (P : ℝ → ℝ[X]) (hqs : HillSmooth q)
      (hf : ∀ j, HillSmooth (fun t => (P t).coeff j)),
      (∀ E, E∈A ↔ HillSimpleEdge hL hq hp E) ∧ A.card=2*m+1 ∧
      (∀ t, (P t).Monic ∧ (P t).natDegree=m) ∧
      let D := hillTestComplexCore
      let T := hillTestHermitianLax (hillTestLaxEnd m q P hqs hf)
      let K := hillSAPClosedCoreGraph D T
      let G := hillComplexL2Graph hq
      ∃ (s : Set (ℂ × ℂ)) (hs : IsCompact s),
        letI : CompactSpace s := isCompact_iff_compactSpace.mp hs
        ∃ Φ : C(s,ℂ) →⋆ₐ[ℂ] (HillComplexL2 →L[ℂ] HillComplexL2),
          G=hillS294RealGraph s Φ hillS294First hill_s294_first_measurable ∧
          K=hillS294RealGraph s Φ hillS294Second hill_s294_second_measurable ∧
          (hillS294RealResolution s Φ).proj (HillS294Curve (hillEndpointPolynomial A))=
            ContinuousLinearMap.id ℂ HillComplexL2 ∧
          HillSquareGraphSet K=(↑(hillS294RealGraph s Φ (hillS294Polynomial (hillEndpointPolynomial A))
            (hill_s294_polynomial_measurable (hillEndpointPolynomial A))) : Set (HillComplexL2 × HillComplexL2)) := by
  obtain ⟨A,m,P,hqs,hf,hA,hcard,hm,hsq,hself,_,hstrong⟩ := hill_sap_actual_lax_operator_closure hL hq hp hb
  let D := hillTestComplexCore
  let S := hillTestComplexify (hillTestHillEnd q hqs)
  let T := hillTestHermitianLax (hillTestLaxEnd m q P hqs hf)
  let K := hillSAPClosedCoreGraph D T
  let G := hillComplexL2Graph hq
  let R := hillEndpointPolynomial A
  obtain ⟨M,N,hM,hN,_⟩ := hstrong Complex.I Complex.I (by simp) (by simp)
  obtain ⟨C,F,hC,hF,_⟩ := hstrong (-Complex.I) (-Complex.I) (by simp) (by simp)
  have hsG : HillGraphSymmetric G := fun _ _ hx hy => hill_complex_l2_pair_symmetry hq hx hy
  have hsK : HillGraphSymmetric K := by
    intro x y hx hy
    have hy' := hy
    change K.adjoint = K at hself
    rw [← hself] at hy'
    exact (sub_eq_zero.mp ((Submodule.mem_adjoint_iff _ _).mp hy' x.1 x.2 hx)).symm
  have hvG (y : HillComplexL2) (hy : ((0:HillComplexL2),y)∈G) : y=0 :=
    hill_complex_l2_graph_vertical hq (0,y) hy rfl
  have hvK (y : HillComplexL2) (hy : ((0:HillComplexL2),y)∈K) : y=0 := by
    apply hill_closed_core_vertical D T hill_test_complex_core_dense _ (0,y) hy rfl
    intro x z
    exact hsK ((x:HillComplexL2),(T x:HillComplexL2)) ((z:HillComplexL2),(T z:HillComplexL2))
      (hill_closed_core_graph_mem D T x) (hill_closed_core_graph_mem D T z)
  have hi1 := hill_cayley_inverse hM hC
  have hi2 := hill_cayley_inverse hN hF
  have hU := hill_cayley_inner hsG hM
  have hV := hill_cayley_inner hsK hN
  obtain ⟨s,hs,Φ,hΦ1,hΦ2⟩ := hill_s293_unitary_joint_exists (hillCayley M) (hillCayley N)
    (hillCayleyBack C) (hillCayleyBack F) hi1.1 hi1.2 hi2.1 hi2.2 hU hV (hill_cayley_pair_commutes hstrong hM hN)
  let : CompactSpace s := isCompact_iff_compactSpace.mp hs
  have hu1 : star (Φ (hillS293Coord1 s))*Φ (hillS293Coord1 s)=1 := by
    rw [hΦ1]
    exact hill_s293_unitary_left _ _ hi1.1 hi1.2 hU
  have hu2 : star (Φ (hillS293Coord2 s))*Φ (hillS293Coord2 s)=1 := by
    rw [hΦ2]
    exact hill_s293_unitary_left _ _ hi2.1 hi2.2 hV
  have hG : G=hillS294RealGraph s Φ hillS294First hill_s294_first_measurable :=
    hill_s294_cayley_actual_graph Φ hM hvG (hillS293Coord1 s) hΦ1 hu1
  have hK : K=hillS294RealGraph s Φ hillS294Second hill_s294_second_measurable :=
    hill_s294_cayley_actual_graph Φ hN hvK (hillS293Coord2 s) hΦ2 hu2
  let a := hillS294First ∘ hillS294RealJoint s
  let b := hillS294Second ∘ hillS294RealJoint s
  have ha : Measurable a := hill_s294_first_measurable.comp (hill_s294_real_joint_measurable s)
  have hb' : Measurable b := hill_s294_second_measurable.comp (hill_s294_real_joint_measurable s)
  have hS (x : D) : ((x:HillComplexL2),(S x:HillComplexL2))∈hillS294Graph Φ a ha := by
    rw [← show G=hillS294Graph Φ a ha from hG]
    exact hill_test_complex_actual_graph hqs x
  have hT (x : D) : ((x:HillComplexL2),(T x:HillComplexL2))∈hillS294Graph Φ b hb' := by
    rw [← show K=hillS294Graph Φ b hb' from hK]
    exact hill_closed_core_graph_mem D T x
  have hpoly (x : D) : T (T x)=aeval S (R.map Complex.ofRealHom) x := by
    rw [show aeval S (R.map Complex.ofRealHom)=hillTestComplexify (hillTestPolyEnd q hqs R) from
      hill_test_polynomial_aeval q hqs R]
    exact hsq x
  have hcurve (v : HillComplexL2) : ∀ᵐ t ∂hillS293VectorMeasure Φ v,
      (hillS294Second (hillS294RealJoint s t))^2=hillS294Polynomial R (hillS294RealJoint s t) := by
    filter_upwards [hill_s294_common_core_curve Φ D hill_test_complex_core_dense S T (R.map Complex.ofRealHom) a b ha hb' hS hT hpoly v] with t ht
    change (hillS294Second (hillS294RealJoint s t))^2=(R.map Complex.ofRealHom).eval ((hillS294RealJoint s t).1:ℂ) at ht
    rw [hill_s294_polynomial_complex_eval] at ht
    exact ht
  refine ⟨A,m,P,hqs,hf,hA,hcard,hm,s,hs,Φ,hG,hK,hill_s294_real_curve_concentration s Φ R hcurve,?_⟩
  change HillSquareGraphSet K = _
  rw [hK]
  exact hill_s294_real_square_identity s Φ R hcurve

end S294ActualJoint
end SAP

namespace SAP
open Polynomial
section S294InverseSeeds

/-- Divisibility by a polynomial with distinct prescribed real roots. -/
theorem hill_s294_divisor_product_dvd (B : Finset ℝ) (Q : ℝ[X])
    (h : ∀ e∈B, Q.eval e=0) : hillEndpointPolynomial B ∣ Q := by
  classical
  induction B using Finset.induction_on generalizing Q with
  | empty => simp [hillEndpointPolynomial]
  | @insert e B he ih =>
    obtain ⟨V,hV⟩ := Polynomial.dvd_iff_isRoot.mpr (h e (Finset.mem_insert_self e B))
    have hv (b : ℝ) (hb : b∈B) : V.eval b=0 := by
      have hz := h b (Finset.mem_insert_of_mem hb)
      rw [hV,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] at hz
      exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (fun hh => he (hh ▸ hb)))
    obtain ⟨W,hW⟩ := ih V hv
    refine ⟨W,?_⟩
    have hP : hillEndpointPolynomial (insert e B)=(X-C e)*hillEndpointPolynomial B := by
      simp only [hillEndpointPolynomial,Finset.prod_insert he]
    rw [hV,hW,hP]
    ring

noncomputable def hillS294SeedP {m : ℕ} (μ : Fin m → ℝ) : ℝ[X] :=
  hillEndpointPolynomial (Finset.univ.image μ)

theorem hill_s294_seed_monic {m : ℕ} (μ : Fin m → ℝ) : (hillS294SeedP μ).Monic :=
  hill_endpoint_polynomial_monic _

theorem hill_s294_seed_degree {m : ℕ} (μ : Fin m → ℝ) (hμ : Function.Injective μ) :
    (hillS294SeedP μ).natDegree=m := by
  rw [hillS294SeedP,hill_real_endpoint_polynomial_natDegree,Finset.card_image_of_injective _ hμ]
  simp

theorem hill_s294_seed_root {m : ℕ} (μ : Fin m → ℝ) (i : Fin m) :
    (hillS294SeedP μ).eval (μ i)=0 := by
  apply (hill_endpoint_polynomial_root_iff _ _).mpr
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩

noncomputable def hillS294SeedNumerator (R : ℝ[X]) (q : ℝ) (P G : ℝ[X]) : ℝ[X] :=
  R-(X+C q)*P^2+C (1/4:ℝ)*G^2

theorem hill_s294_seed_numerator_root {m : ℕ} (μ ν : Fin m → ℝ) (R G : ℝ[X]) (q : ℝ)
    (hν : ∀ i, (ν i)^2= -R.eval (μ i)) (hG : ∀ i, G.eval (μ i)=2*ν i) (i : Fin m) :
    (hillS294SeedNumerator R q (hillS294SeedP μ) G).eval (μ i)=0 := by
  simp only [hillS294SeedNumerator,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,hill_s294_seed_root,hG]
  nlinarith [hν i]

theorem hill_s294_seed_numerator_dvd {m : ℕ} (μ ν : Fin m → ℝ) (R G : ℝ[X]) (q : ℝ)
    (hν : ∀ i, (ν i)^2= -R.eval (μ i)) (hG : ∀ i, G.eval (μ i)=2*ν i) :
    hillS294SeedP μ ∣ hillS294SeedNumerator R q (hillS294SeedP μ) G := by
  apply hill_s294_divisor_product_dvd
  intro e he
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  exact hill_s294_seed_numerator_root μ ν R G q hν hG i

theorem hill_s294_seed_second_jet {m : ℕ} (μ ν : Fin m → ℝ) (R G : ℝ[X]) (q : ℝ)
    (hν : ∀ i, (ν i)^2= -R.eval (μ i)) (hG : ∀ i, G.eval (μ i)=2*ν i) :
    ∃! J : ℝ[X], hillSpectralPolynomial q (hillS294SeedP μ) G J=R := by
  obtain ⟨V,hV⟩ := hill_s294_seed_numerator_dvd μ ν R G q hν hG
  have hJ : hillSpectralPolynomial q (hillS294SeedP μ) G (C 2*V)=R := by
    unfold hillS294SeedNumerator at hV
    unfold hillSpectralPolynomial
    have hc : C (1/2:ℝ)*C (2:ℝ) = (1:ℝ[X]) := by rw [← Polynomial.C_mul]; norm_num
    calc
      (X+C q)*(hillS294SeedP μ)^2+C (1/2)*hillS294SeedP μ*(C 2*V)-C (1/4)*G^2 =
          (X+C q)*(hillS294SeedP μ)^2+hillS294SeedP μ*V-C (1/4)*G^2 := by
        rw [show C (1/2:ℝ)*hillS294SeedP μ*(C 2*V)= (C (1/2:ℝ)*C 2)*(hillS294SeedP μ*V) by ring,hc,one_mul]
      _ = R := by linear_combination -hV
  refine ⟨C 2*V,hJ,?_⟩
  intro J h
  exact hill_initial_second_jet_unique q _ G J (C 2*V) R (hill_s294_seed_monic μ).ne_zero h hJ

/-- Abstract real divisors yield polynomial initial data without assuming a potential exists. -/
theorem hill_s294_abstract_seed_exists {m : ℕ} (μ ν : Fin m → ℝ) (R : ℝ[X]) (q : ℝ)
    (hμ : Function.Injective μ) (hν : ∀ i, (ν i)^2= -R.eval (μ i)) :
    ∃ P G J : ℝ[X], P.Monic ∧ P.natDegree=m ∧ (∀ i, P.eval (μ i)=0) ∧
      G.degree < (m:WithBot ℕ) ∧ (∀ i, G.eval (μ i)=2*ν i) ∧ hillSpectralPolynomial q P G J=R := by
  obtain ⟨G,hdeg,hG⟩ := hill_divisor_first_jet_interpolation μ ν hμ
  obtain ⟨J,hJ,_⟩ := hill_s294_seed_second_jet μ ν R G q hν hG
  exact ⟨hillS294SeedP μ,G,J,hill_s294_seed_monic μ,hill_s294_seed_degree μ hμ,
    hill_s294_seed_root μ,hdeg,hG,hJ⟩

noncomputable def hillS294GapPoint (a b θ : ℝ) : ℝ :=
  (a+b)/2+(b-a)/2*Real.cos θ

noncomputable def hillS294GapLift (a b : ℝ) (S : ℝ → ℝ) (θ : ℝ) : ℝ :=
  (b-a)/2*Real.sin θ*Real.sqrt (S (hillS294GapPoint a b θ))

theorem hill_s294_gap_point_bounds (a b θ : ℝ) (hab : a≤b) :
    a≤hillS294GapPoint a b θ ∧ hillS294GapPoint a b θ≤b := by
  unfold hillS294GapPoint
  constructor <;> nlinarith [Real.neg_one_le_cos θ,Real.cos_le_one θ,
    mul_nonneg (sub_nonneg.mpr hab) ((by linarith [Real.neg_one_le_cos θ] : 0≤Real.cos θ+1)),
    mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr (Real.cos_le_one θ))]

theorem hill_s294_gap_lift_square (a b θ : ℝ) (S : ℝ → ℝ)
    (hS : 0≤S (hillS294GapPoint a b θ)) :
    (hillS294GapLift a b S θ)^2= -((hillS294GapPoint a b θ-a)*(hillS294GapPoint a b θ-b)*S (hillS294GapPoint a b θ)) := by
  unfold hillS294GapLift
  rw [mul_pow,mul_pow,Real.sq_sqrt hS]
  generalize S (hillS294GapPoint a b θ)=s
  unfold hillS294GapPoint
  rw [show Real.sin θ ^ 2=1-Real.cos θ ^ 2 by nlinarith [Real.sin_sq_add_cos_sq θ]]
  ring

theorem hill_s294_gap_lift_branch (a b θ : ℝ) (S : ℝ → ℝ) (h : Real.sin θ=0) :
    hillS294GapLift a b S θ=0 := by simp [hillS294GapLift,h]

theorem hill_s294_gap_points_injective {m : ℕ} (a b θ : Fin m → ℝ)
    (hab : ∀ i, a i≤b i) (hsep : ∀ i j, i≠j → b i<a j ∨ b j<a i) :
    Function.Injective (fun i => hillS294GapPoint (a i) (b i) (θ i)) := by
  intro i j h
  by_contra hn
  have hi := hill_s294_gap_point_bounds (a i) (b i) (θ i) (hab i)
  have hj := hill_s294_gap_point_bounds (a j) (b j) (θ j) (hab j)
  rcases hsep i j hn with hs | hs <;> linarith [hi.1,hi.2,hj.1,hj.2]

noncomputable def hillS294DivisorDenominator {m : ℕ} (μ : Fin m → ℝ) (i : Fin m) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, (μ i-μ j)

theorem hill_s294_divisor_denominator_ne {m : ℕ} (μ : Fin m → ℝ) (hμ : Function.Injective μ) (i : Fin m) :
    hillS294DivisorDenominator μ i≠0 := by
  classical
  unfold hillS294DivisorDenominator
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1 (hμ h).symm)

noncomputable def hillS294AngularVelocity (S : ℝ → ℝ) (μ d : ℝ) : ℝ := 2*Real.sqrt (S μ)/d

theorem hill_s294_angular_velocity_ne (S : ℝ → ℝ) (μ d : ℝ) (hS : 0<S μ) (hd : d≠0) :
    hillS294AngularVelocity S μ d≠0 := by
  unfold hillS294AngularVelocity
  exact div_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt (Real.sqrt_pos.2 hS))) hd

theorem hill_s294_angular_dubrovin (a b : ℝ) (S : ℝ → ℝ) (θ : ℝ → ℝ) (t d : ℝ)
    (hθ : HasDerivAt θ (hillS294AngularVelocity S (hillS294GapPoint a b (θ t)) d) t) :
    HasDerivAt (fun x => hillS294GapPoint a b (θ x))
      (-2*hillS294GapLift a b S (θ t)/d) t := by
  have h := ((Real.hasDerivAt_cos (θ t)).comp t hθ).const_mul ((b-a)/2)
  have hh := (hasDerivAt_const t ((a+b)/2)).add h
  convert hh using 1
  · unfold hillS294GapPoint
    rfl
  · unfold hillS294GapLift hillS294AngularVelocity
    ring

end S294InverseSeeds
end SAP

#print axioms SAP.hill_s294_rep_unique
#print axioms SAP.hill_s294_rep_congr
#print axioms SAP.hill_s294_rep_zero
#print axioms SAP.hill_s294_rep_one
#print axioms SAP.hill_s294_rep_add
#print axioms SAP.hill_s294_rep_smul
#print axioms SAP.hill_s294_rep_sub
#print axioms SAP.hill_s294_rep_mul
#print axioms SAP.hill_s294_rep_commute
#print axioms SAP.hill_s294_rep_sum
#print axioms SAP.hill_s294_rep_indicator
#print axioms SAP.hill_s294_rep_continuous
#print axioms SAP.hill_s294_rep_simple
#print axioms SAP.hill_s294_rep_bounded_model
#print axioms SAP.hill_s294_rep_bound
#print axioms SAP.hill_s294_multiplier_limit
#print axioms SAP.hill_s294_bounded_exists
#print axioms SAP.hill_s294_bounded_rep
#print axioms SAP.hill_s294_bounded_independent
#print axioms SAP.hill_s294_rep_injective
#print axioms SAP.hill_s294_rep_ae_eq
#print axioms SAP.hill_s294_scale_ne
#print axioms SAP.hill_s294_scale_measurable
#print axioms SAP.hill_s294_numerator_measurable
#print axioms SAP.hill_s294_scale_bound
#print axioms SAP.hill_s294_numerator_bound
#print axioms SAP.hill_s294_fraction_scalar
#print axioms SAP.hill_s294_cut_measurable
#print axioms SAP.hill_s294_cut_eventual
#print axioms SAP.hill_s294_cut_inverse_measurable
#print axioms SAP.hill_s294_cut_inverse_bound
#print axioms SAP.hill_s294_cut_inverse_product
#print axioms SAP.hill_s294_B_rep
#print axioms SAP.hill_s294_A_rep
#print axioms SAP.hill_s294_B_injective
#print axioms SAP.hill_s294_graph_closed
#print axioms SAP.hill_s294_graph_single
#print axioms SAP.hill_s294_graph_cyclic
#print axioms SAP.hill_s294_projection_cut_limit
#print axioms SAP.hill_s294_inverse_cut_rep
#print axioms SAP.hill_s294_inverse_cut_operator_product
#print axioms SAP.hill_s294_cyclic_range_closed
#print axioms SAP.hill_s294_graph_cyclic_range
#print axioms SAP.hill_s294_graph_cyclic_domain
#print axioms SAP.hill_s294_graph_domain
#print axioms SAP.hill_s294_graph_cut_dense
#print axioms SAP.hill_s294_graph_dense_domain
#print axioms SAP.hill_s294_graph_ae_congr
#print axioms SAP.hill_s294_fixed_projection_zero
#print axioms SAP.hill_s294_pole_ae
#print axioms SAP.hill_s294_unitary_scalar_ae
#print axioms SAP.hill_s294_real_inverse_measurable
#print axioms SAP.hill_s294_inverse_im_zero
#print axioms SAP.hill_s294_real_inverse_identity
#print axioms SAP.hill_s294_real_inverse_cayley
#print axioms SAP.hill_s294_cayley_actual_graph
#print axioms SAP.hill_s294_real_joint_measurable
#print axioms SAP.hill_s294_real_resolution_symmetric
#print axioms SAP.hill_s294_real_graph_closed
#print axioms SAP.hill_s294_real_graph_domain
#print axioms SAP.hill_s294_real_graph_dense
#print axioms SAP.hill_s294_real_projection_rep
#print axioms SAP.hill_s294_graph_one
#print axioms SAP.hill_s294_graph_zero
#print axioms SAP.hill_s294_graph_sum_value
#print axioms SAP.hill_s294_graph_scalar_value
#print axioms SAP.hill_s294_graph_product_value
#print axioms SAP.hill_s294_graph_bounded_value
#print axioms SAP.hill_s294_square_memLp
#print axioms SAP.hill_s294_graph_square_exact
#print axioms SAP.hill_s294_core_polynomial
#print axioms SAP.hill_s294_dense_annihilator
#print axioms SAP.hill_s294_common_core_curve
#print axioms SAP.hill_s294_curve_closed
#print axioms SAP.hill_s294_curve_measurable
#print axioms SAP.hill_s294_first_measurable
#print axioms SAP.hill_s294_second_measurable
#print axioms SAP.hill_s294_polynomial_measurable
#print axioms SAP.hill_s294_polynomial_complex_eval
#print axioms SAP.hill_s294_real_curve_concentration
#print axioms SAP.hill_s294_real_square_identity
#print axioms SAP.hill_s294_actual_real_joint_calculus
#print axioms SAP.hill_s294_divisor_product_dvd
#print axioms SAP.hill_s294_seed_monic
#print axioms SAP.hill_s294_seed_degree
#print axioms SAP.hill_s294_seed_root
#print axioms SAP.hill_s294_seed_numerator_root
#print axioms SAP.hill_s294_seed_numerator_dvd
#print axioms SAP.hill_s294_seed_second_jet
#print axioms SAP.hill_s294_abstract_seed_exists
#print axioms SAP.hill_s294_gap_point_bounds
#print axioms SAP.hill_s294_gap_lift_square
#print axioms SAP.hill_s294_gap_lift_branch
#print axioms SAP.hill_s294_gap_points_injective
#print axioms SAP.hill_s294_divisor_denominator_ne
#print axioms SAP.hill_s294_angular_velocity_ne
#print axioms SAP.hill_s294_angular_dubrovin



namespace SAP
open Polynomial

/-! S295: constructive inverse spectral reconstruction. The real curve is
specified before the potential. The angular dynamics is regular at both
ends of every open gap. Periodicity is a return condition, not an automatic
consequence of a finite-gap curve. -/

structure HillS295Curve (m : ℕ) where
  R : ℝ[X]
  a : Fin m → ℝ
  b : Fin m → ℝ
  S : Fin m → ℝ[X]
  monic : R.Monic
  degree : R.natDegree = 2*m+1
  width : ∀ i, a i < b i
  separate : ∀ i j, i ≠ j → b i < a j ∨ b j < a i
  factor : ∀ i, R = (X-C (a i))*(X-C (b i))*S i
  positive : ∀ i x, x ∈ Icc (a i) (b i) → 0 < (S i).eval x

noncomputable def hillS295Mu {m : ℕ} (c : HillS295Curve m) (θ : Fin m → ℝ) : Fin m → ℝ :=
  fun i => hillS294GapPoint (c.a i) (c.b i) (θ i)

noncomputable def hillS295Nu {m : ℕ} (c : HillS295Curve m) (θ : Fin m → ℝ) : Fin m → ℝ :=
  fun i => hillS294GapLift (c.a i) (c.b i) (fun x => (c.S i).eval x) (θ i)

noncomputable def hillS295FieldOnMu {m : ℕ} (c : HillS295Curve m) (μ : Fin m → ℝ) : Fin m → ℝ :=
  fun i => hillS294AngularVelocity (fun x => (c.S i).eval x) (μ i) (hillS294DivisorDenominator μ i)

noncomputable def hillS295Field {m : ℕ} (c : HillS295Curve m) (θ : Fin m → ℝ) : Fin m → ℝ :=
  hillS295FieldOnMu c (hillS295Mu c θ)

/-- The finite product of distinct separated gap intervals. -/
def hillS295Box {m : ℕ} (c : HillS295Curve m) : Set (Fin m → ℝ) := Icc c.a c.b

section InverseCurve
variable {m : ℕ} (c : HillS295Curve m)

theorem hill_s295_box_compact : IsCompact (hillS295Box c) := by
  unfold hillS295Box
  exact isCompact_Icc

theorem hill_s295_box_convex : Convex ℝ (hillS295Box c) := by
  unfold hillS295Box
  exact convex_Icc _ _

theorem hill_s295_mu_box (θ : Fin m → ℝ) : hillS295Mu c θ ∈ hillS295Box c := by
  constructor
  · intro i; exact (hill_s294_gap_point_bounds (c.a i) (c.b i) (θ i) (c.width i).le).1
  · intro i; exact (hill_s294_gap_point_bounds (c.a i) (c.b i) (θ i) (c.width i).le).2

theorem hill_s295_box_injective {μ : Fin m → ℝ} (hμ : μ ∈ hillS295Box c) : Function.Injective μ := by
  intro i j hij
  by_contra hn
  rcases c.separate i j hn with h | h
  · have h1 := hμ.2 i
    have h2 := hμ.1 j
    linarith
  · have h1 := hμ.2 j
    have h2 := hμ.1 i
    linarith

theorem hill_s295_box_denominator {μ : Fin m → ℝ} (hμ : μ ∈ hillS295Box c) (i : Fin m) :
    hillS294DivisorDenominator μ i ≠ 0 :=
  hill_s294_divisor_denominator_ne μ (hill_s295_box_injective c hμ) i

theorem hill_s295_box_factor_pos {μ : Fin m → ℝ} (hμ : μ ∈ hillS295Box c) (i : Fin m) :
    0 < (c.S i).eval (μ i) := c.positive i _ ⟨hμ.1 i,hμ.2 i⟩

theorem hill_s295_mu_injective (θ : Fin m → ℝ) : Function.Injective (hillS295Mu c θ) :=
  hill_s295_box_injective c (hill_s295_mu_box c θ)

theorem hill_s295_mu_denominator (θ : Fin m → ℝ) (i : Fin m) :
    hillS294DivisorDenominator (hillS295Mu c θ) i ≠ 0 :=
  hill_s295_box_denominator c (hill_s295_mu_box c θ) i

theorem hill_s295_factor_eval (i : Fin m) (x : ℝ) :
    c.R.eval x = (x-c.a i)*(x-c.b i)*(c.S i).eval x := by
  conv_lhs => rw [c.factor i]
  simp

theorem hill_s295_gap_curve_sign (i : Fin m) {x : ℝ} (hx : x ∈ Icc (c.a i) (c.b i)) :
    c.R.eval x ≤ 0 := by
  rw [hill_s295_factor_eval c i]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.1) (sub_nonpos.mpr hx.2)) (c.positive i x hx).le

theorem hill_s295_gap_curve_strict (i : Fin m) {x : ℝ} (hx : x ∈ Ioo (c.a i) (c.b i)) :
    c.R.eval x < 0 := by
  rw [hill_s295_factor_eval c i]
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (sub_pos.mpr hx.1) (sub_neg.mpr hx.2)) (c.positive i x ⟨hx.1.le,hx.2.le⟩)

theorem hill_s295_gap_left_root (i : Fin m) : c.R.eval (c.a i)=0 := by
  rw [hill_s295_factor_eval c i]; ring

theorem hill_s295_gap_right_root (i : Fin m) : c.R.eval (c.b i)=0 := by
  rw [hill_s295_factor_eval c i]; ring

theorem hill_s295_gap_derivative_eval (i : Fin m) (x : ℝ) :
    c.R.derivative.eval x = (2*x-c.a i-c.b i)*(c.S i).eval x +
      (x-c.a i)*(x-c.b i)*(c.S i).derivative.eval x := by
  conv_lhs => rw [c.factor i]
  simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
  ring

theorem hill_s295_gap_left_simple (i : Fin m) : c.R.derivative.eval (c.a i) < 0 := by
  rw [hill_s295_gap_derivative_eval c i]
  have h := c.positive i (c.a i) ⟨le_rfl,(c.width i).le⟩
  have hh := mul_neg_of_neg_of_pos (sub_neg.mpr (c.width i)) h
  linarith only [show (2*c.a i-c.a i-c.b i)*(c.S i).eval (c.a i)+
    (c.a i-c.a i)*(c.a i-c.b i)*(c.S i).derivative.eval (c.a i) =
    (c.a i-c.b i)*(c.S i).eval (c.a i) by ring,hh]

theorem hill_s295_gap_right_simple (i : Fin m) : 0 < c.R.derivative.eval (c.b i) := by
  rw [hill_s295_gap_derivative_eval c i]
  have h := c.positive i (c.b i) ⟨(c.width i).le,le_rfl⟩
  have hh := mul_pos (sub_pos.mpr (c.width i)) h
  linarith only [show (2*c.b i-c.a i-c.b i)*(c.S i).eval (c.b i)+
    (c.b i-c.a i)*(c.b i-c.b i)*(c.S i).derivative.eval (c.b i) =
    (c.b i-c.a i)*(c.S i).eval (c.b i) by ring,hh]

theorem hill_s295_lift_curve (θ : Fin m → ℝ) (i : Fin m) :
    (hillS295Nu c θ i)^2 = -c.R.eval (hillS295Mu c θ i) := by
  rw [hill_s295_factor_eval c i]
  exact hill_s294_gap_lift_square _ _ _ _ (hill_s295_box_factor_pos c (hill_s295_mu_box c θ) i).le

theorem hill_s295_angular_field_ne (θ : Fin m → ℝ) (i : Fin m) : hillS295Field c θ i ≠ 0 :=
  hill_s294_angular_velocity_ne (fun x => (c.S i).eval x) (hillS295Mu c θ i) _ (hill_s295_box_factor_pos c (hill_s295_mu_box c θ) i)
    (hill_s295_mu_denominator c θ i)

/-- Uniform separation holds over the full product of closed gaps, not just one trajectory. -/
theorem hill_s295_separation_uniform (i j : Fin m) (hij : i ≠ j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ μ ∈ hillS295Box c, δ ≤ |μ i-μ j| := by
  rcases c.separate i j hij with h | h
  · refine ⟨c.a j-c.b i,sub_pos.mpr h,?_⟩
    intro μ hμ
    have h1 := hμ.2 i
    have h2 := hμ.1 j
    have h3 := neg_le_abs (μ i-μ j)
    linarith
  · refine ⟨c.a i-c.b j,sub_pos.mpr h,?_⟩
    intro μ hμ
    have h1 := hμ.2 j
    have h2 := hμ.1 i
    have h3 := le_abs_self (μ i-μ j)
    linarith

/-- A positive factor on each compact gap has a strictly positive minimum. -/
theorem hill_s295_factor_uniform_positive (i : Fin m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Icc (c.a i) (c.b i), δ ≤ (c.S i).eval x := by
  have hn : (Icc (c.a i) (c.b i)).Nonempty := ⟨c.a i,le_rfl,(c.width i).le⟩
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn hn (c.S i).continuous.continuousOn
  exact ⟨(c.S i).eval x,c.positive i x hx,fun y hy => hmin hy⟩

theorem hill_s295_polynomial_contDiff (P : ℝ[X]) {n : WithTop ENat} :
    ContDiff ℝ n (fun x : ℝ => P.eval x) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
  | monomial k a => simpa only [Polynomial.eval_monomial] using
      (contDiff_const.mul (contDiff_id.pow k) : ContDiff ℝ n (fun x : ℝ => a*x^k))

theorem hill_s295_denominator_smooth (i : Fin m) {n : WithTop ENat} :
    ContDiff ℝ n (fun μ : Fin m → ℝ => hillS294DivisorDenominator μ i) := by
  unfold hillS294DivisorDenominator
  classical
  generalize Finset.univ.erase i = S
  induction S using Finset.induction_on with
  | empty => simpa using (contDiff_const : ContDiff ℝ n (fun _ : Fin m → ℝ => (1 : ℝ)))
  | @insert j S hj ih =>
    simp only [Finset.prod_insert hj]
    exact ((contDiff_apply ℝ (fun _ : Fin m => ℝ) i).sub (contDiff_apply ℝ (fun _ : Fin m => ℝ) j)).mul ih

theorem hill_s295_field_on_box_smooth_at {μ : Fin m → ℝ} (hμ : μ ∈ hillS295Box c) {n : WithTop ENat} :
    ContDiffAt ℝ n (hillS295FieldOnMu c) μ := by
  apply contDiffAt_pi.mpr
  intro i
  have hS : ContDiff ℝ n (fun z : Fin m → ℝ => (c.S i).eval (z i)) :=
    (hill_s295_polynomial_contDiff (c.S i)).comp (contDiff_apply ℝ (fun _ : Fin m => ℝ) i)
  have hs := hS.contDiffAt.sqrt (ne_of_gt (hill_s295_box_factor_pos c hμ i))
  have hd : ContDiffAt ℝ n (fun z : Fin m → ℝ => hillS294DivisorDenominator z i) μ :=
    (hill_s295_denominator_smooth i (n:=n)).contDiffAt
  change ContDiffAt ℝ n (fun z : Fin m → ℝ => 2 * Real.sqrt ((c.S i).eval (z i)) / hillS294DivisorDenominator z i) μ
  exact ((contDiffAt_const : ContDiffAt ℝ n (fun _ : Fin m → ℝ => (2 : ℝ)) μ).mul hs).div hd (hill_s295_box_denominator c hμ i)

theorem hill_s295_mu_smooth {n : WithTop ENat} : ContDiff ℝ n (hillS295Mu c) := by
  apply contDiff_pi.mpr
  intro i
  change ContDiff ℝ n (fun θ : Fin m → ℝ => (c.a i+c.b i)/2+(c.b i-c.a i)/2*Real.cos (θ i))
  exact contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_apply ℝ (fun _ : Fin m => ℝ) i)))

theorem hill_s295_field_smooth {n : WithTop ENat} : ContDiff ℝ n (hillS295Field c) := by
  apply contDiff_iff_contDiffAt.mpr
  intro θ
  exact (hill_s295_field_on_box_smooth_at c (hill_s295_mu_box c θ)).comp θ
    (hill_s295_mu_smooth c).contDiffAt

theorem hill_s295_field_bounded : ∃ M : ℝ≥0, ∀ θ, ‖hillS295Field c θ‖ ≤ (M:ℝ) := by
  have hcont : ContinuousOn (fun μ => ‖hillS295FieldOnMu c μ‖) (hillS295Box c) := by
    intro μ hμ
    exact ((hill_s295_field_on_box_smooth_at c hμ (n:=1)).continuousAt.norm).continuousWithinAt
  obtain ⟨M,hM⟩ := ((hill_s295_box_compact c).image_of_continuousOn hcont).bddAbove
  refine ⟨⟨max M 0,le_max_right _ _⟩,?_⟩
  intro θ
  exact (hM ⟨hillS295Mu c θ,hill_s295_mu_box c θ,rfl⟩).trans (le_max_left _ _)

/-- Compact convex domain for the smooth rational-radical field. -/
theorem hill_s295_field_on_box_lipschitz : ∃ K : ℝ≥0, LipschitzOnWith K (hillS295FieldOnMu c) (hillS295Box c) := by
  have hcont : ContinuousOn (fun μ => ‖fderiv ℝ (hillS295FieldOnMu c) μ‖) (hillS295Box c) := by
    intro μ hμ
    have h := hill_s295_field_on_box_smooth_at c hμ (n:=1)
    exact ((h.continuousAt_fderiv (by norm_num)).norm).continuousWithinAt
  obtain ⟨M,hM⟩ := ((hill_s295_box_compact c).image_of_continuousOn hcont).bddAbove
  let K : ℝ≥0 := ⟨max M 0,le_max_right _ _⟩
  refine ⟨K,?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hd := (hill_s295_box_convex c).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hill_s295_field_on_box_smooth_at c hz (n:=1)).differentiableAt (by norm_num))
    (C:=(K:ℝ)) (fun z hz => (hM ⟨z,hz,rfl⟩).trans (le_max_left _ _)) hy hx
  simpa only [dist_eq_norm] using hd

theorem hill_s295_mu_lipschitz : ∃ K : ℝ≥0, LipschitzWith K (hillS295Mu c) := by
  classical
  let M : ℝ := ∑ i : Fin m, |(c.b i-c.a i)/2|
  have hM : 0 ≤ M := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  refine ⟨⟨M,hM⟩,LipschitzWith.of_dist_le_mul ?_⟩
  intro θ η
  change dist (hillS295Mu c θ) (hillS295Mu c η) ≤ M * dist θ η
  rw [dist_eq_norm,pi_norm_le_iff_of_nonneg (mul_nonneg hM (dist_nonneg))]
  intro i
  change |hillS295Mu c θ i-hillS295Mu c η i| ≤ M*dist θ η
  have hC : |(c.b i-c.a i)/2| ≤ M := by
    dsimp only [M]
    exact Finset.single_le_sum (f := fun j : Fin m => |(c.b j-c.a j)/2|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have hp : dist (θ i) (η i) ≤ dist θ η := dist_le_pi_dist θ η i
  have hcos := Real.lipschitzWith_cos.dist_le_mul (θ i) (η i)
  simp only [NNReal.coe_one,one_mul,Real.dist_eq] at hcos
  have he : hillS295Mu c θ i-hillS295Mu c η i = ((c.b i-c.a i)/2)*(Real.cos (θ i)-Real.cos (η i)) := by
    unfold hillS295Mu hillS294GapPoint; ring
  rw [he,abs_mul]
  exact mul_le_mul hC (hcos.trans (by simpa only [Real.dist_eq] using hp)) (abs_nonneg _) hM

theorem hill_s295_field_lipschitz : ∃ K : ℝ≥0, LipschitzWith K (hillS295Field c) := by
  obtain ⟨K,hK⟩ := hill_s295_field_on_box_lipschitz c
  obtain ⟨M,hM⟩ := hill_s295_mu_lipschitz c
  refine ⟨K*M,LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  calc
    dist (hillS295Field c x) (hillS295Field c y) ≤ (K:ℝ)*dist (hillS295Mu c x) (hillS295Mu c y) :=
      hK.dist_le_mul (hillS295Mu c x) (hill_s295_mu_box c x) (hillS295Mu c y) (hill_s295_mu_box c y)
    _ ≤ (K:ℝ)*((M:ℝ)*dist x y) := mul_le_mul_of_nonneg_left (hM.dist_le_mul x y) K.coe_nonneg
    _ = ((K*M:ℝ≥0):ℝ)*dist x y := by push_cast; ring

end InverseCurve

/-! Bounded globally Lipschitz fields: solve on arbitrarily large closed
intervals, identify their restrictions by uniqueness, and glue locally.
No global existence axiom or assumed integral curve is used. -/
section GlobalFlow
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem hill_s295_ode_on_interval (f : V → V) (K M : ℝ≥0) (hK : LipschitzWith K f)
    (hM : ∀ x, ‖f x‖ ≤ (M:ℝ)) (x₀ : V) (r : ℝ≥0) :
    ∃ u : ℝ → V, u 0=x₀ ∧ ∀ t ∈ Ioo (-(r:ℝ)) (r:ℝ), HasDerivAt u (f (u t)) t := by
  let t₀ : Icc (-(r:ℝ)) (r:ℝ) := ⟨0,by exact ⟨neg_nonpos.mpr r.coe_nonneg,r.coe_nonneg⟩⟩
  have hf : IsPicardLindelof (fun (_ : ℝ) => f) t₀ x₀ (M*r) 0 M K := by
    apply IsPicardLindelof.of_time_independent (fun x _ => hM x) hK.lipschitzOnWith
    simp [t₀]
  obtain ⟨u,hu,hd⟩ := hf.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨u,hu,?_⟩
  intro t ht
  exact (hd t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

omit [CompleteSpace V] in
theorem hill_s295_ode_overlap (f : V → V) (K : ℝ≥0) (hK : LipschitzWith K f)
    (u v : ℝ → V) {r : ℝ} (hr : 0 < r) (h0 : u 0=v 0)
    (hu : ∀ t ∈ Ioo (-r) r, HasDerivAt u (f (u t)) t)
    (hv : ∀ t ∈ Ioo (-r) r, HasDerivAt v (f (v t)) t) : Set.EqOn u v (Ioo (-r) r) := by
  exact ODE_solution_unique_of_mem_Ioo (v:=fun _ => f) (s:=fun _ => Set.univ)
    (fun _ _ => hK.lipschitzOnWith) (show (0:ℝ) ∈ Ioo (-r) r from ⟨by linarith,hr⟩)
    (fun t ht => ⟨hu t ht,Set.mem_univ _⟩) (fun t ht => ⟨hv t ht,Set.mem_univ _⟩) h0

theorem hill_s295_ode_global_exists (f : V → V) (K M : ℝ≥0) (hK : LipschitzWith K f)
    (hM : ∀ x, ‖f x‖ ≤ (M:ℝ)) (x₀ : V) :
    ∃ u : ℝ → V, u 0=x₀ ∧ ∀ t, HasDerivAt u (f (u t)) t := by
  classical
  have hex (n : ℕ) : ∃ u : ℝ → V, u 0=x₀ ∧
      ∀ t ∈ Ioo (-((n:ℝ)+1)) ((n:ℝ)+1), HasDerivAt u (f (u t)) t := by
    exact hill_s295_ode_on_interval f K M hK hM x₀ (⟨(n:ℝ)+1,by positivity⟩ : ℝ≥0)
  choose u hu hd using hex
  have hagree (n k : ℕ) (hnk : n ≤ k) : Set.EqOn (u n) (u k) (Ioo (-((n:ℝ)+1)) ((n:ℝ)+1)) := by
    apply hill_s295_ode_overlap f K hK (u n) (u k) (by positivity) ((hu n).trans (hu k).symm) (hd n)
    intro t ht
    have hnk' : (n:ℝ) ≤ k := by exact_mod_cast hnk
    exact hd k t ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hN (t : ℝ) : ∃ n : ℕ, t ∈ Ioo (-((n:ℝ)+1)) ((n:ℝ)+1) := by
    obtain ⟨n,hn⟩ := exists_nat_gt |t|
    exact ⟨n,by constructor <;> linarith [neg_abs_le t,le_abs_self t]⟩
  let N : ℝ → ℕ := fun t => Classical.choose (hN t)
  have hNmem (t : ℝ) : t ∈ Ioo (-((N t:ℝ)+1)) ((N t:ℝ)+1) := Classical.choose_spec (hN t)
  let w : ℝ → V := fun t => u (N t) t
  have hw (n : ℕ) (t : ℝ) (ht : t ∈ Ioo (-((n:ℝ)+1)) ((n:ℝ)+1)) : w t = u n t := by
    exact (hagree (N t) (max (N t) n) (le_max_left _ _) (hNmem t)).trans
      (hagree n (max (N t) n) (le_max_right _ _) ht).symm
  refine ⟨w,hu (N 0),?_⟩
  intro t
  have ht := hNmem t
  have he : w =ᶠ[𝓝 t] u (N t) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact hw (N t) s hs
  rw [hw (N t) t ht]
  exact (hd (N t) t ht).congr_of_eventuallyEq he

omit [CompleteSpace V] in
theorem hill_s295_ode_global_unique (f : V → V) (K : ℝ≥0) (hK : LipschitzWith K f)
    (u v : ℝ → V) (hu : ∀ t, HasDerivAt u (f (u t)) t) (hv : ∀ t, HasDerivAt v (f (v t)) t)
    {t₀ : ℝ} (h0 : u t₀=v t₀) : u=v := by
  exact ODE_solution_unique_univ (v:=fun _ => f) (s:=fun _ => Set.univ)
    (fun _ => hK.lipschitzOnWith) (fun t => ⟨hu t,Set.mem_univ _⟩)
    (fun t => ⟨hv t,Set.mem_univ _⟩) h0

end GlobalFlow

section AngularDynamics
variable {m : ℕ} (c : HillS295Curve m)

/-- Existence for every angular seed, globally on the real line. -/
theorem hill_s295_global_angular_exists (θ₀ : Fin m → ℝ) :
    ∃ θ : ℝ → (Fin m → ℝ), θ 0=θ₀ ∧ ∀ t, HasDerivAt θ (hillS295Field c (θ t)) t := by
  obtain ⟨K,hK⟩ := hill_s295_field_lipschitz c
  obtain ⟨M,hM⟩ := hill_s295_field_bounded c
  exact hill_s295_ode_global_exists _ K M hK hM θ₀

theorem hill_s295_global_angular_unique (θ η : ℝ → (Fin m → ℝ))
    (hθ : ∀ t, HasDerivAt θ (hillS295Field c (θ t)) t)
    (hη : ∀ t, HasDerivAt η (hillS295Field c (η t)) t) {t₀ : ℝ} (h0 : θ t₀=η t₀) : θ=η := by
  obtain ⟨K,hK⟩ := hill_s295_field_lipschitz c
  exact hill_s295_ode_global_unique _ K hK θ η hθ hη h0

theorem hill_s295_global_angular_exists_unique (θ₀ : Fin m → ℝ) :
    ∃! θ : ℝ → (Fin m → ℝ), θ 0=θ₀ ∧ ∀ t, HasDerivAt θ (hillS295Field c (θ t)) t := by
  obtain ⟨θ,h0,hθ⟩ := hill_s295_global_angular_exists c θ₀
  exact ⟨θ,⟨h0,hθ⟩,fun η h => hill_s295_global_angular_unique c η θ h.2 hθ (h.1.trans h0.symm)⟩

theorem hill_s295_angular_smooth (θ : ℝ → (Fin m → ℝ))
    (hθ : ∀ t, HasDerivAt θ (hillS295Field c (θ t)) t) :
    ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) θ := by
  apply contDiff_infty.mpr
  intro n
  induction n with
  | zero => exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr (fun t => (hθ t).continuousAt))
  | succ n ih =>
    have he : deriv θ=hillS295Field c ∘ θ := funext (fun t => (hθ t).deriv)
    have hc : ContDiff ℝ (↑n : WithTop ENat) (hillS295Field c ∘ θ) := (hill_s295_field_smooth c).comp ih
    have hh : ContDiff ℝ ((↑n : WithTop ENat)+1) θ :=
      contDiff_succ_iff_deriv.mpr ⟨fun t => (hθ t).differentiableAt,by simp,by rw [he]; exact hc⟩
    simpa only [Nat.cast_succ] using hh

theorem hill_s295_mu_trajectory_smooth (θ : ℝ → (Fin m → ℝ))
    (hθ : ∀ t, HasDerivAt θ (hillS295Field c (θ t)) t) (i : Fin m) :
    HillSmooth (fun t => hillS295Mu c (θ t) i) := by
  exact (contDiff_apply ℝ (fun _ : Fin m => ℝ) i).comp ((hill_s295_mu_smooth c).comp (hill_s295_angular_smooth c θ hθ))

theorem hill_s295_angular_coordinate (θ : ℝ → (Fin m → ℝ))
    (hθ : ∀ t, HasDerivAt θ (hillS295Field c (θ t)) t) (t : ℝ) (i : Fin m) :
    HasDerivAt (fun x => θ x i) (hillS295Field c (θ t) i) t := by
  exact (hasDerivAt_pi.mp (hθ t)) i

theorem hill_s295_mu_dubrovin (θ : ℝ → (Fin m → ℝ))
    (hθ : ∀ t, HasDerivAt θ (hillS295Field c (θ t)) t) (t : ℝ) (i : Fin m) :
    HasDerivAt (fun x => hillS295Mu c (θ x) i)
      (-2*hillS295Nu c (θ t) i/hillS294DivisorDenominator (hillS295Mu c (θ t)) i) t :=
  hill_s294_angular_dubrovin (c.a i) (c.b i) (fun x => (c.S i).eval x) (fun x => θ x i) t
    (hillS294DivisorDenominator (hillS295Mu c (θ t)) i) (hill_s295_angular_coordinate c θ hθ t i)

/-- Algebraic derivative at a branch point as well as in the interior.
No cancellation by the vanishing lifted coordinate occurs. -/
theorem hill_s295_nu_dubrovin (θ : ℝ → (Fin m → ℝ))
    (hθ : ∀ t, HasDerivAt θ (hillS295Field c (θ t)) t) (t : ℝ) (i : Fin m) :
    HasDerivAt (fun x => hillS295Nu c (θ x) i)
      (c.R.derivative.eval (hillS295Mu c (θ t) i)/hillS294DivisorDenominator (hillS295Mu c (θ t)) i) t := by
  let a := c.a i
  let b := c.b i
  let μ := hillS295Mu c (θ t) i
  let d := hillS294DivisorDenominator (hillS295Mu c (θ t)) i
  let s := (c.S i).eval μ
  let v := (c.S i).derivative.eval μ
  have hs : 0<s := hill_s295_box_factor_pos c (hill_s295_mu_box c (θ t)) i
  have hd : d≠0 := hill_s295_mu_denominator c (θ t) i
  have hsq := Real.sq_sqrt hs.le
  have hsn : Real.sqrt s≠0 := (Real.sqrt_pos.2 hs).ne'
  have hc := hill_s295_angular_coordinate c θ hθ t i
  change HasDerivAt (fun x => θ x i) (2*Real.sqrt s/d) t at hc
  have hm := hill_s295_mu_dubrovin c θ hθ t i
  change HasDerivAt (fun x => hillS295Mu c (θ x) i)
    (-2*((b-a)/2*Real.sin (θ t i)*Real.sqrt s)/d) t at hm
  have hS := ((c.S i).hasDerivAt μ).comp t hm
  have hroot := hS.sqrt hs.ne'
  have hsin := (Real.hasDerivAt_sin (θ t i)).comp t hc
  have hh := (hsin.const_mul ((b-a)/2)).mul hroot
  apply hh.congr_deriv
  rw [hill_s295_gap_derivative_eval c i]
  change _ = ((2*μ-a-b)*s+(μ-a)*(μ-b)*v)/d
  have hμ : μ=(a+b)/2+(b-a)/2*Real.cos (θ t i) := rfl
  change (b-a)/2*(Real.cos (θ t i)*(2*Real.sqrt s/d))*Real.sqrt s + (b-a)/2*Real.sin (θ t i)*(v*(-2*((b-a)/2*Real.sin (θ t i)*Real.sqrt s)/d)/(2*Real.sqrt s)) = _
  have hfirst : (b-a)/2*(Real.cos (θ t i)*(2*Real.sqrt s/d))*Real.sqrt s =
      (b-a)*Real.cos (θ t i)*s/d := by
    calc
      _ = (b-a)*Real.cos (θ t i)*(Real.sqrt s)^2/d := by ring
      _ = _ := by rw [hsq]
  have hsecond : (b-a)/2*Real.sin (θ t i)*(v*(-2*((b-a)/2*Real.sin (θ t i)*Real.sqrt s)/d)/(2*Real.sqrt s)) =
      -((b-a)/2)^2*(Real.sin (θ t i))^2*v/d := by
    field_simp [hd,hsn]
  have hprod : (μ-a)*(μ-b) = -((b-a)/2)^2*(Real.sin (θ t i))^2 := by
    rw [hμ]
    linear_combination ((b-a)/2)^2 * Real.sin_sq_add_cos_sq (θ t i)
  have hlin : 2*μ-a-b = (b-a)*Real.cos (θ t i) := by rw [hμ]; ring
  rw [hfirst,hsecond,hprod,hlin]
  ring

end AngularDynamics

/-! Ordered endpoints give admissible curve data directly. This section
also proves the sign of the polynomial on every band and gap. -/
noncomputable def hillS295Pair (a b : ℝ) : ℝ[X] := (X-C a)*(X-C b)

noncomputable def hillS295EndpointR {m : ℕ} (e : ℝ) (a b : Fin m → ℝ) : ℝ[X] :=
  (X-C e)*∏ i, hillS295Pair (a i) (b i)

noncomputable def hillS295EndpointFactor {m : ℕ} (e : ℝ) (a b : Fin m → ℝ) (i : Fin m) : ℝ[X] :=
  (X-C e)*∏ j ∈ Finset.univ.erase i, hillS295Pair (a j) (b j)

theorem hill_s295_pair_monic (a b : ℝ) : (hillS295Pair a b).Monic :=
  (monic_X_sub_C a).mul (monic_X_sub_C b)

theorem hill_s295_pair_degree (a b : ℝ) : (hillS295Pair a b).natDegree=2 := by
  unfold hillS295Pair
  rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)]
  simp

theorem hill_s295_pair_eval (a b x : ℝ) : (hillS295Pair a b).eval x=(x-a)*(x-b) := by
  simp [hillS295Pair]

theorem hill_s295_prod_pair_monic {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∏ i ∈ s, hillS295Pair (a i) (b i)).Monic := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (hill_s295_pair_monic _ _).mul ih

theorem hill_s295_prod_pair_degree {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∏ i ∈ s, hillS295Pair (a i) (b i)).natDegree=2*s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Polynomial.natDegree_mul (hill_s295_pair_monic _ _).ne_zero
      (hill_s295_prod_pair_monic s a b).ne_zero,hill_s295_pair_degree,ih,Finset.card_insert_of_notMem hi]
    omega

theorem hill_s295_endpoint_monic {m : ℕ} (e : ℝ) (a b : Fin m → ℝ) : (hillS295EndpointR e a b).Monic :=
  (monic_X_sub_C e).mul (hill_s295_prod_pair_monic Finset.univ a b)

theorem hill_s295_endpoint_degree {m : ℕ} (e : ℝ) (a b : Fin m → ℝ) : (hillS295EndpointR e a b).natDegree=2*m+1 := by
  unfold hillS295EndpointR
  rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) (hill_s295_prod_pair_monic Finset.univ a b).ne_zero,
    Polynomial.natDegree_X_sub_C,hill_s295_prod_pair_degree]
  simp
  omega

theorem hill_s295_endpoint_eval {m : ℕ} (e : ℝ) (a b : Fin m → ℝ) (x : ℝ) :
    (hillS295EndpointR e a b).eval x=(x-e)*∏ i, ((x-a i)*(x-b i)) := by
  simp [hillS295EndpointR,Polynomial.eval_prod,hill_s295_pair_eval]

theorem hill_s295_endpoint_factor_eval {m : ℕ} (e : ℝ) (a b : Fin m → ℝ) (i : Fin m) (x : ℝ) :
    (hillS295EndpointFactor e a b i).eval x=(x-e)*∏ j ∈ Finset.univ.erase i, ((x-a j)*(x-b j)) := by
  simp [hillS295EndpointFactor,Polynomial.eval_prod,hill_s295_pair_eval]

theorem hill_s295_endpoint_factorization {m : ℕ} (e : ℝ) (a b : Fin m → ℝ) (i : Fin m) :
    hillS295EndpointR e a b=(X-C (a i))*(X-C (b i))*hillS295EndpointFactor e a b i := by
  classical
  have h := Finset.mul_prod_erase Finset.univ (fun j : Fin m => hillS295Pair (a j) (b j)) (Finset.mem_univ i)
  unfold hillS295EndpointR hillS295EndpointFactor
  rw [← h]
  unfold hillS295Pair
  ring

theorem hill_s295_other_pair_pos {m : ℕ} (a b : Fin m → ℝ) (hwidth : ∀ j, a j < b j)
    (hsep : ∀ i j, i≠j → b i<a j ∨ b j<a i) {i j : Fin m} (hij : i≠j)
    {x : ℝ} (hx : x∈Icc (a i) (b i)) : 0<(x-a j)*(x-b j) := by
  rcases hsep i j hij with h | h
  · exact mul_pos_of_neg_of_neg (by linarith [hx.2]) (by linarith [hx.2,hwidth j])
  · exact mul_pos (by linarith [hx.1,hwidth j]) (by linarith [hx.1])

theorem hill_s295_endpoint_factor_positive {m : ℕ} (e : ℝ) (a b : Fin m → ℝ)
    (hbottom : ∀ i, e<a i) (hwidth : ∀ i, a i<b i)
    (hsep : ∀ i j, i≠j → b i<a j ∨ b j<a i) (i : Fin m) (x : ℝ) (hx : x∈Icc (a i) (b i)) :
    0 < (hillS295EndpointFactor e a b i).eval x := by
  classical
  rw [hill_s295_endpoint_factor_eval]
  apply mul_pos (by linarith [hbottom i,hx.1])
  apply Finset.prod_pos
  intro j hj
  exact hill_s295_other_pair_pos a b hwidth hsep (Ne.symm (Finset.mem_erase.mp hj).1) hx

noncomputable def hillS295OrderedCurve {m : ℕ} (e : ℝ) (a b : Fin m → ℝ)
    (hbottom : ∀ i, e<a i) (hwidth : ∀ i, a i<b i)
    (hsep : ∀ i j, i≠j → b i<a j ∨ b j<a i) : HillS295Curve m where
  R := hillS295EndpointR e a b
  a := a
  b := b
  S := hillS295EndpointFactor e a b
  monic := hill_s295_endpoint_monic e a b
  degree := hill_s295_endpoint_degree e a b
  width := hwidth
  separate := hsep
  factor := hill_s295_endpoint_factorization e a b
  positive := hill_s295_endpoint_factor_positive e a b hbottom hwidth hsep

theorem hill_s295_endpoint_root_iff {m : ℕ} (e : ℝ) (a b : Fin m → ℝ) (x : ℝ) :
    (hillS295EndpointR e a b).eval x=0 ↔ x=e ∨ ∃ i, x=a i ∨ x=b i := by
  classical
  rw [hill_s295_endpoint_eval,mul_eq_zero,Finset.prod_eq_zero_iff]
  simp only [sub_eq_zero,Finset.mem_univ,true_and,mul_eq_zero]

theorem hill_s295_bottom_derivative {m : ℕ} (e : ℝ) (a b : Fin m → ℝ)
    (hbottom : ∀ i, e<a i) (hwidth : ∀ i, a i<b i) :
    0 < (hillS295EndpointR e a b).derivative.eval e := by
  unfold hillS295EndpointR
  rw [Polynomial.derivative_mul]
  simp only [Polynomial.derivative_sub,Polynomial.derivative_X,Polynomial.derivative_C,sub_zero,
    one_mul,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,
    sub_self,zero_mul,add_zero,Polynomial.eval_prod,hill_s295_pair_eval]
  apply Finset.prod_pos
  intro i _
  exact mul_pos_of_neg_of_neg (sub_neg.mpr (hbottom i)) (sub_neg.mpr ((hbottom i).trans (hwidth i)))

theorem hill_s295_endpoint_all_simple {m : ℕ} (e : ℝ) (a b : Fin m → ℝ)
    (hbottom : ∀ i, e<a i) (hwidth : ∀ i, a i<b i)
    (hsep : ∀ i j, i≠j → b i<a j ∨ b j<a i) {x : ℝ}
    (hx : (hillS295EndpointR e a b).eval x=0) : (hillS295EndpointR e a b).derivative.eval x≠0 := by
  rcases (hill_s295_endpoint_root_iff e a b x).mp hx with he | ⟨i,hi | hi⟩
  · rw [he]
    exact (hill_s295_bottom_derivative e a b hbottom hwidth).ne'
  · subst x
    exact (hill_s295_gap_left_simple (hillS295OrderedCurve e a b hbottom hwidth hsep) i).ne
  · subst x
    exact (hill_s295_gap_right_simple (hillS295OrderedCurve e a b hbottom hwidth hsep) i).ne'

theorem hill_s295_endpoint_negative_below {m : ℕ} (e : ℝ) (a b : Fin m → ℝ)
    (hbottom : ∀ i, e<a i) (hwidth : ∀ i, a i<b i) {x : ℝ} (hx : x<e) :
    (hillS295EndpointR e a b).eval x<0 := by
  rw [hill_s295_endpoint_eval]
  apply mul_neg_of_neg_of_pos (sub_neg.mpr hx)
  apply Finset.prod_pos
  intro i _
  exact mul_pos_of_neg_of_neg (sub_neg.mpr (hx.trans (hbottom i)))
    (sub_neg.mpr (hx.trans ((hbottom i).trans (hwidth i))))

theorem hill_s295_endpoint_nonnegative_iff {m : ℕ} (e : ℝ) (a b : Fin m → ℝ)
    (hbottom : ∀ i, e<a i) (hwidth : ∀ i, a i<b i)
    (hsep : ∀ i j, i≠j → b i<a j ∨ b j<a i) (x : ℝ) :
    0 ≤ (hillS295EndpointR e a b).eval x ↔ e≤x ∧ ∀ i, ¬ (a i<x ∧ x<b i) := by
  constructor
  · intro h
    refine ⟨le_of_not_gt (fun hn => (not_lt_of_ge h) (hill_s295_endpoint_negative_below e a b hbottom hwidth hn)),?_⟩
    intro i hi
    exact (not_lt_of_ge h) (hill_s295_gap_curve_strict (hillS295OrderedCurve e a b hbottom hwidth hsep) i hi)
  · rintro ⟨he,hgap⟩
    rw [hill_s295_endpoint_eval]
    apply mul_nonneg (sub_nonneg.mpr he)
    apply Finset.prod_nonneg
    intro i _
    by_cases hi : x≤a i
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hi) (sub_nonpos.mpr (hi.trans (hwidth i).le))
    · have hb : b i≤x := le_of_not_gt (fun hn => hgap i ⟨lt_of_not_ge hi,hn⟩)
      exact mul_nonneg (sub_nonneg.mpr ((hwidth i).le.trans hb)) (sub_nonneg.mpr hb)

theorem hill_s295_endpoint_positive_halfline {m : ℕ} (e : ℝ) (a b : Fin m → ℝ)
    (he : e≤0) (hwidth : ∀ i, a i<b i) (hb : ∀ i, b i≤0) {x : ℝ} (hx : 0<x) :
    0 < (hillS295EndpointR e a b).eval x := by
  rw [hill_s295_endpoint_eval]
  apply mul_pos (by linarith)
  apply Finset.prod_pos
  intro i _
  exact mul_pos (by linarith [hwidth i,hb i]) (by linarith [hb i])

/-! Every real lifted divisor in a gap is represented by a real angle. -/
section SeedAngles
variable {m : ℕ} (c : HillS295Curve m)

theorem hill_s295_angle_lift_exists (i : Fin m) (μ ν : ℝ)
    (hμ : μ ∈ Icc (c.a i) (c.b i)) (hν : ν^2 = -c.R.eval μ) :
    ∃ θ : ℝ, hillS294GapPoint (c.a i) (c.b i) θ=μ ∧
      hillS294GapLift (c.a i) (c.b i) (fun x => (c.S i).eval x) θ=ν := by
  let r := (c.b i-c.a i)/2
  let h := (c.a i+c.b i)/2
  have hr : 0<r := by dsimp [r]; linarith [c.width i]
  let z := (μ-h)/r
  have hz1 : -1≤z := by dsimp [z]; apply (le_div_iff₀ hr).mpr; dsimp [r,h]; linarith [hμ.1]
  have hz2 : z≤1 := by dsimp [z]; apply (div_le_iff₀ hr).mpr; dsimp [r,h]; linarith [hμ.2]
  let φ := Real.arccos z
  have hc : Real.cos φ=z := Real.cos_arccos hz1 hz2
  have hp : hillS294GapPoint (c.a i) (c.b i) φ=μ := by
    unfold hillS294GapPoint
    rw [hc]
    change h+r*((μ-h)/r)=μ
    field_simp [hr.ne']
    ring
  let w := hillS294GapLift (c.a i) (c.b i) (fun x => (c.S i).eval x) φ
  have hw : w^2=ν^2 := by
    unfold w
    rw [hill_s294_gap_lift_square _ _ _ _ (by rw [hp]; exact (c.positive i μ hμ).le),hp,← hill_s295_factor_eval c i,← hν]
  have he : w=ν ∨ w= -ν := by
    have hh : (w-ν)*(w+ν)=0 := by nlinarith only [hw]
    exact (mul_eq_zero.mp hh).imp sub_eq_zero.mp (fun h => eq_neg_of_add_eq_zero_left h)
  rcases he with h₁ | h₂
  · exact ⟨φ,hp,h₁⟩
  · refine ⟨-φ,?_,?_⟩
    · simpa only [hillS294GapPoint,Real.cos_neg] using hp
    · have hh : hillS294GapLift (c.a i) (c.b i) (fun x => (c.S i).eval x) (-φ) = -w := by
        unfold w hillS294GapLift hillS294GapPoint
        rw [Real.cos_neg,Real.sin_neg]
        ring
      rw [hh,h₂,neg_neg]

theorem hill_s295_seed_angles (μ ν : Fin m → ℝ) (hμ : μ∈hillS295Box c)
    (hν : ∀ i, (ν i)^2 = -c.R.eval (μ i)) :
    ∃ θ : Fin m → ℝ, hillS295Mu c θ=μ ∧ hillS295Nu c θ=ν := by
  classical
  have h (i : Fin m) := hill_s295_angle_lift_exists c i (μ i) (ν i) ⟨hμ.1 i,hμ.2 i⟩ (hν i)
  choose θ h1 h2 using h
  exact ⟨θ,funext h1,funext h2⟩

theorem hill_s295_global_divisor_exists (μ ν : Fin m → ℝ) (hμ : μ∈hillS295Box c)
    (hν : ∀ i, (ν i)^2 = -c.R.eval (μ i)) :
    ∃ θ : ℝ → (Fin m → ℝ), hillS295Mu c (θ 0)=μ ∧ hillS295Nu c (θ 0)=ν ∧
      ∀ t, HasDerivAt θ (hillS295Field c (θ t)) t := by
  obtain ⟨θ₀,h1,h2⟩ := hill_s295_seed_angles c μ ν hμ hν
  obtain ⟨θ,h0,hθ⟩ := hill_s295_global_angular_exists c θ₀
  exact ⟨θ,by rw [h0,h1],by rw [h0,h2],hθ⟩

end SeedAngles

/-! Moving monic polynomials and their genuine time jets. All jets use
fixed interpolation nodes; the coefficient degree bounds do not assume
that a stationary solution already exists. -/
section PolyJets
variable {m : ℕ}

theorem hill_s295_seed_product (μ : Fin m → ℝ) (hμ : Function.Injective μ) :
    hillS294SeedP μ = ∏ i, (X-C (μ i)) := by
  classical
  unfold hillS294SeedP hillEndpointPolynomial
  rw [Finset.prod_image (fun i _ j _ hij => hμ hij)]

theorem hill_s295_seed_eval_product (μ : Fin m → ℝ) (hμ : Function.Injective μ) (E : ℝ) :
    (hillS294SeedP μ).eval E = ∏ i, (E-μ i) := by
  rw [hill_s295_seed_product μ hμ,Polynomial.eval_prod]
  simp

theorem hill_s295_seed_split (μ : Fin m → ℝ) (hμ : Function.Injective μ) (i : Fin m) :
    hillS294SeedP μ=(X-C (μ i))*∏ j ∈ Finset.univ.erase i, (X-C (μ j)) := by
  classical
  rw [hill_s295_seed_product μ hμ]
  exact (Finset.mul_prod_erase Finset.univ (fun j : Fin m => X-C (μ j)) (Finset.mem_univ i)).symm

theorem hill_s295_seed_derivative (μ : Fin m → ℝ) (hμ : Function.Injective μ) (i : Fin m) :
    (hillS294SeedP μ).derivative.eval (μ i)=hillS294DivisorDenominator μ i := by
  rw [hill_s295_seed_split μ hμ i,Polynomial.derivative_mul]
  simp [hillS294DivisorDenominator,Polynomial.eval_prod]

theorem hill_s295_seed_unique (μ : Fin m → ℝ) (hμ : Function.Injective μ) (P : ℝ[X])
    (hP : P.Monic) (hd : P.natDegree=m) (hr : ∀ i, P.eval (μ i)=0) : P=hillS294SeedP μ := by
  classical
  have hh : hillS294SeedP μ ∣ P := by
    apply hill_s294_divisor_product_dvd
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hr i
  obtain ⟨Q,hQ⟩ := hh
  have hQne : Q≠0 := by intro h; rw [h,mul_zero] at hQ; exact hP.ne_zero hQ
  have hn := congrArg Polynomial.natDegree hQ
  rw [Polynomial.natDegree_mul (hill_s294_seed_monic μ).ne_zero hQne,hill_s294_seed_degree μ hμ,hd] at hn
  have hzero : Q.natDegree=0 := by omega
  have hmon : Q.Monic := by
    unfold Polynomial.Monic at *
    rw [hQ,Polynomial.leadingCoeff_mul,show (hillS294SeedP μ).leadingCoeff=1 from hill_s294_seed_monic μ,one_mul] at hP
    exact hP
  have h1 : Q=1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hzero]
    have hc : Q.coeff 0=1 := by
      rw [← hzero,Polynomial.coeff_natDegree]
      exact hmon
    simp [hc]
  rw [hQ,h1,mul_one]

theorem hill_s295_seed_eval_smooth (μ : ℝ → Fin m → ℝ) (hμ : ∀ t, Function.Injective (μ t))
    (hs : ∀ i, HillSmooth (fun t => μ t i)) (E : ℝ) : HillSmooth (fun t => (hillS294SeedP (μ t)).eval E) := by
  have he : (fun t => (hillS294SeedP (μ t)).eval E) = (fun t => ∏ i, (E-μ t i)) :=
    funext (fun t => hill_s295_seed_eval_product (μ t) (hμ t) E)
  rw [he]
  classical
  have aux (S : Finset (Fin m)) : HillSmooth (fun t => ∏ i ∈ S, (E - μ t i)) := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (hill_smooth_const 1)
    | @insert i S hi ih =>
      simp only [Finset.prod_insert hi]
      exact (contDiff_const.sub (hs i)).mul ih
  exact aux Finset.univ

noncomputable def hillS295Jet (m : ℕ) (P : ℝ → ℝ[X]) (t : ℝ) : ℝ[X] :=
  Lagrange.interpolate Finset.univ (fun i : Fin (m+1) => (i.val:ℝ))
    (fun i => deriv (fun x => (P x).eval (i.val:ℝ)) t)

theorem hill_s295_jet_degree (P : ℝ → ℝ[X]) (t : ℝ) : (hillS295Jet m P t).natDegree≤ m :=
  hill_interpolation_degree_bound _ (hill_real_interpolation_nodes m) _

theorem hill_s295_jet_eval (P : ℝ → ℝ[X]) (hd : ∀ t, (P t).natDegree≤ m)
    (hs : ∀ E, HillSmooth (fun t => (P t).eval E)) (E t : ℝ) :
    HasDerivAt (fun x => (P x).eval E) ((hillS295Jet m P t).eval E) t := by
  let v : Fin (m+1) → ℝ := fun i => i.val
  have h := hill_interpolation_time_derivative v (fun x i => (P x).eval (v i))
    (fun x i => deriv (fun s => (P s).eval (v i)) x)
    (fun i x => hill_smooth_hasDerivAt (hs (v i)) x) E t
  have he : (fun x => (Lagrange.interpolate Finset.univ v (fun i => (P x).eval (v i))).eval E) =
      (fun x => (P x).eval E) := by
    funext x
    rw [← hill_interpolation_reproduces v (hill_real_interpolation_nodes m) (P x) (hd x)]
  rw [he] at h
  exact h

theorem hill_s295_jet_eval_smooth (P : ℝ → ℝ[X]) (hs : ∀ E, HillSmooth (fun t => (P t).eval E)) (E : ℝ) :
    HillSmooth (fun t => (hillS295Jet m P t).eval E) := by
  unfold hillS295Jet
  simp only [hill_interpolation_eval_formula]
  exact ContDiff.sum (fun i _ => (hill_smooth_deriv (hs (i.val:ℝ))).mul contDiff_const)

theorem hill_s295_jet_coeff_zero (P : ℝ → ℝ[X]) (hd : ∀ t, (P t).natDegree≤ m)
    (hs : ∀ E, HillSmooth (fun t => (P t).eval E)) (k : ℕ) (a : ℝ)
    (h : ∀ t, (P t).coeff k=a) (t : ℝ) : (hillS295Jet m P t).coeff k=0 := by
  have hh := hill_polynomial_coeff_time_derivative P (hillS295Jet m P) hd (hill_s295_jet_degree P)
    (hill_s295_jet_eval P hd hs) k t
  rw [show (fun x => (P x).coeff k)=(fun _ : ℝ => a) from funext h] at hh
  exact hh.unique (hasDerivAt_const t a)

theorem hill_s295_jet_periodic (P : ℝ → ℝ[X]) (hd : ∀ t, (P t).natDegree≤ m)
    (hs : ∀ E, HillSmooth (fun t => (P t).eval E)) {L : ℝ} (hp : Function.Periodic P L) :
    Function.Periodic (hillS295Jet m P) L :=
  hill_periodic_polynomial_jet hp (hill_s295_jet_eval P hd hs)

theorem hill_s295_fixed_eval_derivative (P : ℝ[X]) (hP : P.natDegree≤ m) (z : ℝ) :
    P.derivative.eval z = ∑ i : Fin (m+1), P.eval (i.val:ℝ)*
      (Lagrange.basis Finset.univ (fun i : Fin (m+1) => (i.val:ℝ)) i).derivative.eval z := by
  let v : Fin (m+1) → ℝ := fun i => i.val
  have h := HasDerivAt.fun_sum (fun i : Fin (m+1) => fun _ : i∈Finset.univ =>
    ((Lagrange.basis Finset.univ v i).hasDerivAt z).const_mul (P.eval (v i)))
  have he : (fun x => ∑ i, P.eval (v i)*(Lagrange.basis Finset.univ v i).eval x) = (fun x => P.eval x) := by
    funext x
    rw [← hill_interpolation_eval_formula v (fun i => P.eval (v i)) x,
      ← hill_interpolation_reproduces v (hill_real_interpolation_nodes m) P hP]
  rw [he] at h
  exact (P.hasDerivAt z).unique h

/-- Chain rule for a polynomial with time-dependent coefficients at a
moving spectral point. This is proved using fixed interpolation nodes. -/
theorem hill_s295_moving_eval_jet (P G : ℝ → ℝ[X]) (hP : ∀ t, (P t).natDegree≤ m)
    (hG : ∀ t, (G t).natDegree≤ m)
    (h : ∀ E t, HasDerivAt (fun x => (P x).eval E) ((G t).eval E) t)
    (μ : ℝ → ℝ) (v t : ℝ) (hμ : HasDerivAt μ v t) :
    HasDerivAt (fun x => (P x).eval (μ x)) ((G t).eval (μ t)+(P t).derivative.eval (μ t)*v) t := by
  let z : Fin (m+1) → ℝ := fun i => i.val
  let B := Lagrange.basis Finset.univ z
  have he : (fun x => (P x).eval (μ x)) = (fun x => ∑ i, (P x).eval (z i)*(B i).eval (μ x)) := by
    funext x
    rw [← hill_interpolation_eval_formula z (fun i => (P x).eval (z i)) (μ x),
      ← hill_interpolation_reproduces z (hill_real_interpolation_nodes m) (P x) (hP x)]
  rw [he]
  have hh := HasDerivAt.fun_sum (fun i : Fin (m+1) => fun _ : i∈Finset.univ =>
    (h (z i) t).mul (((B i).hasDerivAt (μ t)).comp t hμ))
  apply hh.congr_deriv
  rw [Finset.sum_add_distrib]
  have h1 : ∑ i, (G t).eval (z i)*(B i).eval (μ t) = (G t).eval (μ t) := by
    rw [← hill_interpolation_eval_formula z (fun i => (G t).eval (z i)) (μ t),
      ← hill_interpolation_reproduces z (hill_real_interpolation_nodes m) (G t) (hG t)]
  have h2 : ∑ i, (P t).eval (z i)*((B i).derivative.eval (μ t)*v) = (P t).derivative.eval (μ t)*v := by
    rw [hill_s295_fixed_eval_derivative (P t) (hP t) (μ t),Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _; ring
  change (∑ i, (G t).eval (z i)*(B i).eval (μ t)) + (∑ i, (P t).eval (z i)*((B i).derivative.eval (μ t)*v)) = _
  rw [h1,h2]

end PolyJets

/-! Hermite uniqueness for the spectral invariant: a polynomial of degree
at most 2m with zero top coefficient and m prescribed double roots is
identically zero. This is the algebraic step of the inverse theorem. -/
section Hermite
variable {m : ℕ}

theorem hill_s295_seed_square_dvd (μ : Fin m → ℝ) (hμ : Function.Injective μ) (Q : ℝ[X])
    (h0 : ∀ i, Q.eval (μ i)=0) (h1 : ∀ i, Q.derivative.eval (μ i)=0) :
    (hillS294SeedP μ)^2 ∣ Q := by
  classical
  have hdiv : hillS294SeedP μ ∣ Q := by
    apply hill_s294_divisor_product_dvd
    intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    exact h0 i
  obtain ⟨V,hV⟩ := hdiv
  have hroot (i : Fin m) : V.eval (μ i)=0 := by
    have hh := h1 i
    rw [hV,Polynomial.derivative_mul] at hh
    simp only [Polynomial.eval_add,Polynomial.eval_mul,hill_s294_seed_root,zero_mul,add_zero,
      hill_s295_seed_derivative μ hμ] at hh
    exact (mul_eq_zero.mp hh).resolve_left (hill_s294_divisor_denominator_ne μ hμ i)
  have hdiv' : hillS294SeedP μ ∣ V := by
    apply hill_s294_divisor_product_dvd
    intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    exact hroot i
  obtain ⟨W,hW⟩ := hdiv'
  refine ⟨W,?_⟩
  rw [hV,hW]; ring

theorem hill_s295_monic_multiple_zero (P Q : ℝ[X]) (n : ℕ) (hP : P.Monic) (hdP : P.natDegree=n)
    (hdQ : Q.natDegree≤n) (hc : Q.coeff n=0) (hdiv : P∣Q) : Q=0 := by
  by_contra hQ
  obtain ⟨V,hV⟩ := hdiv
  have hv : V≠0 := by intro hh; rw [hh,mul_zero] at hV; exact hQ hV
  have hdeg := congrArg Polynomial.natDegree hV
  rw [Polynomial.natDegree_mul hP.ne_zero hv,hdP] at hdeg
  have hEq : Q.natDegree=n := by omega
  have hh : Q.leadingCoeff=0 := by rw [← Polynomial.coeff_natDegree,hEq,hc]
  exact (Polynomial.leadingCoeff_ne_zero.mpr hQ) hh

theorem hill_s295_hermite_zero (μ : Fin m → ℝ) (hμ : Function.Injective μ) (Q : ℝ[X])
    (hdeg : Q.natDegree≤2*m) (hc : Q.coeff (2*m)=0)
    (h0 : ∀ i, Q.eval (μ i)=0) (h1 : ∀ i, Q.derivative.eval (μ i)=0) : Q=0 := by
  have hd : ((hillS294SeedP μ)^2).natDegree = 2*m := by
    rw [pow_two,Polynomial.natDegree_mul (hill_s294_seed_monic μ).ne_zero (hill_s294_seed_monic μ).ne_zero,
      hill_s294_seed_degree μ hμ]; omega
  exact hill_s295_monic_multiple_zero ((hillS294SeedP μ)^2) Q (2*m) ((hill_s294_seed_monic μ).pow 2) hd hdeg hc (hill_s295_seed_square_dvd μ hμ Q h0 h1)

theorem hill_s295_seed_jet_unique (μ : Fin m → ℝ) (hμ : Function.Injective μ) (G H : ℝ[X])
    (hg : G.natDegree≤ m) (hh : H.natDegree≤ m) (hg0 : G.coeff m=0) (hh0 : H.coeff m=0)
    (he : ∀ i, G.eval (μ i)=H.eval (μ i)) : G=H := by
  apply sub_eq_zero.mp
  apply hill_s295_monic_multiple_zero (hillS294SeedP μ) (G-H) m (hill_s294_seed_monic μ)
    (hill_s294_seed_degree μ hμ) ((Polynomial.natDegree_sub_le _ _).trans (max_le hg hh))
    (by rw [Polynomial.coeff_sub,hg0,hh0,sub_self])
  apply hill_s294_divisor_product_dvd
  intro e he'
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he'
  rw [Polynomial.eval_sub,he i,sub_self]

theorem hill_s295_spectral_difference_degree {R P G J : ℝ[X]} (q : ℝ)
    (hR : R.Monic) (hdR : R.natDegree=2*m+1) (hP : P.Monic) (hdP : P.natDegree=m)
    (hG : G.natDegree≤ m) (hJ : J.natDegree≤ m) :
    (R-hillSpectralPolynomial q P G J).natDegree≤2*m := by
  have hPP : (P^2).natDegree≤2*m := by
    rw [pow_two, two_mul]; exact hill_natDegree_product_bound P P hdP.le hdP.le
  have hQ : (C q*P^2).natDegree≤2*m := (Polynomial.natDegree_C_mul_le _ _).trans hPP
  have hPJ : (C (1/2:ℝ)*P*J).natDegree≤2*m := by
    rw [mul_assoc]
    rw [two_mul]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (hill_natDegree_product_bound P J hdP.le hJ)
  have hGG : (C (1/4:ℝ)*G^2).natDegree≤2*m := by
    apply (Polynomial.natDegree_C_mul_le _ _).trans
    rw [pow_two, two_mul]; exact hill_natDegree_product_bound G G hG hG
  have hXmon : (X*P^2).Monic := monic_X.mul (hP.pow 2)
  have hXdeg : (X*P^2).natDegree=2*m+1 := by
    rw [pow_two,Polynomial.natDegree_mul Polynomial.X_ne_zero (mul_ne_zero hP.ne_zero hP.ne_zero),
      Polynomial.natDegree_X,Polynomial.natDegree_mul hP.ne_zero hP.ne_zero,hdP]
    omega
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  unfold hillSpectralPolynomial
  rw [add_mul]
  simp only [Polynomial.coeff_sub,Polynomial.coeff_add,
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ hn),
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hPJ hn),
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hGG hn),add_zero,sub_zero]
  by_cases he : n=2*m+1
  · subst n
    rw [hill_monic_top_coeff R hR hdR,hill_monic_top_coeff (X*P^2) hXmon hXdeg,sub_self]
  · have hn' : 2*m+1<n := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree<n),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (X*P^2).natDegree<n),sub_self]

theorem hill_s295_spectral_derivative_at_root (q E : ℝ) (P G J : ℝ[X]) (hP : P.eval E=0) :
    (hillSpectralPolynomial q P G J).derivative.eval E =
      P.derivative.eval E*J.eval E/2-G.eval E*G.derivative.eval E/2 := by
  unfold hillSpectralPolynomial
  simp [pow_two,Polynomial.derivative_add,Polynomial.derivative_sub,Polynomial.derivative_mul,hP]
  ring

theorem hill_s295_spectral_invariant_from_divisor (R P G J : ℝ[X]) (q : ℝ) (μ ν : Fin m → ℝ)
    (hR : R.Monic) (hdR : R.natDegree=2*m+1) (hμ : Function.Injective μ)
    (hP : P=hillS294SeedP μ) (hG : G.natDegree≤ m) (hJ : J.natDegree≤ m)
    (hg : G.coeff m=0) (hj : J.coeff m=0)
    (hq : q=R.coeff (2*m)-(X*P^2).coeff (2*m))
    (hν : ∀ i, (ν i)^2= -R.eval (μ i)) (hGroot : ∀ i, G.eval (μ i)=2*ν i)
    (hJroot : ∀ i, (hillS294DivisorDenominator μ i)*J.eval (μ i) =
      2*R.derivative.eval (μ i)+G.eval (μ i)*G.derivative.eval (μ i)) :
    hillSpectralPolynomial q P G J=R := by
  subst P
  have hp := hill_s294_seed_monic μ
  have hd := hill_s294_seed_degree μ hμ
  have hdiff : R-hillSpectralPolynomial q (hillS294SeedP μ) G J=0 := by
    apply hill_s295_hermite_zero μ hμ
    · exact hill_s295_spectral_difference_degree q hR hdR hp hd hG hJ
    · rw [Polynomial.coeff_sub,hill_spectral_trace_coefficient q _ G J hd.le hG hJ
        (hill_monic_top_coeff _ hp hd) hg hj,hq]
      ring
    · intro i
      rw [Polynomial.eval_sub,hill_spectral_polynomial_eval,hill_s294_seed_root,hGroot]
      nlinarith only [hν i]
    · intro i
      rw [Polynomial.derivative_sub,Polynomial.eval_sub,hill_s295_spectral_derivative_at_root q _ _ _ _ (hill_s294_seed_root μ i),
        hill_s295_seed_derivative μ hμ]
      linarith only [hJroot i]
  exact (sub_eq_zero.mp hdiff).symm

end Hermite

/-! Construct the actual real potential and its stationary polynomial
solution from the global divisor flow. -/
noncomputable def hillS295P {m : ℕ} (c : HillS295Curve m) (θ : ℝ → Fin m → ℝ) (t : ℝ) : ℝ[X] :=
  hillS294SeedP (hillS295Mu c (θ t))
noncomputable def hillS295G {m : ℕ} (c : HillS295Curve m) (θ : ℝ → Fin m → ℝ) : ℝ → ℝ[X] :=
  hillS295Jet m (hillS295P c θ)
noncomputable def hillS295J {m : ℕ} (c : HillS295Curve m) (θ : ℝ → Fin m → ℝ) : ℝ → ℝ[X] :=
  hillS295Jet m (hillS295G c θ)
noncomputable def hillS295K {m : ℕ} (c : HillS295Curve m) (θ : ℝ → Fin m → ℝ) : ℝ → ℝ[X] :=
  hillS295Jet m (hillS295J c θ)
noncomputable def hillS295Potential {m : ℕ} (c : HillS295Curve m) (θ : ℝ → Fin m → ℝ) (t : ℝ) : ℝ :=
  c.R.coeff (2*m)-(X*(hillS295P c θ t)^2).coeff (2*m)
noncomputable def hillS295PotentialJet {m : ℕ} (c : HillS295Curve m) (θ : ℝ → Fin m → ℝ) (t : ℝ) : ℝ :=
  -((C 2*X*(hillS295P c θ t*hillS295G c θ t)).coeff (2*m))

section Reconstruction
variable {m : ℕ} (c : HillS295Curve m) (θ : ℝ → Fin m → ℝ)

theorem hill_s295_P_monic (t : ℝ) : (hillS295P c θ t).Monic := hill_s294_seed_monic _

theorem hill_s295_P_degree (t : ℝ) : (hillS295P c θ t).natDegree=m :=
  hill_s294_seed_degree _ (hill_s295_mu_injective c (θ t))

theorem hill_s295_P_root (t : ℝ) (i : Fin m) : (hillS295P c θ t).eval (hillS295Mu c (θ t) i)=0 :=
  hill_s294_seed_root _ i

theorem hill_s295_P_eval (t E : ℝ) : (hillS295P c θ t).eval E=∏ i, (E-hillS295Mu c (θ t) i) :=
  hill_s295_seed_eval_product _ (hill_s295_mu_injective c (θ t)) E

theorem hill_s295_P_eval_smooth (hθ : ∀ t, HasDerivAt θ (hillS295Field c (θ t)) t) (E : ℝ) : HillSmooth (fun t => (hillS295P c θ t).eval E) :=
  hill_s295_seed_eval_smooth _ (fun t => hill_s295_mu_injective c (θ t))
    (hill_s295_mu_trajectory_smooth c θ hθ) E

theorem hill_s295_G_degree (t : ℝ) : (hillS295G c θ t).natDegree≤ m := hill_s295_jet_degree _ _

theorem hill_s295_J_degree (t : ℝ) : (hillS295J c θ t).natDegree≤ m := hill_s295_jet_degree _ _

theorem hill_s295_K_degree (t : ℝ) : (hillS295K c θ t).natDegree≤ m := hill_s295_jet_degree _ _

theorem hill_s295_G_eval_smooth (hθ : ∀ t, HasDerivAt θ (hillS295Field c (θ t)) t) (E : ℝ) : HillSmooth (fun t => (hillS295G c θ t).eval E) :=
  hill_s295_jet_eval_smooth _ (hill_s295_P_eval_smooth c θ hθ) E

theorem hill_s295_J_eval_smooth (hθ : ∀ t, HasDerivAt θ (hillS295Field c (θ t)) t) (E : ℝ) : HillSmooth (fun t => (hillS295J c θ t).eval E) :=
  hill_s295_jet_eval_smooth _ (hill_s295_G_eval_smooth c θ hθ) E

theorem hill_s295_K_eval_smooth (hθ : ∀ t, HasDerivAt θ (hillS295Field c (θ t)) t) (E : ℝ) : HillSmooth (fun t => (hillS295K c θ t).eval E) :=
  hill_s295_jet_eval_smooth _ (hill_s295_J_eval_smooth c θ hθ) E

theorem hill_s295_P_jet (hθ : ∀ t, HasDerivAt θ (hillS295Field c (θ t)) t) (E t : ℝ) :
    HasDerivAt (fun x => (hillS295P c θ x).eval E) ((hillS295G c θ t).eval E) t :=
  hill_s295_jet_eval _ (fun t => (hill_s295_P_degree c θ t).le) (hill_s295_P_eval_smooth c θ hθ) E t

theorem hill_s295_G_jet (hθ : ∀ t, HasDerivAt θ (hillS295Field c (θ t)) t) (E t : ℝ) :
    HasDerivAt (fun x => (hillS295G c θ x).eval E) ((hillS295J c θ t).eval E) t :=
  hill_s295_jet_eval _ (hill_s295_G_degree c θ) (hill_s295_G_eval_smooth c θ hθ) E t

theorem hill_s295_J_jet (hθ : ∀ t, HasDerivAt θ (hillS295Field c (θ t)) t) (E t : ℝ) :
    HasDerivAt (fun x => (hillS295J c θ x).eval E) ((hillS295K c θ t).eval E) t :=
  hill_s295_jet_eval _ (hill_s295_J_degree c θ) (hill_s295_J_eval_smooth c θ hθ) E t

theorem hill_s295_G_top_zero (hθ : ∀ t, HasDerivAt θ (hillS295Field c (θ t)) t) (t : ℝ) : (hillS295G c θ t).coeff m=0 :=
  hill_polynomial_monic_jet_top_zero _ _ (hill_s295_P_monic c θ) (hill_s295_P_degree c θ)
    (hill_s295_G_degree c θ) (hill_s295_P_jet c θ hθ) t

theorem hill_s295_J_top_zero (hθ : ∀ t, HasDerivAt θ (hillS295Field c (θ t)) t) (t : ℝ) : (hillS295J c θ t).coeff m=0 :=
  hill_polynomial_second_jet_top_zero _ _ (hill_s295_G_degree c θ) (hill_s295_J_degree c θ)
    (hill_s295_G_top_zero c θ hθ) (hill_s295_G_jet c θ hθ) t

theorem hill_s295_K_top_zero (hθ : ∀ t, HasDerivAt θ (hillS295Field c (θ t)) t) (t : ℝ) : (hillS295K c θ t).coeff m=0 :=
  hill_polynomial_second_jet_top_zero _ _ (hill_s295_J_degree c θ) (hill_s295_K_degree c θ)
    (hill_s295_J_top_zero c θ hθ) (hill_s295_J_jet c θ hθ) t

/-- First jet evaluated at the actual moving divisor. -/
theorem hill_s295_G_at_divisor (hθ : ∀ t, HasDerivAt θ (hillS295Field c (θ t)) t) (t : ℝ) (i : Fin m) :
    (hillS295G c θ t).eval (hillS295Mu c (θ t) i)=2*hillS295Nu c (θ t) i := by
  have hh := hill_s295_moving_eval_jet (hillS295P c θ) (hillS295G c θ)
    (fun t => (hill_s295_P_degree c θ t).le) (hill_s295_G_degree c θ) (hill_s295_P_jet c θ hθ)
    (fun x => hillS295Mu c (θ x) i) _ t (hill_s295_mu_dubrovin c θ hθ t i)
  have he : (fun x => (hillS295P c θ x).eval (hillS295Mu c (θ x) i))=(fun _ : ℝ => (0:ℝ)) :=
    funext (fun x => hill_s295_P_root c θ x i)
  rw [he] at hh
  have hz := hh.unique (hasDerivAt_const t (0:ℝ))
  change (hillS295G c θ t).eval (hillS295Mu c (θ t) i) +
    (hillS294SeedP (hillS295Mu c (θ t))).derivative.eval (hillS295Mu c (θ t) i)*
      (-2*hillS295Nu c (θ t) i/hillS294DivisorDenominator (hillS295Mu c (θ t)) i)=0 at hz
  rw [hill_s295_seed_derivative _ (hill_s295_mu_injective c (θ t))] at hz
  have hd := hill_s295_mu_denominator c (θ t) i
  have hcancel : hillS294DivisorDenominator (hillS295Mu c (θ t)) i *
      (-2*hillS295Nu c (θ t) i/hillS294DivisorDenominator (hillS295Mu c (θ t)) i) = -2*hillS295Nu c (θ t) i := by
    field_simp [hd]
  rw [hcancel] at hz
  linarith only [hz]

theorem hill_s295_J_at_divisor (hθ : ∀ t, HasDerivAt θ (hillS295Field c (θ t)) t) (t : ℝ) (i : Fin m) :
    hillS294DivisorDenominator (hillS295Mu c (θ t)) i * (hillS295J c θ t).eval (hillS295Mu c (θ t) i) =
      2*c.R.derivative.eval (hillS295Mu c (θ t) i) +
        (hillS295G c θ t).eval (hillS295Mu c (θ t) i)*(hillS295G c θ t).derivative.eval (hillS295Mu c (θ t) i) := by
  have hh := hill_s295_moving_eval_jet (hillS295G c θ) (hillS295J c θ)
    (hill_s295_G_degree c θ) (hill_s295_J_degree c θ) (hill_s295_G_jet c θ hθ)
    (fun x => hillS295Mu c (θ x) i) _ t (hill_s295_mu_dubrovin c θ hθ t i)
  have he : (fun x => (hillS295G c θ x).eval (hillS295Mu c (θ x) i))=(fun x => 2*hillS295Nu c (θ x) i) :=
    funext (fun x => hill_s295_G_at_divisor c θ hθ x i)
  rw [he] at hh
  have hz := hh.unique ((hill_s295_nu_dubrovin c θ hθ t i).const_mul 2)
  have hd := hill_s295_mu_denominator c (θ t) i
  rw [hill_s295_G_at_divisor c θ hθ t i]
  field_simp [hd] at hz
  linear_combination hz

/-- The spectral polynomial is exactly the prescribed abstract polynomial,
not a polynomial obtained by a later fit to an existing potential. -/
theorem hill_s295_reconstructed_invariant (hθ : ∀ t, HasDerivAt θ (hillS295Field c (θ t)) t) (t : ℝ) :
    hillSpectralPolynomial (hillS295Potential c θ t) (hillS295P c θ t) (hillS295G c θ t) (hillS295J c θ t)=c.R := by
  exact hill_s295_spectral_invariant_from_divisor c.R _ _ _ _ _ _ c.monic c.degree
    (hill_s295_mu_injective c (θ t)) rfl (hill_s295_G_degree c θ t) (hill_s295_J_degree c θ t)
    (hill_s295_G_top_zero c θ hθ t) (hill_s295_J_top_zero c θ hθ t) rfl
    (hill_s295_lift_curve c (θ t)) (hill_s295_G_at_divisor c θ hθ t) (hill_s295_J_at_divisor c θ hθ t)

theorem hill_s295_potential_jet (hθ : ∀ t, HasDerivAt θ (hillS295Field c (θ t)) t) (t : ℝ) : HasDerivAt (hillS295Potential c θ) (hillS295PotentialJet c θ t) t :=
  hill_trace_recovery_hasDerivAt _ _ _ c.R (fun x => (hill_s295_P_degree c θ x).le)
    (hill_s295_G_degree c θ) (hill_s295_P_jet c θ hθ) (fun _ => rfl) t

theorem hill_s295_potential_smooth (hθ : ∀ t, HasDerivAt θ (hillS295Field c (θ t)) t) : HillSmooth (hillS295Potential c θ) := by
  apply (hill_smooth_iff_all _).mpr
  intro n
  exact hill_contDiff_trace_recovery (hillS295P c θ) c.R (fun t => (hill_s295_P_degree c θ t).le)
    (fun E => (hill_smooth_iff_all _).mp (hill_s295_P_eval_smooth c θ hθ E) n) (fun _ => rfl)

/-- Recover the stationary equation by differentiating the now proven
constant invariant. The product is zero as a polynomial; cancellation
uses monicity, not division at a moving zero. -/
theorem hill_s295_reconstructed_stationary (hθ : ∀ t, HasDerivAt θ (hillS295Field c (θ t)) t) (t : ℝ) :
    hillS295K c θ t+C 4*(X+C (hillS295Potential c θ t))*hillS295G c θ t+
      C (2*hillS295PotentialJet c θ t)*hillS295P c θ t=0 := by
  let P := hillS295P c θ
  let G := hillS295G c θ
  let J := hillS295J c θ
  let K := hillS295K c θ
  let q := hillS295Potential c θ
  let dq := hillS295PotentialJet c θ
  let A := K t+C 4*(X+C (q t))*G t+C (2*dq t)*P t
  have hz : P t*A=0 := by
    apply Polynomial.funext
    intro E
    have h1 := hill_s295_P_jet c θ hθ E t
    have h2 := hill_s295_G_jet c θ hθ E t
    have h3 := hill_s295_J_jet c θ hθ E t
    have hq := hill_s295_potential_jet c θ hθ t
    have hd := ((((hasDerivAt_const t E).add hq).mul (h1.pow 2)).add
      ((h1.mul h3).div_const 2)).sub ((h2.pow 2).div_const 4)
    have he : (fun x => (E+q x)*(P x).eval E^2 + (P x).eval E*(J x).eval E/2-((G x).eval E)^2/4) =
        (fun _ : ℝ => c.R.eval E) := by
      funext x
      rw [← hill_spectral_polynomial_eval, hill_s295_reconstructed_invariant c θ hθ x]
    change HasDerivAt (fun x => (E+q x)*((P x).eval E)^2+(P x).eval E*(J x).eval E/2-((G x).eval E)^2/4) _ t at hd
    rw [he] at hd
    have hzero := hd.unique (hasDerivAt_const t (c.R.eval E))
    simp only [A,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_zero]
    change (P t).eval E*((K t).eval E+4*(E+q t)*(G t).eval E+2*dq t*(P t).eval E)=0
    change (0+dq t)*((P t).eval E)^2+(E+q t)*(2*(P t).eval E^(2-1)*(G t).eval E)+
      ((G t).eval E*(J t).eval E+(P t).eval E*(K t).eval E)/2-
        (2*(G t).eval E^(2-1)*(J t).eval E)/4=0 at hzero
    linear_combination 2*hzero
  exact (mul_eq_zero.mp hz).resolve_left (hill_s295_P_monic c θ t).ne_zero

/-- An actual globally defined stationary solution is constructed from the
abstract curve and the flow. Every field of the old structure is proved. -/
noncomputable def hillS295StationarySolution (hθ : ∀ t, HasDerivAt θ (hillS295Field c (θ t)) t) : HillSAPStationarySolution m c.R where
  q := hillS295Potential c θ
  dq := hillS295PotentialJet c θ
  P := hillS295P c θ
  G := hillS295G c θ
  J := hillS295J c θ
  K := hillS295K c θ
  monic := hill_s295_P_monic c θ
  degreeP := hill_s295_P_degree c θ
  degreeG := hill_s295_G_degree c θ
  degreeJ := hill_s295_J_degree c θ
  degreeK := hill_s295_K_degree c θ
  qjet := hill_s295_potential_jet c θ hθ
  jetP := hill_s295_P_jet c θ hθ
  jetG := hill_s295_G_jet c θ hθ
  jetJ := hill_s295_J_jet c θ hθ
  invariant := hill_s295_reconstructed_invariant c θ hθ
  trace := fun _ => rfl
  stationary := hill_s295_reconstructed_stationary c θ hθ

theorem hill_s295_potential_analytic (hθ : ∀ t, HasDerivAt θ (hillS295Field c (θ t)) t) (t : ℝ) : AnalyticAt ℝ (hillS295Potential c θ) t := by
  let s := hillS295StationarySolution c θ hθ
  exact hill_quadratic_ode_analytic (hillSAPStationaryState s) (hillSampleRhs m)
    (hill_stationary_state_smooth s) (hill_stationary_state_ode s) (.inl false) t

theorem hill_s295_reconstructed_lax (hθ : ∀ t, HasDerivAt θ (hillS295Field c (θ t)) t) (u : ℝ → ℝ) (hu : HillSmooth u) :
    hillLaxL (hillS295Potential c θ) (hillLaxA m (hillS295Potential c θ) (hillS295P c θ) u)=
      hillLaxA m (hillS295Potential c θ) (hillS295P c θ) (hillLaxL (hillS295Potential c θ) u) := by
  exact hill_lax_commutation_all_degrees (hillS295P c θ) (hillS295G c θ) (hillS295J c θ) (hillS295K c θ)
    (hill_s295_potential_smooth c θ hθ)
    (hill_smooth_polynomial_coeff _ (fun t => (hill_s295_P_degree c θ t).le) (hill_s295_P_eval_smooth c θ hθ))
    (hill_s295_P_monic c θ) (hill_s295_P_degree c θ) (hill_s295_G_degree c θ) (hill_s295_J_degree c θ)
    (hill_s295_K_degree c θ) (hill_s295_potential_jet c θ hθ) (hill_s295_P_jet c θ hθ)
    (hill_s295_G_jet c θ hθ) (hill_s295_J_jet c θ hθ) (hill_s295_reconstructed_stationary c θ hθ) u hu

theorem hill_s295_reconstructed_lax_square (hθ : ∀ t, HasDerivAt θ (hillS295Field c (θ t)) t) (u : ℝ → ℝ) (hu : HillSmooth u) :
    hillLaxA m (hillS295Potential c θ) (hillS295P c θ) (hillLaxA m (hillS295Potential c θ) (hillS295P c θ) u)=
      (fun t => -hillLaxPolynomial (hillS295Potential c θ) c.R u t) := by
  exact hill_lax_square_all_degrees (hillS295P c θ) (hillS295G c θ) (hillS295J c θ) c.R
    (hill_s295_potential_smooth c θ hθ) hu
    (hill_smooth_polynomial_coeff _ (fun t => (hill_s295_P_degree c θ t).le) (hill_s295_P_eval_smooth c θ hθ))
    (fun t => (hill_s295_P_degree c θ t).le) (hill_s295_G_degree c θ) (hill_s295_J_degree c θ)
    (hill_s295_P_jet c θ hθ) (hill_s295_G_jet c θ hθ) (hill_s295_reconstructed_invariant c θ hθ)
    (hill_s295_reconstructed_lax c θ hθ)

end Reconstruction

/-! Existence and uniqueness from arbitrary admissible real lifted divisors. -/
section InverseExistence
variable {m : ℕ} (c : HillS295Curve m)

theorem hill_s295_stationary_exists_from_divisor (μ ν : Fin m → ℝ) (hμ : μ∈hillS295Box c)
    (hν : ∀ i, (ν i)^2= -c.R.eval (μ i)) :
    ∃ s : HillSAPStationarySolution m c.R, s.P 0=hillS294SeedP μ ∧
      ∀ i, (s.G 0).eval (μ i)=2*ν i := by
  obtain ⟨θ,h1,h2,hθ⟩ := hill_s295_global_divisor_exists c μ ν hμ hν
  refine ⟨hillS295StationarySolution c θ hθ,?_,?_⟩
  · change hillS294SeedP (hillS295Mu c (θ 0))=hillS294SeedP μ
    rw [h1]
  · intro i
    have h := hill_s295_G_at_divisor c θ hθ 0 i
    rw [h1,h2] at h
    exact h

theorem hill_s295_stationary_G_top_zero (s : HillSAPStationarySolution m c.R) (t : ℝ) :
    (s.G t).coeff m=0 :=
  hill_polynomial_monic_jet_top_zero s.P s.G s.monic s.degreeP s.degreeG s.jetP t

theorem hill_s295_stationary_divisor_potential_unique (μ ν : Fin m → ℝ) (hμ : μ∈hillS295Box c)
    (s v : HillSAPStationarySolution m c.R) (hs : s.P 0=hillS294SeedP μ) (hv : v.P 0=hillS294SeedP μ)
    (hgs : ∀ i, (s.G 0).eval (μ i)=2*ν i) (hgv : ∀ i, (v.G 0).eval (μ i)=2*ν i) : s.q=v.q := by
  apply hill_stationary_seed_global_potential_unique s v 0 (hs.trans hv.symm)
  exact hill_s295_seed_jet_unique μ (hill_s295_box_injective c hμ) (s.G 0) (v.G 0)
    (s.degreeG 0) (v.degreeG 0) (hill_s295_stationary_G_top_zero c s 0) (hill_s295_stationary_G_top_zero c v 0)
    (fun i => (hgs i).trans (hgv i).symm)

theorem hill_s295_stationary_P_unique (s v : HillSAPStationarySolution m c.R)
    (hP : s.P 0=v.P 0) (hG : s.G 0=v.G 0) : s.P=v.P := by
  have h := hill_stationary_seed_global_state_unique s v 0 hP hG
  funext t
  apply hill_initial_sample_polynomial_unique _ _ (s.degreeP t).le (v.degreeP t).le
  intro i
  let j : Fin (2*m+1+1) := ⟨i.val,by omega⟩
  have hj := congrFun (congrFun h (.inr (⟨0,j⟩))) t
  exact hj

theorem hill_s295_stationary_G_unique (s v : HillSAPStationarySolution m c.R)
    (hP : s.P=v.P) : s.G=v.G := by
  funext t
  apply Polynomial.funext
  intro E
  have hs := s.jetP E t
  rw [hP] at hs
  exact hs.unique (v.jetP E t)

theorem hill_s295_stationary_J_unique (s v : HillSAPStationarySolution m c.R)
    (hG : s.G=v.G) : s.J=v.J := by
  funext t
  apply Polynomial.funext
  intro E
  have hs := s.jetG E t
  rw [hG] at hs
  exact hs.unique (v.jetG E t)

theorem hill_s295_stationary_K_unique (s v : HillSAPStationarySolution m c.R)
    (hJ : s.J=v.J) : s.K=v.K := by
  funext t
  apply Polynomial.funext
  intro E
  have hs := s.jetJ E t
  rw [hJ] at hs
  exact hs.unique (v.jetJ E t)

theorem hill_s295_stationary_dq_unique (s v : HillSAPStationarySolution m c.R)
    (hq : s.q=v.q) : s.dq=v.dq := by
  funext t
  have hs := s.qjet t
  rw [hq] at hs
  exact hs.unique (v.qjet t)

theorem hill_s295_stationary_solution_unique (s v : HillSAPStationarySolution m c.R)
    (hP : s.P 0=v.P 0) (hG : s.G 0=v.G 0) : s=v := by
  have hp := hill_s295_stationary_P_unique c s v hP hG
  have hg := hill_s295_stationary_G_unique c s v hp
  have hj := hill_s295_stationary_J_unique c s v hg
  have hk := hill_s295_stationary_K_unique c s v hj
  have hq := hill_stationary_seed_global_potential_unique s v 0 hP hG
  have hdq := hill_s295_stationary_dq_unique c s v hq
  cases s
  cases v
  simp_all

theorem hill_s295_inverse_stationary_exists_unique (μ ν : Fin m → ℝ) (hμ : μ∈hillS295Box c)
    (hν : ∀ i, (ν i)^2= -c.R.eval (μ i)) :
    ∃! s : HillSAPStationarySolution m c.R, s.P 0=hillS294SeedP μ ∧
      ∀ i, (s.G 0).eval (μ i)=2*ν i := by
  obtain ⟨s,hs,hgs⟩ := hill_s295_stationary_exists_from_divisor c μ ν hμ hν
  refine ⟨s,⟨hs,hgs⟩,?_⟩
  intro v hv
  apply hill_s295_stationary_solution_unique c v s (hv.1.trans hs.symm)
  exact hill_s295_seed_jet_unique μ (hill_s295_box_injective c hμ) (v.G 0) (s.G 0)
    (v.degreeG 0) (s.degreeG 0) (hill_s295_stationary_G_top_zero c v 0) (hill_s295_stationary_G_top_zero c s 0)
    (fun i => (hv.2 i).trans (hgs i).symm)

end InverseExistence
/-! Periodicity is a winding condition on the globally constructed flow. -/
section Periodicity
variable {m : ℕ} (c : HillS295Curve m)

theorem hill_s295_mu_winding (θ : Fin m → ℝ) (k : Fin m → ℤ) :
    hillS295Mu c (fun i => θ i+(k i:ℝ)*(2*Real.pi))=hillS295Mu c θ := by
  funext i
  simp only [hillS295Mu,hillS294GapPoint,Real.cos_add_int_mul_two_pi]

theorem hill_s295_nu_winding (θ : Fin m → ℝ) (k : Fin m → ℤ) :
    hillS295Nu c (fun i => θ i+(k i:ℝ)*(2*Real.pi))=hillS295Nu c θ := by
  funext i
  simp only [hillS295Nu,hillS294GapLift,hillS294GapPoint,Real.cos_add_int_mul_two_pi,
    Real.sin_add_int_mul_two_pi]

theorem hill_s295_field_winding (θ : Fin m → ℝ) (k : Fin m → ℤ) :
    hillS295Field c (fun i => θ i+(k i:ℝ)*(2*Real.pi))=hillS295Field c θ := by
  unfold hillS295Field
  rw [hill_s295_mu_winding]

theorem hill_s295_winding_global (θ : ℝ → Fin m → ℝ)
    (hθ : ∀ t, HasDerivAt θ (hillS295Field c (θ t)) t) (L : ℝ) (k : Fin m → ℤ)
    (hL : ∀ i, θ L i=θ 0 i+(k i:ℝ)*(2*Real.pi)) :
    ∀ t i, θ (t+L) i=θ t i+(k i:ℝ)*(2*Real.pi) := by
  let f : ℝ → Fin m → ℝ := fun t => θ (t+L)
  let g : ℝ → Fin m → ℝ := fun t i => θ t i+(k i:ℝ)*(2*Real.pi)
  have hf (t : ℝ) : HasDerivAt f (hillS295Field c (f t)) t := by
    apply hasDerivAt_pi.mpr
    intro i
    simpa [f,Function.comp_def] using
      (hill_s295_angular_coordinate c θ hθ (t+L) i).comp t ((hasDerivAt_id t).add_const L)
  have hg (t : ℝ) : HasDerivAt g (hillS295Field c (g t)) t := by
    change HasDerivAt g (hillS295Field c (fun i => θ t i+(k i:ℝ)*(2*Real.pi))) t
    rw [hill_s295_field_winding]
    apply hasDerivAt_pi.mpr
    intro i
    exact (hill_s295_angular_coordinate c θ hθ t i).add_const _
  have h0 : f 0=g 0 := by
    funext i
    simpa [f,g] using hL i
  have hh := hill_s295_global_angular_unique c f g hf hg h0
  exact fun t i => congrFun (congrFun hh t) i

theorem hill_s295_mu_periodic (θ : ℝ → Fin m → ℝ) (L : ℝ) (k : Fin m → ℤ)
    (h : ∀ t i, θ (t+L) i=θ t i+(k i:ℝ)*(2*Real.pi)) :
    Function.Periodic (fun t => hillS295Mu c (θ t)) L := by
  intro t
  change hillS295Mu c (θ (t+L)) = hillS295Mu c (θ t)
  rw [show θ (t+L)=(fun i => θ t i+(k i:ℝ)*(2*Real.pi)) from funext (h t)]
  exact hill_s295_mu_winding c (θ t) k

theorem hill_s295_nu_periodic (θ : ℝ → Fin m → ℝ) (L : ℝ) (k : Fin m → ℤ)
    (h : ∀ t i, θ (t+L) i=θ t i+(k i:ℝ)*(2*Real.pi)) :
    Function.Periodic (fun t => hillS295Nu c (θ t)) L := by
  intro t
  change hillS295Nu c (θ (t+L)) = hillS295Nu c (θ t)
  rw [show θ (t+L)=(fun i => θ t i+(k i:ℝ)*(2*Real.pi)) from funext (h t)]
  exact hill_s295_nu_winding c (θ t) k

theorem hill_s295_P_periodic (θ : ℝ → Fin m → ℝ) {L : ℝ}
    (h : Function.Periodic (fun t => hillS295Mu c (θ t)) L) : Function.Periodic (hillS295P c θ) L :=
  fun t => congrArg hillS294SeedP (h t)

theorem hill_s295_G_periodic (θ : ℝ → Fin m → ℝ)
    (hθ : ∀ t, HasDerivAt θ (hillS295Field c (θ t)) t) {L : ℝ}
    (h : Function.Periodic (hillS295P c θ) L) : Function.Periodic (hillS295G c θ) L :=
  hill_s295_jet_periodic _ (fun t => (hill_s295_P_degree c θ t).le) (hill_s295_P_eval_smooth c θ hθ) h

theorem hill_s295_J_periodic (θ : ℝ → Fin m → ℝ)
    (hθ : ∀ t, HasDerivAt θ (hillS295Field c (θ t)) t) {L : ℝ}
    (h : Function.Periodic (hillS295G c θ) L) : Function.Periodic (hillS295J c θ) L :=
  hill_s295_jet_periodic _ (hill_s295_G_degree c θ) (hill_s295_G_eval_smooth c θ hθ) h

theorem hill_s295_K_periodic (θ : ℝ → Fin m → ℝ)
    (hθ : ∀ t, HasDerivAt θ (hillS295Field c (θ t)) t) {L : ℝ}
    (h : Function.Periodic (hillS295J c θ) L) : Function.Periodic (hillS295K c θ) L :=
  hill_s295_jet_periodic _ (hill_s295_J_degree c θ) (hill_s295_J_eval_smooth c θ hθ) h

theorem hill_s295_potential_periodic (θ : ℝ → Fin m → ℝ) {L : ℝ}
    (h : Function.Periodic (hillS295P c θ) L) : Function.Periodic (hillS295Potential c θ) L := by
  intro t
  unfold hillS295Potential
  rw [h t]

theorem hill_s295_potentialJet_periodic (θ : ℝ → Fin m → ℝ) {L : ℝ}
    (hP : Function.Periodic (hillS295P c θ) L) (hG : Function.Periodic (hillS295G c θ) L) :
    Function.Periodic (hillS295PotentialJet c θ) L := by
  intro t
  unfold hillS295PotentialJet
  rw [hP t,hG t]

noncomputable def hillS295Flow (θ₀ : Fin m → ℝ) : ℝ → Fin m → ℝ :=
  Classical.choose (hill_s295_global_angular_exists c θ₀)

theorem hill_s295_flow_initial (θ₀ : Fin m → ℝ) : hillS295Flow c θ₀ 0=θ₀ :=
  (Classical.choose_spec (hill_s295_global_angular_exists c θ₀)).1

theorem hill_s295_flow_ode (θ₀ : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (hillS295Flow c θ₀) (hillS295Field c (hillS295Flow c θ₀ t)) t :=
  (Classical.choose_spec (hill_s295_global_angular_exists c θ₀)).2 t

def hillS295PeriodCertificate (θ₀ : Fin m → ℝ) (L : ℝ) : Prop :=
  ∃ k : Fin m → ℤ, ∀ i, hillS295Flow c θ₀ L i=θ₀ i+(k i:ℝ)*(2*Real.pi)

theorem hill_s295_periodic_stationary_solution (θ₀ : Fin m → ℝ) (L : ℝ)
    (hL : hillS295PeriodCertificate c θ₀ L) :
    ∃ s : HillSAPStationarySolution m c.R,
      s.P 0=hillS294SeedP (hillS295Mu c θ₀) ∧
      (∀ i, (s.G 0).eval (hillS295Mu c θ₀ i)=2*hillS295Nu c θ₀ i) ∧
      Function.Periodic s.q L ∧ Function.Periodic s.dq L ∧ Function.Periodic s.P L ∧
      Function.Periodic s.G L ∧ Function.Periodic s.J L ∧ Function.Periodic s.K L ∧
      (∀ t, AnalyticAt ℝ s.q t) := by
  let θ := hillS295Flow c θ₀
  have hθ := hill_s295_flow_ode c θ₀
  have h0 := hill_s295_flow_initial c θ₀
  obtain ⟨k,hk⟩ := hL
  have hw := hill_s295_winding_global c θ hθ L k (by simpa [θ,h0] using hk)
  have hp := hill_s295_P_periodic c θ (hill_s295_mu_periodic c θ L k hw)
  have hg := hill_s295_G_periodic c θ hθ hp
  have hj := hill_s295_J_periodic c θ hθ hg
  refine ⟨hillS295StationarySolution c θ hθ,?_,?_,hill_s295_potential_periodic c θ hp,
    hill_s295_potentialJet_periodic c θ hp hg,hp,hg,hj,hill_s295_K_periodic c θ hθ hj,
    hill_s295_potential_analytic c θ hθ⟩
  · change hillS294SeedP (hillS295Mu c (θ 0))=hillS294SeedP (hillS295Mu c θ₀)
    rw [show θ 0=θ₀ from h0]
  · intro i
    have hh := hill_s295_G_at_divisor c θ hθ 0 i
    rw [show θ 0=θ₀ from h0] at hh
    exact hh

end Periodicity

/-! Conserved real quadratic form on solutions of the reconstructed Hill equation. -/
section SpectralBridge
variable {m : ℕ} {R : ℝ[X]} (s : HillSAPStationarySolution m R)

noncomputable def hillS295FormU (E t : ℝ) : ℝ := (E+s.q t)*(s.P t).eval E+(s.J t).eval E/2
noncomputable def hillS295FormV (E t : ℝ) : ℝ := -(s.G t).eval E/2
noncomputable def hillS295FormW (E t : ℝ) : ℝ := (s.P t).eval E

theorem hill_s295_form_determinant (E t : ℝ) :
    hillS295FormU s E t*hillS295FormW s E t-(hillS295FormV s E t)^2=R.eval E := by
  have h := congrArg (fun P : ℝ[X] => P.eval E) (s.invariant t)
  rw [hill_spectral_polynomial_eval] at h
  unfold hillS295FormU hillS295FormV hillS295FormW
  linear_combination h

theorem hill_s295_form_U_jet (E t : ℝ) :
    HasDerivAt (hillS295FormU s E) (- (E+s.q t)*(s.G t).eval E) t := by
  have h := (((hasDerivAt_const t E).add (s.qjet t)).mul (s.jetP E t)).add ((s.jetJ E t).div_const 2)
  apply h.congr_deriv
  rw [hill_stationary_eval_rhs s.stationary E t]
  simp only [Pi.add_apply]
  ring

theorem hill_s295_form_V_jet (E t : ℝ) :
    HasDerivAt (hillS295FormV s E) (-(s.J t).eval E/2) t :=
  ((s.jetG E t).neg).div_const 2

theorem hill_s295_form_W_jet (E t : ℝ) :
    HasDerivAt (hillS295FormW s E) ((s.G t).eval E) t := s.jetP E t

noncomputable def hillS295EnergyForm (E : ℝ) (y p : ℝ → ℝ) (t : ℝ) : ℝ :=
  hillS295FormU s E t*(y t)^2+2*hillS295FormV s E t*y t*p t+hillS295FormW s E t*(p t)^2

theorem hill_s295_energy_form_derivative (E : ℝ) (y p : ℝ → ℝ)
    (hy : ∀ t, HasDerivAt y (p t) t) (hp : ∀ t, HasDerivAt p (-(E+s.q t)*y t) t) (t : ℝ) :
    HasDerivAt (hillS295EnergyForm s E y p) 0 t := by
  have hU := hill_s295_form_U_jet s E t
  have hV := hill_s295_form_V_jet s E t
  have hW := hill_s295_form_W_jet s E t
  have hh := ((hU.mul ((hy t).pow 2)).add ((((hV.const_mul 2).mul (hy t)).mul (hp t)))).add
    (hW.mul ((hp t).pow 2))
  apply hh.congr_deriv
  simp only [hillS295FormU,hillS295FormV,hillS295FormW,Pi.mul_apply,Pi.pow_apply]
  ring

theorem hill_s295_form_positive (E t : ℝ) (hR : 0<R.eval E) (hP : 0<(s.P t).eval E)
    (x y : ℝ) (hne : x≠0 ∨ y≠0) :
    0<hillS295FormU s E t*x^2+2*hillS295FormV s E t*x*y+hillS295FormW s E t*y^2 := by
  let U := hillS295FormU s E t
  let V := hillS295FormV s E t
  let W := hillS295FormW s E t
  have hw : 0<W := hP
  have hd : U*W-V^2=R.eval E := hill_s295_form_determinant s E t
  have he : W*(U*x^2+2*V*x*y+W*y^2)=R.eval E*x^2+(V*x+W*y)^2 := by
    rw [← hd]; ring
  have hpos : 0<R.eval E*x^2+(V*x+W*y)^2 := by
    rcases hne with hx|hy
    · exact add_pos_of_pos_of_nonneg (mul_pos hR (sq_pos_of_ne_zero hx)) (sq_nonneg _)
    · by_cases hx : x=0
      · simp [hx, sq_pos_of_ne_zero (mul_ne_zero hw.ne' hy)]
      · exact add_pos_of_pos_of_nonneg (mul_pos hR (sq_pos_of_ne_zero hx)) (sq_nonneg _)
  exact pos_of_mul_pos_right (he ▸ hpos) hw.le

end SpectralBridge
end SAP

#print axioms SAP.hill_s295_box_compact
#print axioms SAP.hill_s295_box_convex
#print axioms SAP.hill_s295_mu_box
#print axioms SAP.hill_s295_box_injective
#print axioms SAP.hill_s295_box_denominator
#print axioms SAP.hill_s295_box_factor_pos
#print axioms SAP.hill_s295_mu_injective
#print axioms SAP.hill_s295_mu_denominator
#print axioms SAP.hill_s295_factor_eval
#print axioms SAP.hill_s295_gap_curve_sign
#print axioms SAP.hill_s295_gap_curve_strict
#print axioms SAP.hill_s295_gap_left_root
#print axioms SAP.hill_s295_gap_right_root
#print axioms SAP.hill_s295_gap_derivative_eval
#print axioms SAP.hill_s295_gap_left_simple
#print axioms SAP.hill_s295_gap_right_simple
#print axioms SAP.hill_s295_lift_curve
#print axioms SAP.hill_s295_angular_field_ne
#print axioms SAP.hill_s295_separation_uniform
#print axioms SAP.hill_s295_factor_uniform_positive
#print axioms SAP.hill_s295_polynomial_contDiff
#print axioms SAP.hill_s295_denominator_smooth
#print axioms SAP.hill_s295_field_on_box_smooth_at
#print axioms SAP.hill_s295_mu_smooth
#print axioms SAP.hill_s295_field_smooth
#print axioms SAP.hill_s295_field_bounded
#print axioms SAP.hill_s295_field_on_box_lipschitz
#print axioms SAP.hill_s295_mu_lipschitz
#print axioms SAP.hill_s295_field_lipschitz
#print axioms SAP.hill_s295_ode_on_interval
#print axioms SAP.hill_s295_ode_overlap
#print axioms SAP.hill_s295_ode_global_exists
#print axioms SAP.hill_s295_ode_global_unique
#print axioms SAP.hill_s295_global_angular_exists
#print axioms SAP.hill_s295_global_angular_unique
#print axioms SAP.hill_s295_global_angular_exists_unique
#print axioms SAP.hill_s295_angular_smooth
#print axioms SAP.hill_s295_mu_trajectory_smooth
#print axioms SAP.hill_s295_angular_coordinate
#print axioms SAP.hill_s295_mu_dubrovin
#print axioms SAP.hill_s295_nu_dubrovin
#print axioms SAP.hill_s295_pair_monic
#print axioms SAP.hill_s295_pair_degree
#print axioms SAP.hill_s295_pair_eval
#print axioms SAP.hill_s295_prod_pair_monic
#print axioms SAP.hill_s295_prod_pair_degree
#print axioms SAP.hill_s295_endpoint_monic
#print axioms SAP.hill_s295_endpoint_degree
#print axioms SAP.hill_s295_endpoint_eval
#print axioms SAP.hill_s295_endpoint_factor_eval
#print axioms SAP.hill_s295_endpoint_factorization
#print axioms SAP.hill_s295_other_pair_pos
#print axioms SAP.hill_s295_endpoint_factor_positive
#print axioms SAP.hill_s295_endpoint_root_iff
#print axioms SAP.hill_s295_bottom_derivative
#print axioms SAP.hill_s295_endpoint_all_simple
#print axioms SAP.hill_s295_endpoint_negative_below
#print axioms SAP.hill_s295_endpoint_nonnegative_iff
#print axioms SAP.hill_s295_endpoint_positive_halfline
#print axioms SAP.hill_s295_angle_lift_exists
#print axioms SAP.hill_s295_seed_angles
#print axioms SAP.hill_s295_global_divisor_exists
#print axioms SAP.hill_s295_seed_product
#print axioms SAP.hill_s295_seed_eval_product
#print axioms SAP.hill_s295_seed_split
#print axioms SAP.hill_s295_seed_derivative
#print axioms SAP.hill_s295_seed_unique
#print axioms SAP.hill_s295_seed_eval_smooth
#print axioms SAP.hill_s295_jet_degree
#print axioms SAP.hill_s295_jet_eval
#print axioms SAP.hill_s295_jet_eval_smooth
#print axioms SAP.hill_s295_jet_coeff_zero
#print axioms SAP.hill_s295_jet_periodic
#print axioms SAP.hill_s295_fixed_eval_derivative
#print axioms SAP.hill_s295_moving_eval_jet
#print axioms SAP.hill_s295_seed_square_dvd
#print axioms SAP.hill_s295_monic_multiple_zero
#print axioms SAP.hill_s295_hermite_zero
#print axioms SAP.hill_s295_seed_jet_unique
#print axioms SAP.hill_s295_spectral_difference_degree
#print axioms SAP.hill_s295_spectral_derivative_at_root
#print axioms SAP.hill_s295_spectral_invariant_from_divisor
#print axioms SAP.hill_s295_P_monic
#print axioms SAP.hill_s295_P_degree
#print axioms SAP.hill_s295_P_root
#print axioms SAP.hill_s295_P_eval
#print axioms SAP.hill_s295_P_eval_smooth
#print axioms SAP.hill_s295_G_degree
#print axioms SAP.hill_s295_J_degree
#print axioms SAP.hill_s295_K_degree
#print axioms SAP.hill_s295_G_eval_smooth
#print axioms SAP.hill_s295_J_eval_smooth
#print axioms SAP.hill_s295_K_eval_smooth
#print axioms SAP.hill_s295_P_jet
#print axioms SAP.hill_s295_G_jet
#print axioms SAP.hill_s295_J_jet
#print axioms SAP.hill_s295_G_top_zero
#print axioms SAP.hill_s295_J_top_zero
#print axioms SAP.hill_s295_K_top_zero
#print axioms SAP.hill_s295_G_at_divisor
#print axioms SAP.hill_s295_J_at_divisor
#print axioms SAP.hill_s295_reconstructed_invariant
#print axioms SAP.hill_s295_potential_jet
#print axioms SAP.hill_s295_potential_smooth
#print axioms SAP.hill_s295_reconstructed_stationary
#print axioms SAP.hill_s295_potential_analytic
#print axioms SAP.hill_s295_reconstructed_lax
#print axioms SAP.hill_s295_reconstructed_lax_square
#print axioms SAP.hill_s295_stationary_exists_from_divisor
#print axioms SAP.hill_s295_stationary_G_top_zero
#print axioms SAP.hill_s295_stationary_divisor_potential_unique
#print axioms SAP.hill_s295_stationary_P_unique
#print axioms SAP.hill_s295_stationary_G_unique
#print axioms SAP.hill_s295_stationary_J_unique
#print axioms SAP.hill_s295_stationary_K_unique
#print axioms SAP.hill_s295_stationary_dq_unique
#print axioms SAP.hill_s295_stationary_solution_unique
#print axioms SAP.hill_s295_inverse_stationary_exists_unique
#print axioms SAP.hill_s295_mu_winding
#print axioms SAP.hill_s295_nu_winding
#print axioms SAP.hill_s295_field_winding
#print axioms SAP.hill_s295_winding_global
#print axioms SAP.hill_s295_mu_periodic
#print axioms SAP.hill_s295_nu_periodic
#print axioms SAP.hill_s295_P_periodic
#print axioms SAP.hill_s295_G_periodic
#print axioms SAP.hill_s295_J_periodic
#print axioms SAP.hill_s295_K_periodic
#print axioms SAP.hill_s295_potential_periodic
#print axioms SAP.hill_s295_potentialJet_periodic
#print axioms SAP.hill_s295_flow_initial
#print axioms SAP.hill_s295_flow_ode
#print axioms SAP.hill_s295_periodic_stationary_solution
#print axioms SAP.hill_s295_form_determinant
#print axioms SAP.hill_s295_form_U_jet
#print axioms SAP.hill_s295_form_V_jet
#print axioms SAP.hill_s295_form_W_jet
#print axioms SAP.hill_s295_energy_form_derivative
#print axioms SAP.hill_s295_form_positive


namespace SAP
open Polynomial
/-! S296: inverse spectral bridge via the conserved quadratic form.
The periodic realization is obtained from the actual stationary solution,
not from an assumed equality of its operator spectrum with the curve. -/
section S296Algebra

theorem hill_s296_form_intertwines (a b c d U V W : ℝ)
    (hd : a*d-b*c=1)
    (h1 : U*a^2+2*V*a*c+W*c^2=U)
    (h2 : U*a*b+V*(a*d+b*c)+W*c*d=V)
    (h3 : U*b^2+2*V*b*d+W*d^2=W) :
    U*(a-d)+2*V*c=0 ∧ U*b+W*c=0 ∧ W*(a-d)-2*V*b=0 := by
  refine ⟨?_,?_,?_⟩
  · linear_combination d*h1-c*h2-(U*a+V*c)*hd
  · linear_combination d*h2-c*h3-(U*b+V*d)*hd
  · linear_combination b*h2-a*h3+(V*b+W*d)*hd

theorem hill_s296_discriminant_expansion (a b c d : ℝ) (hd : a*d-b*c=1) :
    (a+d)^2-4=(a-d)^2+4*b*c := by
  linear_combination 4*hd

theorem hill_s296_discriminant_W (a b c d U V W : ℝ)
    (hd : a*d-b*c=1) (h1 : U*b+W*c=0) (h2 : W*(a-d)-2*V*b=0) :
    ((a+d)^2-4)*W^2 = -4*(U*W-V^2)*b^2 := by
  rw [hill_s296_discriminant_expansion a b c d hd]
  linear_combination (W*(a-d)+2*V*b)*h2+4*W*b*h1

theorem hill_s296_discriminant_U (a b c d U V W : ℝ)
    (hd : a*d-b*c=1) (h1 : U*b+W*c=0) (h2 : U*(a-d)+2*V*c=0) :
    ((a+d)^2-4)*U^2 = -4*(U*W-V^2)*c^2 := by
  rw [hill_s296_discriminant_expansion a b c d hd]
  linear_combination (U*(a-d)-2*V*c)*h2+4*U*c*h1

theorem hill_s296_positive_det_W (U V W : ℝ) (h : 0<U*W-V^2) : W≠0 := by
  intro hw
  rw [hw,mul_zero] at h
  nlinarith [sq_nonneg V]

theorem hill_s296_positive_det_band (a b c d U V W : ℝ)
    (hd : a*d-b*c=1) (h1 : U*b+W*c=0) (h2 : W*(a-d)-2*V*b=0)
    (hpos : 0<U*W-V^2) : (a+d)^2 ≤ 4 := by
  have h := hill_s296_discriminant_W a b c d U V W hd h1 h2
  have hw := sq_pos_of_ne_zero (hill_s296_positive_det_W U V W hpos)
  by_contra! hn
  have hl := mul_pos (sub_pos.mpr hn) hw
  have hr := mul_nonpos_of_nonpos_of_nonneg (by linarith : -4*(U*W-V^2) ≤ 0) (sq_nonneg b)
  linarith

theorem hill_s296_negative_det_scalar (a b c d U V W : ℝ)
    (hd : a*d-b*c=1) (h1 : U*(a-d)+2*V*c=0) (h2 : U*b+W*c=0)
    (h3 : W*(a-d)-2*V*b=0) (hneg : U*W-V^2<0) (hbnd : (a+d)^2 ≤ 4) :
    b=0 ∧ c=0 ∧ a=d ∧ a^2=1 := by
  have hb : b=0 := by
    by_contra hn
    have h := hill_s296_discriminant_W a b c d U V W hd h2 h3
    have hl := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hbnd) (sq_nonneg W)
    have hr := mul_pos (by linarith : 0< -4*(U*W-V^2)) (sq_pos_of_ne_zero hn)
    linarith
  have hc : c=0 := by
    by_contra hn
    have h := hill_s296_discriminant_U a b c d U V W hd h2 h1
    have hl := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hbnd) (sq_nonneg U)
    have hr := mul_pos (by linarith : 0< -4*(U*W-V^2)) (sq_pos_of_ne_zero hn)
    linarith
  have h := hill_s296_discriminant_expansion a b c d hd
  rw [hb,hc] at h hd
  have had : a=d := by nlinarith [sq_nonneg (a-d)]
  exact ⟨hb,hc,had,by rw [← had] at hd; nlinarith⟩

end S296Algebra

section S296Conservation
variable {m : ℕ} {R : ℝ[X]} (s : HillSAPStationarySolution m R)

theorem hill_s296_energy_constant (E : ℝ) (y p : ℝ → ℝ)
    (hy : ∀ t, HasDerivAt y (p t) t)
    (hp : ∀ t, HasDerivAt p (-(E+s.q t)*y t) t) (t u : ℝ) :
    hillS295EnergyForm s E y p t=hillS295EnergyForm s E y p u := by
  have h := hill_s295_energy_form_derivative s E y p hy hp
  exact is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt) (fun x => (h x).deriv) t u

theorem hill_s296_form_periodic {L : ℝ} (hq : Function.Periodic s.q L)
    (hP : Function.Periodic s.P L) (E : ℝ) :
    Function.Periodic (hillS295FormU s E) L ∧
    Function.Periodic (hillS295FormV s E) L ∧ Function.Periodic (hillS295FormW s E) L := by
  have hG := hill_periodic_polynomial_jet hP s.jetP
  have hJ := hill_periodic_polynomial_jet hG s.jetG
  refine ⟨?_,?_,?_⟩
  · intro t
    unfold hillS295FormU
    rw [hq t,hP t,hJ t]
  · intro t
    unfold hillS295FormV
    rw [hG t]
  · intro t
    unfold hillS295FormW
    rw [hP t]

theorem hill_s296_frame_form_invariant {E L : ℝ} (F : HillFrame s.q E)
    (hq : Function.Periodic s.q L) (hP : Function.Periodic s.P L) :
    let U := hillS295FormU s E 0
    let V := hillS295FormV s E 0
    let W := hillS295FormW s E 0
    let a := F.y L
    let b := F.z L
    let c := F.p L
    let d := F.r L
    U*a^2+2*V*a*c+W*c^2=U ∧
    U*a*b+V*(a*d+b*c)+W*c*d=V ∧
    U*b^2+2*V*b*d+W*d^2=W := by
  dsimp only
  obtain ⟨hu,hv,hw⟩ := hill_s296_form_periodic s hq hP E
  have hu0 := hu 0
  have hv0 := hv 0
  have hw0 := hw 0
  simp only [zero_add] at hu0 hv0 hw0
  have h1 := hill_s296_energy_constant s E F.y F.p F.first.1 F.first.2 L 0
  have h3 := hill_s296_energy_constant s E F.z F.r F.second.1 F.second.2 L 0
  have hy (t : ℝ) : HasDerivAt (fun x => F.y x+F.z x) (F.p t+F.r t) t :=
    (F.first.1 t).add (F.second.1 t)
  have hp (t : ℝ) : HasDerivAt (fun x => F.p x+F.r x) (-(E+s.q t)*(F.y t+F.z t)) t := by
    apply ((F.first.2 t).add (F.second.2 t)).congr_deriv
    ring
  have h2 := hill_s296_energy_constant s E (fun x => F.y x+F.z x) (fun x => F.p x+F.r x) hy hp L 0
  unfold hillS295EnergyForm at h1 h2 h3
  rw [hu0,hv0,hw0,F.y0,F.p0] at h1
  rw [hu0,hv0,hw0,F.z0,F.r0] at h3
  simp only [hu0,hv0,hw0,F.y0,F.p0,F.z0,F.r0,add_zero,zero_add] at h2
  have ha : hillS295FormU s E 0*(F.y L)^2+2*hillS295FormV s E 0*F.y L*F.p L+
      hillS295FormW s E 0*(F.p L)^2=hillS295FormU s E 0 := by simpa using h1
  have hd : hillS295FormU s E 0*(F.z L)^2+2*hillS295FormV s E 0*F.z L*F.r L+
      hillS295FormW s E 0*(F.r L)^2=hillS295FormW s E 0 := by simpa using h3
  refine ⟨ha,?_,hd⟩
  linear_combination (h2-ha-hd)/2

theorem hill_s296_frame_form_intertwines {E L : ℝ} (F : HillFrame s.q E)
    (hq : Function.Periodic s.q L) (hP : Function.Periodic s.P L) :
    let U := hillS295FormU s E 0
    let V := hillS295FormV s E 0
    let W := hillS295FormW s E 0
    let a := F.y L
    let b := F.z L
    let c := F.p L
    let d := F.r L
    U*(a-d)+2*V*c=0 ∧ U*b+W*c=0 ∧ W*(a-d)-2*V*b=0 := by
  obtain ⟨h1,h2,h3⟩ := hill_s296_frame_form_invariant s F hq hP
  exact hill_s296_form_intertwines _ _ _ _ _ _ _ (hill_frame_det F L) h1 h2 h3

theorem hill_s296_positive_curve_band {E L : ℝ} (F : HillFrame s.q E)
    (hq : Function.Periodic s.q L) (hP : Function.Periodic s.P L) (hR : 0<R.eval E) :
    (F.y L+F.r L)^2 ≤ 4 := by
  obtain ⟨_,h2,h3⟩ := hill_s296_frame_form_intertwines s F hq hP
  have hd := hill_s295_form_determinant s E 0
  exact hill_s296_positive_det_band _ _ _ _ _ _ _ (hill_frame_det F L) h2 h3 (hd.symm ▸ hR)

theorem hill_s296_negative_curve_scalar {E L : ℝ} (F : HillFrame s.q E)
    (hq : Function.Periodic s.q L) (hP : Function.Periodic s.P L) (hR : R.eval E<0)
    (hb : (F.y L+F.r L)^2 ≤ 4) : F.z L=0 ∧ F.p L=0 ∧ F.y L=F.r L ∧ (F.y L)^2=1 := by
  obtain ⟨h1,h2,h3⟩ := hill_s296_frame_form_intertwines s F hq hP
  have hd := hill_s295_form_determinant s E 0
  exact hill_s296_negative_det_scalar _ _ _ _ _ _ _ (hill_frame_det F L) h1 h2 h3 (hd.symm ▸ hR) hb

theorem hill_s296_negative_curve_not_elliptic {E L : ℝ} (F : HillFrame s.q E)
    (hq : Function.Periodic s.q L) (hP : Function.Periodic s.P L) (hR : R.eval E<0) :
    ¬ (F.y L+F.r L)^2 < 4 := by
  intro h
  obtain ⟨_,_,ha,hs⟩ := hill_s296_negative_curve_scalar s F hq hP hR h.le
  rw [← ha] at h
  nlinarith

theorem hill_s296_negative_curve_gap {L E : ℝ} (hL : 0<L) (hc : Continuous s.q)
    (hq : Function.Periodic s.q L) (hP : Function.Periodic s.P L) (hR : R.eval E<0) :
    4<(hillEnergyTrace s.q L hL hc hq E)^2 := by
  by_contra! hb
  let F := hillEnergyFrame s.q L hL hc hq E
  change (F.y L+F.r L)^2 ≤ 4 at hb
  obtain ⟨hz,hp,he,hs⟩ := hill_s296_negative_curve_scalar s F hq hP hR hb
  have hpun := hill_scalar_edge_punctured_elliptic hL hc hq hs (rfl : F.y L=F.y L) hz hp he.symm
  have hnear := eventually_nhdsWithin_iff.mp hpun
  have hn : ∀ᶠ x : ℝ in 𝓝 E, R.eval x<0 := R.continuousAt (Iio_mem_nhds hR)
  have hh : ∀ᶠ x : ℝ in 𝓝 E, x≠E → (hillEnergyTrace s.q L hL hc hq x)^2<4 := by
    filter_upwards [hnear] with x hx hne
    exact hx (show x∈({E}:Set ℝ)ᶜ from hne)
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp (hh.and hn)
  have hmem : dist (E+r/2) E<r := by
    rw [Real.dist_eq,show E+r/2-E=r/2 by ring,abs_of_pos (by linarith : 0<r/2)]
    linarith
  have hx := hball (y:=E+r/2) hmem
  exact hill_s296_negative_curve_not_elliptic s (hillEnergyFrame s.q L hL hc hq _) hq hP hx.2 (hx.1 (by linarith))

/-- A simple zero cannot be locally nonpositive, by Fermat's theorem. -/
theorem hill_s296_simple_root_positive_approach (R : ℝ[X]) (E : ℝ)
    (hz : R.eval E=0) (hd : R.derivative.eval E≠0) :
    ¬ (∀ᶠ x : ℝ in 𝓝 E, R.eval x ≤ 0) := by
  intro h
  have hm : IsLocalMax (fun x : ℝ => R.eval x) E := by
    change ∀ᶠ x : ℝ in 𝓝 E, R.eval x ≤ R.eval E
    rw [hz]
    exact h
  apply hd
  rw [← (R.hasDerivAt E).deriv]
  exact hm.deriv_eq_zero

theorem hill_s296_zero_curve_band {L E : ℝ} (hL : 0<L) (hc : Continuous s.q)
    (hq : Function.Periodic s.q L) (hP : Function.Periodic s.P L)
    (hz : R.eval E=0) (hd : R.derivative.eval E≠0) :
    (hillEnergyTrace s.q L hL hc hq E)^2 ≤ 4 := by
  by_contra! hn
  have hnear : ∀ᶠ x : ℝ in 𝓝 E, 4<(hillEnergyTrace s.q L hL hc hq x)^2 :=
    ((hill_energy_trace_continuous hL hc hq).pow 2).continuousAt (Ioi_mem_nhds hn)
  apply hill_s296_simple_root_positive_approach R E hz hd
  filter_upwards [hnear] with x hx
  exact le_of_not_gt (fun hp => (not_lt_of_ge (hill_s296_positive_curve_band s
    (hillEnergyFrame s.q L hL hc hq x) hq hP hp)) hx)

theorem hill_s296_trace_band_iff {L : ℝ} (hL : 0<L) (hc : Continuous s.q)
    (hq : Function.Periodic s.q L) (hP : Function.Periodic s.P L)
    (hs : ∀ E : ℝ, R.eval E=0 → R.derivative.eval E≠0) (E : ℝ) :
    (hillEnergyTrace s.q L hL hc hq E)^2 ≤ 4 ↔ 0 ≤ R.eval E := by
  constructor
  · intro hb
    exact le_of_not_gt (fun hn => (not_lt_of_ge hb) (hill_s296_negative_curve_gap s hL hc hq hP hn))
  · intro h
    rcases lt_or_eq_of_le h with hp | he
    · exact hill_s296_positive_curve_band s (hillEnergyFrame s.q L hL hc hq E) hq hP hp
    · exact hill_s296_zero_curve_band s hL hc hq hP he.symm (hs E he.symm)

theorem hill_s296_actual_spectrum {L : ℝ} (hL : 0<L) (hc : Continuous s.q)
    (hq : Function.Periodic s.q L) (hP : Function.Periodic s.P L)
    (hs : ∀ E : ℝ, R.eval E=0 → R.derivative.eval E≠0) :
    hillRealSpectrum hc = {E : ℝ | 0 ≤ R.eval E} := by
  rw [hill_real_spectrum_eq_discriminant hc hq hL]
  ext E
  exact hill_s296_trace_band_iff s hL hc hq hP hs E

theorem hill_s296_covariance_iff_curve {L : ℝ} (hL : 0<L) (hc : Continuous s.q)
    (hq : Function.Periodic s.q L) (hP : Function.Periodic s.P L)
    (hs : ∀ E : ℝ, R.eval E=0 → R.derivative.eval E≠0) :
    HillSAPCanonicalPure hL hc hq ↔ ∀ E : ℝ, 0 ≤ E → 0 ≤ R.eval E := by
  rw [hill_sap_canonical_iff hL hc hq,hill_s296_actual_spectrum s hL hc hq hP hs]
  rfl

end S296Conservation

section S296Return
variable {m : ℕ} (c : HillS295Curve m)

noncomputable def hillS296Translate (s : HillSAPStationarySolution m c.R) (L : ℝ) : HillSAPStationarySolution m c.R where
  q := fun t => s.q (t+L)
  dq := fun t => s.dq (t+L)
  P := fun t => s.P (t+L)
  G := fun t => s.G (t+L)
  J := fun t => s.J (t+L)
  K := fun t => s.K (t+L)
  monic := fun t => s.monic (t+L)
  degreeP := fun t => s.degreeP (t+L)
  degreeG := fun t => s.degreeG (t+L)
  degreeJ := fun t => s.degreeJ (t+L)
  degreeK := fun t => s.degreeK (t+L)
  qjet := fun t => by simpa [Function.comp_def] using (s.qjet (t+L)).comp t ((hasDerivAt_id t).add_const L)
  jetP := fun E t => by simpa [Function.comp_def] using (s.jetP E (t+L)).comp t ((hasDerivAt_id t).add_const L)
  jetG := fun E t => by simpa [Function.comp_def] using (s.jetG E (t+L)).comp t ((hasDerivAt_id t).add_const L)
  jetJ := fun E t => by simpa [Function.comp_def] using (s.jetJ E (t+L)).comp t ((hasDerivAt_id t).add_const L)
  invariant := fun t => s.invariant (t+L)
  trace := fun t => s.trace (t+L)
  stationary := fun t => s.stationary (t+L)

theorem hill_s296_return_solution (s : HillSAPStationarySolution m c.R) (L : ℝ)
    (hP : s.P L=s.P 0) (hG : s.G L=s.G 0) : hillS296Translate c s L=s := by
  apply hill_s295_stationary_solution_unique c
  · simpa [hillS296Translate] using hP
  · simpa [hillS296Translate] using hG

theorem hill_s296_return_periodic (s : HillSAPStationarySolution m c.R) (L : ℝ)
    (hP : s.P L=s.P 0) (hG : s.G L=s.G 0) :
    Function.Periodic s.q L ∧ Function.Periodic s.dq L ∧ Function.Periodic s.P L ∧
    Function.Periodic s.G L ∧ Function.Periodic s.J L ∧ Function.Periodic s.K L := by
  have h := hill_s296_return_solution c s L hP hG
  exact ⟨fun t => congrArg (fun v : HillSAPStationarySolution m c.R => v.q t) h,
    fun t => congrArg (fun v : HillSAPStationarySolution m c.R => v.dq t) h,
    fun t => congrArg (fun v : HillSAPStationarySolution m c.R => v.P t) h,
    fun t => congrArg (fun v : HillSAPStationarySolution m c.R => v.G t) h,
    fun t => congrArg (fun v : HillSAPStationarySolution m c.R => v.J t) h,
    fun t => congrArg (fun v : HillSAPStationarySolution m c.R => v.K t) h⟩

theorem hill_s296_periodic_iff_return (s : HillSAPStationarySolution m c.R) (L : ℝ) :
    (Function.Periodic s.q L ∧ Function.Periodic s.P L) ↔ (s.P L=s.P 0 ∧ s.G L=s.G 0) := by
  constructor
  · rintro ⟨_,hP⟩
    have hG := hill_periodic_polynomial_jet hP s.jetP
    exact ⟨by simpa using hP 0,by simpa using hG 0⟩
  · rintro ⟨hP,hG⟩
    have h := hill_s296_return_periodic c s L hP hG
    exact ⟨h.1,h.2.2.1⟩

theorem hill_s296_divisor_return_polynomials (θ : ℝ → Fin m → ℝ)
    (hθ : ∀ t, HasDerivAt θ (hillS295Field c (θ t)) t) (L : ℝ)
    (hμ : hillS295Mu c (θ L)=hillS295Mu c (θ 0))
    (hν : hillS295Nu c (θ L)=hillS295Nu c (θ 0)) :
    hillS295P c θ L=hillS295P c θ 0 ∧ hillS295G c θ L=hillS295G c θ 0 := by
  refine ⟨congrArg hillS294SeedP hμ,?_⟩
  apply hill_s295_seed_jet_unique (hillS295Mu c (θ 0)) (hill_s295_mu_injective c (θ 0))
    (hillS295G c θ L) (hillS295G c θ 0) (hill_s295_G_degree c θ L) (hill_s295_G_degree c θ 0)
    (hill_s295_G_top_zero c θ hθ L) (hill_s295_G_top_zero c θ hθ 0)
  intro i
  have hL := hill_s295_G_at_divisor c θ hθ L i
  have h0 := hill_s295_G_at_divisor c θ hθ 0 i
  rw [hμ,hν] at hL
  exact hL.trans h0.symm

theorem hill_s296_divisor_return_periodic (θ : ℝ → Fin m → ℝ)
    (hθ : ∀ t, HasDerivAt θ (hillS295Field c (θ t)) t) (L : ℝ)
    (hμ : hillS295Mu c (θ L)=hillS295Mu c (θ 0))
    (hν : hillS295Nu c (θ L)=hillS295Nu c (θ 0)) :
    Function.Periodic (hillS295Potential c θ) L ∧ Function.Periodic (hillS295P c θ) L := by
  obtain ⟨hP,hG⟩ := hill_s296_divisor_return_polynomials c θ hθ L hμ hν
  exact (hill_s296_periodic_iff_return c (hillS295StationarySolution c θ hθ) L).2 ⟨hP,hG⟩

end S296Return

section S296Ordered
variable {m : ℕ} (e : ℝ) (a b : Fin m → ℝ)
variable (hbottom : ∀ i, e<a i) (hwidth : ∀ i, a i<b i)
variable (hsep : ∀ i j, i≠j → b i<a j ∨ b j<a i)
include hbottom hwidth hsep

theorem hill_s296_ordered_spectrum (s : HillSAPStationarySolution m (hillS295EndpointR e a b))
    {L : ℝ} (hL : 0<L) (hc : Continuous s.q) (hq : Function.Periodic s.q L)
    (hP : Function.Periodic s.P L) :
    hillRealSpectrum hc = {E : ℝ | e ≤ E ∧ ∀ i, ¬ (a i<E ∧ E<b i)} := by
  rw [hill_s296_actual_spectrum s hL hc hq hP (fun E h => hill_s295_endpoint_all_simple e a b hbottom hwidth hsep h)]
  ext E
  exact hill_s295_endpoint_nonnegative_iff e a b hbottom hwidth hsep E

theorem hill_s296_ordered_admissibility (s : HillSAPStationarySolution m (hillS295EndpointR e a b))
    {L : ℝ} (hL : 0<L) (hc : Continuous s.q) (hq : Function.Periodic s.q L)
    (hP : Function.Periodic s.P L) :
    HillSAPCanonicalPure hL hc hq ↔ e ≤ 0 ∧ ∀ i, b i ≤ 0 := by
  rw [hill_sap_canonical_iff hL hc hq,hill_s296_ordered_spectrum e a b hbottom hwidth hsep s hL hc hq hP]
  constructor
  · intro hs
    have he := (hs (show (0:ℝ)∈Ici 0 from le_rfl)).1
    refine ⟨he,?_⟩
    intro i
    by_contra! hi
    let E := (max 0 (a i)+b i)/2
    have hm : max 0 (a i)<b i := max_lt hi (hwidth i)
    have hE : 0 ≤ E := by dsimp [E]; linarith [le_max_left (0:ℝ) (a i)]
    have ha : a i<E := by dsimp [E]; linarith [le_max_right (0:ℝ) (a i)]
    have hb : E<b i := by dsimp [E]; linarith
    exact (hs (show E∈Ici 0 from hE)).2 i ⟨ha,hb⟩
  · rintro ⟨he,hb⟩ E hE
    change 0 ≤ E at hE
    exact ⟨he.trans hE,fun i hi => (not_lt_of_ge ((hb i).trans hE)) hi.2⟩

/-- Existence, uniqueness, analyticity, exact spectrum and canonical SAP
admissibility for the reconstructed periodic stationary solution. The
finite-dimensional winding certificate is the explicit period datum. -/
theorem hill_s296_inverse_periodic_spectral
    (θ₀ : Fin m → ℝ) {L : ℝ} (hL : 0<L)
    (hret : hillS295PeriodCertificate (hillS295OrderedCurve e a b hbottom hwidth hsep) θ₀ L) :
    let c := hillS295OrderedCurve e a b hbottom hwidth hsep
    ∃! s : HillSAPStationarySolution m c.R,
      s.P 0=hillS294SeedP (hillS295Mu c θ₀) ∧
      (∀ i, (s.G 0).eval (hillS295Mu c θ₀ i)=2*hillS295Nu c θ₀ i) ∧
      Function.Periodic s.q L ∧ Function.Periodic s.P L ∧
      (∀ t, AnalyticAt ℝ s.q t) ∧
      ∃ hc : Continuous s.q, ∃ hp : Function.Periodic s.q L,
        hillRealSpectrum hc = {E : ℝ | e ≤ E ∧ ∀ i, ¬ (a i<E ∧ E<b i)} ∧
        (HillSAPCanonicalPure hL hc hp ↔ e ≤ 0 ∧ ∀ i, b i ≤ 0) := by
  dsimp only
  let c := hillS295OrderedCurve e a b hbottom hwidth hsep
  obtain ⟨s,hP,hG,hq,_,hper,_,_,_,ha⟩ := hill_s295_periodic_stationary_solution c θ₀ L hret
  have hc : Continuous s.q := continuous_iff_continuousAt.mpr (fun t => (ha t).continuousAt)
  refine ⟨s,⟨hP,hG,hq,hper,ha,hc,hq,?_,?_⟩,?_⟩
  · exact hill_s296_ordered_spectrum e a b hbottom hwidth hsep s hL hc hq hper
  · exact hill_s296_ordered_admissibility e a b hbottom hwidth hsep s hL hc hq hper
  · intro v hv
    apply hill_s295_stationary_solution_unique c v s (hv.1.trans hP.symm)
    exact hill_s295_seed_jet_unique (hillS295Mu c θ₀) (hill_s295_mu_injective c θ₀) (v.G 0) (s.G 0)
      (v.degreeG 0) (s.degreeG 0) (hill_s295_stationary_G_top_zero c v 0)
      (hill_s295_stationary_G_top_zero c s 0) (fun i => (hv.2.1 i).trans (hG i).symm)

end S296Ordered
end SAP

#print axioms SAP.hill_s296_form_intertwines
#print axioms SAP.hill_s296_discriminant_expansion
#print axioms SAP.hill_s296_discriminant_W
#print axioms SAP.hill_s296_discriminant_U
#print axioms SAP.hill_s296_positive_det_W
#print axioms SAP.hill_s296_positive_det_band
#print axioms SAP.hill_s296_negative_det_scalar
#print axioms SAP.hill_s296_energy_constant
#print axioms SAP.hill_s296_form_periodic
#print axioms SAP.hill_s296_frame_form_invariant
#print axioms SAP.hill_s296_frame_form_intertwines
#print axioms SAP.hill_s296_positive_curve_band
#print axioms SAP.hill_s296_negative_curve_scalar
#print axioms SAP.hill_s296_negative_curve_not_elliptic
#print axioms SAP.hill_s296_negative_curve_gap
#print axioms SAP.hill_s296_simple_root_positive_approach
#print axioms SAP.hill_s296_zero_curve_band
#print axioms SAP.hill_s296_trace_band_iff
#print axioms SAP.hill_s296_actual_spectrum
#print axioms SAP.hill_s296_covariance_iff_curve
#print axioms SAP.hill_s296_return_solution
#print axioms SAP.hill_s296_return_periodic
#print axioms SAP.hill_s296_periodic_iff_return
#print axioms SAP.hill_s296_divisor_return_polynomials
#print axioms SAP.hill_s296_divisor_return_periodic
#print axioms SAP.hill_s296_ordered_spectrum
#print axioms SAP.hill_s296_ordered_admissibility
#print axioms SAP.hill_s296_inverse_periodic_spectral

namespace SAP
open Polynomial

/-! S297: Abel differentials on the real lifted gap torus. The angular
coordinates remove the branch-point singularities of the usual differential.
The global injectivity problem is separated explicitly from the local identities. -/
section S297Abel
variable {m : ℕ} (c : HillS295Curve m)

noncomputable def hillS297GapCoordinate (i : Fin m) (x : ℝ) : ℝ :=
  hillS294GapPoint (c.a i) (c.b i) x

noncomputable def hillS297Weight (i : Fin m) (x : ℝ) : ℝ :=
  Real.sqrt ((c.S i).eval (hillS297GapCoordinate c i x))

noncomputable def hillS297Differential (p : ℝ[X]) (i : Fin m) (x : ℝ) : ℝ :=
  p.eval (hillS297GapCoordinate c i x) / hillS297Weight c i x

noncomputable def hillS297Primitive (p : ℝ[X]) (i : Fin m) (x : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..x, hillS297Differential c p i u

noncomputable def hillS297Abel (p : ℝ[X]) (θ : Fin m → ℝ) : ℝ :=
  ∑ i, hillS297Primitive c p i (θ i)

noncomputable def hillS297Cycle (p : ℝ[X]) (i : Fin m) : ℝ :=
  hillS297Primitive c p i (2*Real.pi)

noncomputable def hillS297AbelRate (p : ℝ[X]) (θ : Fin m → ℝ) : ℝ :=
  ∑ i, 2*p.eval (hillS295Mu c θ i) / hillS294DivisorDenominator (hillS295Mu c θ) i

theorem hill_s297_coordinate_bounds (i : Fin m) (x : ℝ) :
    hillS297GapCoordinate c i x ∈ Icc (c.a i) (c.b i) :=
  hill_s294_gap_point_bounds _ _ _ (c.width i).le

theorem hill_s297_weight_positive (i : Fin m) (x : ℝ) :
    0 < hillS297Weight c i x :=
  Real.sqrt_pos.2 (c.positive i _ (hill_s297_coordinate_bounds c i x))

theorem hill_s297_weight_ne (i : Fin m) (x : ℝ) : hillS297Weight c i x ≠ 0 :=
  ne_of_gt (hill_s297_weight_positive c i x)

theorem hill_s297_coordinate_continuous (i : Fin m) : Continuous (hillS297GapCoordinate c i) := by
  unfold hillS297GapCoordinate hillS294GapPoint
  exact continuous_const.add (continuous_const.mul Real.continuous_cos)

theorem hill_s297_weight_continuous (i : Fin m) : Continuous (hillS297Weight c i) := by
  unfold hillS297Weight
  exact Real.continuous_sqrt.comp ((c.S i).continuous.comp (hill_s297_coordinate_continuous c i))

theorem hill_s297_differential_continuous (p : ℝ[X]) (i : Fin m) :
    Continuous (hillS297Differential c p i) := by
  unfold hillS297Differential
  exact (p.continuous.comp (hill_s297_coordinate_continuous c i)).div
    (hill_s297_weight_continuous c i) (hill_s297_weight_ne c i)

theorem hill_s297_coordinate_winding (i : Fin m) (x : ℝ) (k : ℤ) :
    hillS297GapCoordinate c i (x+(k:ℝ)*(2*Real.pi)) = hillS297GapCoordinate c i x := by
  simp only [hillS297GapCoordinate,hillS294GapPoint,Real.cos_add_int_mul_two_pi]

theorem hill_s297_weight_winding (i : Fin m) (x : ℝ) (k : ℤ) :
    hillS297Weight c i (x+(k:ℝ)*(2*Real.pi)) = hillS297Weight c i x := by
  unfold hillS297Weight
  rw [hill_s297_coordinate_winding]

theorem hill_s297_differential_winding (p : ℝ[X]) (i : Fin m) (x : ℝ) (k : ℤ) :
    hillS297Differential c p i (x+(k:ℝ)*(2*Real.pi)) = hillS297Differential c p i x := by
  unfold hillS297Differential
  rw [hill_s297_coordinate_winding,hill_s297_weight_winding]

theorem hill_s297_primitive_zero (p : ℝ[X]) (i : Fin m) : hillS297Primitive c p i 0 = 0 := by
  simp [hillS297Primitive]

theorem hill_s297_primitive_derivative (p : ℝ[X]) (i : Fin m) (x : ℝ) :
    HasDerivAt (hillS297Primitive c p i) (hillS297Differential c p i x) x := by
  unfold hillS297Primitive
  have hc := hill_s297_differential_continuous c p i
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x) hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem hill_s297_primitive_continuous (p : ℝ[X]) (i : Fin m) :
    Continuous (hillS297Primitive c p i) :=
  continuous_iff_continuousAt.mpr (fun x => (hill_s297_primitive_derivative c p i x).continuousAt)

theorem hill_s297_primitive_shift (p : ℝ[X]) (i : Fin m) (x : ℝ) (k : ℤ) :
    hillS297Primitive c p i (x+(k:ℝ)*(2*Real.pi)) =
      hillS297Primitive c p i x + hillS297Primitive c p i ((k:ℝ)*(2*Real.pi)) := by
  let d : ℝ := (k:ℝ)*(2*Real.pi)
  let f : ℝ → ℝ := fun y => hillS297Primitive c p i (y+d)-hillS297Primitive c p i y
  have hd (y : ℝ) : HasDerivAt f 0 y := by
    have h := ((hill_s297_primitive_derivative c p i (y+d)).comp y ((hasDerivAt_id y).add_const d)).sub
      (hill_s297_primitive_derivative c p i y)
    apply h.congr_deriv
    simp only [mul_one]
    change hillS297Differential c p i (y+(k:ℝ)*(2*Real.pi))-hillS297Differential c p i y = 0
    rw [hill_s297_differential_winding,sub_self]
  have he := is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt) (fun y => (hd y).deriv) x 0
  change hillS297Primitive c p i (x+d)-hillS297Primitive c p i x =
    hillS297Primitive c p i (0+d)-hillS297Primitive c p i 0 at he
  rw [zero_add,hill_s297_primitive_zero,sub_zero] at he
  linarith

theorem hill_s297_primitive_integer_cycle (p : ℝ[X]) (i : Fin m) (k : ℤ) :
    hillS297Primitive c p i ((k:ℝ)*(2*Real.pi)) = (k:ℝ)*hillS297Cycle c p i := by
  induction k using Int.induction_on with
  | zero => simp [hill_s297_primitive_zero]
  | succ k ih =>
    have h := hill_s297_primitive_shift c p i ((k:ℝ)*(2*Real.pi)) 1
    push_cast at ih ⊢
    simp only [Int.cast_one,one_mul] at h
    rw [ih] at h
    rw [show ((k:ℝ)+1)*(2*Real.pi)=(k:ℝ)*(2*Real.pi)+2*Real.pi by ring, h]
    unfold hillS297Cycle
    ring
  | pred k ih =>
    have h := hill_s297_primitive_shift c p i ((-(k:ℝ)-1)*(2*Real.pi)) 1
    push_cast at ih ⊢
    simp only [Int.cast_one,one_mul] at h
    rw [show (-(k:ℝ)-1)*(2*Real.pi)+2*Real.pi= -(k:ℝ)*(2*Real.pi) by ring,ih] at h
    unfold hillS297Cycle at *
    linarith

theorem hill_s297_primitive_winding (p : ℝ[X]) (i : Fin m) (x : ℝ) (k : ℤ) :
    hillS297Primitive c p i (x+(k:ℝ)*(2*Real.pi)) =
      hillS297Primitive c p i x+(k:ℝ)*hillS297Cycle c p i := by
  rw [hill_s297_primitive_shift,hill_s297_primitive_integer_cycle]

theorem hill_s297_abel_winding (p : ℝ[X]) (θ : Fin m → ℝ) (k : Fin m → ℤ) :
    hillS297Abel c p (fun i => θ i+(k i:ℝ)*(2*Real.pi)) =
      hillS297Abel c p θ+∑ i, (k i:ℝ)*hillS297Cycle c p i := by
  unfold hillS297Abel
  simp only [hill_s297_primitive_winding,Finset.sum_add_distrib]

theorem hill_s297_differential_field (p : ℝ[X]) (θ : Fin m → ℝ) (i : Fin m) :
    hillS297Differential c p i (θ i)*hillS295Field c θ i =
      2*p.eval (hillS295Mu c θ i)/hillS294DivisorDenominator (hillS295Mu c θ) i := by
  have hs := hill_s297_weight_ne c i (θ i)
  have hd := hill_s295_mu_denominator c θ i
  change p.eval (hillS295Mu c θ i)/hillS297Weight c i (θ i)*
    (2*hillS297Weight c i (θ i)/hillS294DivisorDenominator (hillS295Mu c θ) i) = _
  field_simp [hs,hd]

theorem hill_s297_abel_derivative (p : ℝ[X]) (θ : ℝ → Fin m → ℝ)
    (hθ : ∀ t, HasDerivAt θ (hillS295Field c (θ t)) t) (t : ℝ) :
    HasDerivAt (fun x => hillS297Abel c p (θ x)) (hillS297AbelRate c p (θ t)) t := by
  unfold hillS297Abel hillS297AbelRate
  apply HasDerivAt.fun_sum
  intro i hi
  have h := (hill_s297_primitive_derivative c p i (θ t i)).comp t (hill_s295_angular_coordinate c θ hθ t i)
  rw [hill_s297_differential_field] at h
  exact h

end S297Abel

/-! Polynomial residue identity. No assertion about global Abel injectivity
is used in this algebraic part. -/
section S297Residue
variable {m : ℕ}

noncomputable def hillS297Cofactor (μ : Fin m → ℝ) (i : Fin m) : ℝ[X] :=
  ∏ j ∈ Finset.univ.erase i, (X-C (μ j))

theorem hill_s297_linear_prod_monic (μ : Fin m → ℝ) (s : Finset (Fin m)) :
    (∏ j ∈ s, (X-C (μ j))).Monic := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj]
    exact (monic_X_sub_C _).mul ih

theorem hill_s297_linear_prod_degree (μ : Fin m → ℝ) (s : Finset (Fin m)) :
    (∏ j ∈ s, (X-C (μ j))).natDegree = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj,Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _)
      (hill_s297_linear_prod_monic μ s).ne_zero,Polynomial.natDegree_X_sub_C,ih,Finset.card_insert_of_notMem hj]
    omega

theorem hill_s297_cofactor_monic (μ : Fin m → ℝ) (i : Fin m) : (hillS297Cofactor μ i).Monic :=
  hill_s297_linear_prod_monic μ _

theorem hill_s297_cofactor_degree (μ : Fin m → ℝ) (i : Fin m) : (hillS297Cofactor μ i).natDegree=m-1 := by
  unfold hillS297Cofactor
  rw [hill_s297_linear_prod_degree,Finset.card_erase_of_mem (Finset.mem_univ i)]
  simp

theorem hill_s297_cofactor_top (μ : Fin m → ℝ) (i : Fin m) : (hillS297Cofactor μ i).coeff (m - 1)=1 := by
  rw [← hill_s297_cofactor_degree μ i,Polynomial.coeff_natDegree]
  exact hill_s297_cofactor_monic μ i

theorem hill_s297_cofactor_self (μ : Fin m → ℝ) (i : Fin m) :
    (hillS297Cofactor μ i).eval (μ i)=hillS294DivisorDenominator μ i := by
  simp [hillS297Cofactor,hillS294DivisorDenominator,Polynomial.eval_prod]

theorem hill_s297_cofactor_other (μ : Fin m → ℝ) (i j : Fin m) (h : j≠i) :
    (hillS297Cofactor μ i).eval (μ j)=0 := by
  classical
  unfold hillS297Cofactor
  rw [Polynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h,Finset.mem_univ j⟩)
  simp

noncomputable def hillS297Interpolation (μ : Fin m → ℝ) (p : ℝ[X]) : ℝ[X] :=
  ∑ i, C (p.eval (μ i)/hillS294DivisorDenominator μ i)*hillS297Cofactor μ i

theorem hill_s297_interpolation_at (μ : Fin m → ℝ) (hμ : Function.Injective μ) (p : ℝ[X]) (j : Fin m) :
    (hillS297Interpolation μ p).eval (μ j)=p.eval (μ j) := by
  classical
  unfold hillS297Interpolation
  rw [Polynomial.eval_finsetSum,Finset.sum_eq_single j]
  · simp only [Polynomial.eval_mul,Polynomial.eval_C,hill_s297_cofactor_self]
    field_simp [hill_s294_divisor_denominator_ne μ hμ j]
  · intro i hi hij
    simp [hill_s297_cofactor_other μ i j (Ne.symm hij)]
  · simp

theorem hill_s297_interpolation_degree (μ : Fin m → ℝ) (p : ℝ[X]) :
    (hillS297Interpolation μ p).natDegree ≤ (m - 1) := by
  classical
  unfold hillS297Interpolation
  generalize (Finset.univ : Finset (Fin m)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have h := (Polynomial.natDegree_C_mul_le (p.eval (μ i) / hillS294DivisorDenominator μ i) (hillS297Cofactor μ i)).trans (hill_s297_cofactor_degree μ i).le
    exact (Polynomial.natDegree_add_le _ _).trans (max_le h ih)

theorem hill_s297_interpolation_exact (μ : Fin m → ℝ) (hμ : Function.Injective μ) (p : ℝ[X])
    (hm : 0 < m) (hp : p.natDegree ≤ (m - 1)) : hillS297Interpolation μ p=p := by
  let Q := hillS297Interpolation μ p-p
  have hd : Q.natDegree ≤ (m - 1) := by
    unfold Q
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le (hill_s297_interpolation_degree μ p) hp)
  have hr (i : Fin m) : Q.eval (μ i)=0 := by
    simp [Q,hill_s297_interpolation_at μ hμ]
  have hdiv : hillS294SeedP μ∣Q := by
    unfold hillS294SeedP
    apply hill_s294_divisor_product_dvd
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hr i
  have hz : Q=0 := hill_s295_monic_multiple_zero _ _ m (hill_s294_seed_monic μ)
    (hill_s294_seed_degree μ hμ) (by omega)
    (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < m)) hdiv
  exact sub_eq_zero.mp hz

theorem hill_s297_residue_sum (μ : Fin m → ℝ) (hμ : Function.Injective μ) (p : ℝ[X])
    (hm : 0 < m) (hp : p.natDegree ≤ (m - 1)) :
    (∑ i, p.eval (μ i)/hillS294DivisorDenominator μ i)=p.coeff (m - 1) := by
  have h := congrArg (fun Q : ℝ[X] => Q.coeff (m - 1)) (hill_s297_interpolation_exact μ hμ p hm hp)
  simpa only [hillS297Interpolation,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,hill_s297_cofactor_top,mul_one] using h

end S297Residue

section S297Linearization
variable {m : ℕ} (c : HillS295Curve m)

theorem hill_s297_abel_rate_constant (p : ℝ[X]) (hm : 0 < m) (hp : p.natDegree ≤ (m - 1)) (θ : Fin m → ℝ) :
    hillS297AbelRate c p θ=2*p.coeff (m - 1) := by
  unfold hillS297AbelRate
  calc
    (∑ i, 2*p.eval (hillS295Mu c θ i)/hillS294DivisorDenominator (hillS295Mu c θ) i) =
        2*(∑ i, p.eval (hillS295Mu c θ i)/hillS294DivisorDenominator (hillS295Mu c θ) i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by rw [hill_s297_residue_sum _ (hill_s295_mu_injective c θ) p hm hp]

theorem hill_s297_abel_linear (p : ℝ[X]) (hm : 0 < m) (hp : p.natDegree ≤ (m - 1))
    (θ : ℝ → Fin m → ℝ) (hθ : ∀ t, HasDerivAt θ (hillS295Field c (θ t)) t) (t : ℝ) :
    hillS297Abel c p (θ t)=hillS297Abel c p (θ 0)+2*p.coeff (m - 1)*t := by
  let f : ℝ → ℝ := fun x => hillS297Abel c p (θ x)-2*p.coeff (m - 1)*x
  have hd (x : ℝ) : HasDerivAt f 0 x := by
    have h := hill_s297_abel_derivative c p θ hθ x
    rw [hill_s297_abel_rate_constant c p hm hp] at h
    have hh := h.sub ((hasDerivAt_id x).const_mul (2*p.coeff (m - 1)))
    apply hh.congr_deriv
    ring
  have he := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) t 0
  change hillS297Abel c p (θ t)-2*p.coeff (m - 1)*t = hillS297Abel c p (θ 0)-2*p.coeff (m - 1)*0 at he
  linarith

/-- Intrinsic necessary condition, independent of the initial divisor. -/
theorem hill_s297_period_necessary (θ₀ : Fin m → ℝ) (L : ℝ) (hm : 0 < m)
    (hret : hillS295PeriodCertificate c θ₀ L) :
    ∃ k : Fin m → ℤ, ∀ p : ℝ[X], p.natDegree ≤ (m - 1) →
      (∑ i, (k i:ℝ)*hillS297Cycle c p i)=2*p.coeff (m - 1)*L := by
  obtain ⟨k,hk⟩ := hret
  refine ⟨k,?_⟩
  intro p hp
  have h := hill_s297_abel_linear c p hm hp (hillS295Flow c θ₀) (hill_s295_flow_ode c θ₀) L
  rw [hill_s295_flow_initial c θ₀,show hillS295Flow c θ₀ L=(fun i => θ₀ i+(k i:ℝ)*(2*Real.pi)) from funext hk,
    hill_s297_abel_winding] at h
  linarith

/-- The remaining global issue is stated separately: injectivity of the
lifted Abel map. This is not assumed in any preceding theorem. -/
def HillS297AbelInjective : Prop :=
  ∀ θ η : Fin m → ℝ, (∀ p : ℝ[X], p.natDegree ≤ (m - 1) → hillS297Abel c p θ=hillS297Abel c p η) → θ=η

theorem hill_s297_period_sufficient_of_injective (hinj : HillS297AbelInjective c)
    (θ₀ : Fin m → ℝ) (L : ℝ) (hm : 0 < m) (k : Fin m → ℤ)
    (hk : ∀ p : ℝ[X], p.natDegree ≤ (m - 1) →
      (∑ i, (k i:ℝ)*hillS297Cycle c p i)=2*p.coeff (m - 1)*L) :
    hillS295PeriodCertificate c θ₀ L := by
  refine ⟨k,?_⟩
  have he : hillS295Flow c θ₀ L=(fun i => θ₀ i+(k i:ℝ)*(2*Real.pi)) := by
    apply hinj
    intro p hp
    rw [hill_s297_abel_linear c p hm hp _ (hill_s295_flow_ode c θ₀),hill_s295_flow_initial c θ₀,
      hill_s297_abel_winding,hk p hp]
  exact fun i => congrFun he i

theorem hill_s297_period_iff_of_injective (hinj : HillS297AbelInjective c)
    (θ₀ : Fin m → ℝ) (L : ℝ) (hm : 0 < m) :
    hillS295PeriodCertificate c θ₀ L ↔
    ∃ k : Fin m → ℤ, ∀ p : ℝ[X], p.natDegree ≤ (m - 1) →
      (∑ i, (k i:ℝ)*hillS297Cycle c p i)=2*p.coeff (m - 1)*L := by
  constructor
  · exact hill_s297_period_necessary c θ₀ L hm
  · rintro ⟨k,hk⟩
    exact hill_s297_period_sufficient_of_injective c hinj θ₀ L hm k hk

end S297Linearization
end SAP

#print axioms SAP.hill_s297_coordinate_bounds
#print axioms SAP.hill_s297_weight_positive
#print axioms SAP.hill_s297_weight_ne
#print axioms SAP.hill_s297_coordinate_continuous
#print axioms SAP.hill_s297_weight_continuous
#print axioms SAP.hill_s297_differential_continuous
#print axioms SAP.hill_s297_coordinate_winding
#print axioms SAP.hill_s297_weight_winding
#print axioms SAP.hill_s297_differential_winding
#print axioms SAP.hill_s297_primitive_zero
#print axioms SAP.hill_s297_primitive_derivative
#print axioms SAP.hill_s297_primitive_continuous
#print axioms SAP.hill_s297_primitive_shift
#print axioms SAP.hill_s297_primitive_integer_cycle
#print axioms SAP.hill_s297_primitive_winding
#print axioms SAP.hill_s297_abel_winding
#print axioms SAP.hill_s297_differential_field
#print axioms SAP.hill_s297_abel_derivative
#print axioms SAP.hill_s297_linear_prod_monic
#print axioms SAP.hill_s297_linear_prod_degree
#print axioms SAP.hill_s297_cofactor_monic
#print axioms SAP.hill_s297_cofactor_degree
#print axioms SAP.hill_s297_cofactor_top
#print axioms SAP.hill_s297_cofactor_self
#print axioms SAP.hill_s297_cofactor_other
#print axioms SAP.hill_s297_interpolation_at
#print axioms SAP.hill_s297_interpolation_degree
#print axioms SAP.hill_s297_interpolation_exact
#print axioms SAP.hill_s297_residue_sum
#print axioms SAP.hill_s297_abel_rate_constant
#print axioms SAP.hill_s297_abel_linear
#print axioms SAP.hill_s297_period_necessary
#print axioms SAP.hill_s297_period_sufficient_of_injective
#print axioms SAP.hill_s297_period_iff_of_injective

namespace SAP
open Polynomial

/-! S298: Global injectivity of the lifted real Abel map. The proof uses
strict separation of the real gaps, rather than an assumed global inverse
or a covering-space theorem. A polynomial of degree at most m-1 separates
any prescribed signs on m disjoint closed gaps. The signed primitives are
strictly increasing, so equality of all Abel coordinates forces equality
of every lifted angle. -/
section S298Injectivity
variable {m : ℕ} (c : HillS295Curve m)

theorem hill_s298_gap_left_of_order (i j : Fin m) (hji : j ≠ i)
    (ha : c.a j ≤ c.a i) : c.b j < c.a i := by
  rcases c.separate j i hji with h | h
  · exact h
  · have hw := c.width i
    linarith

theorem hill_s298_separator (s : Finset (Fin m)) (hs : s.Nonempty)
    (i : Fin m) (hi : i ∉ s) (ha : ∀ j ∈ s, c.a j ≤ c.a i) :
    ∃ r : ℝ, r < c.a i ∧ ∀ j ∈ s, c.b j < r := by
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image s c.b hs
  have hji : j ≠ i := by
    intro he
    exact hi (he ▸ hj)
  have hb := hill_s298_gap_left_of_order c i j hji (ha j hj)
  refine ⟨(c.b j+c.a i)/2, by linarith, ?_⟩
  intro k hk
  have h := hmax k hk
  linarith

theorem hill_s298_sign_square (t : ℝ) (ht : t = 1 ∨ t = -1) : t*t=1 := by
  rcases ht with h | h <;> rw [h] <;> norm_num

theorem hill_s298_sign_opposite (u v : ℝ) (hu : u=1 ∨ u= -1)
    (hv : v=1 ∨ v= -1) (h : u≠v) : u= -v := by
  rcases hu with hu | hu <;> rcases hv with hv | hv <;> subst u <;> subst v <;> norm_num at *

theorem hill_s298_separator_degree (r : ℝ) : (C r-X : ℝ[X]).natDegree ≤ 1 := by
  exact (Polynomial.natDegree_sub_le _ _).trans (by simp)

/-- Sign interpolation on separated intervals, with an additional constant
sign on the entire right tail. The induction inserts gaps in increasing
order of their left endpoints. Only sign changes consume a degree. -/
theorem hill_s298_sign_polynomial_tail (ε : Fin m → ℝ)
    (hε : ∀ i, ε i=1 ∨ ε i= -1) (s : Finset (Fin m)) :
    ∃ (p : ℝ[X]) (t : ℝ),
      p.natDegree ≤ s.card-1 ∧ (t=1 ∨ t= -1) ∧
      (∀ i ∈ s, ∀ x ∈ Icc (c.a i) (c.b i), 0 < ε i*p.eval x) ∧
      (∀ x : ℝ, (∀ i ∈ s, c.b i<x) → 0<t*p.eval x) := by
  classical
  refine Finset.induction_on_max_value c.a s ?_ ?_
  · refine ⟨1,1,by simp,Or.inl rfl,?_,?_⟩
    · simp
    · intro x _
      simp
  · intro i s hi ha ih
    by_cases hs : s.Nonempty
    · obtain ⟨p,t,hdeg,ht,hg,htail⟩ := ih
      have hc : 0<s.card := Finset.card_pos.mpr hs
      obtain ⟨r,hr,hrs⟩ := hill_s298_separator c s hs i hi ha
      have hnew (x : ℝ) (hx : c.a i≤x) : ∀ j ∈ s, c.b j<x := by
        intro j hj
        exact (hrs j hj).trans (hr.trans_le hx)
      by_cases heq : ε i=t
      · refine ⟨p,ε i,?_,hε i,?_,?_⟩
        · rw [Finset.card_insert_of_notMem hi]
          omega
        · intro j hj x hx
          rcases Finset.mem_insert.mp hj with hji | hj'
          · subst j
            rw [heq]
            exact htail x (hnew x hx.1)
          · exact hg j hj' x hx
        · intro x hx
          rw [heq]
          exact htail x (fun j hj => hx j (Finset.mem_insert_of_mem hj))
      · have hopp := hill_s298_sign_opposite (ε i) t (hε i) ht heq
        refine ⟨p*(C r-X),ε i,?_,hε i,?_,?_⟩
        · have hmul := hill_natDegree_product_bound p (C r-X) hdeg (hill_s298_separator_degree r)
          rw [Finset.card_insert_of_notMem hi]
          omega
        · intro j hj x hx
          simp only [Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_X]
          rcases Finset.mem_insert.mp hj with hji | hj'
          · subst j
            have hp := htail x (hnew x hx.1)
            have hrx : 0<x-r := by linarith [hx.1]
            rw [hopp]
            calc
              0 < (t*p.eval x)*(x-r) := mul_pos hp hrx
              _ = -t*(p.eval x*(r-x)) := by ring
          · have hp := hg j hj' x hx
            have hrx : 0<r-x := by linarith [hx.2,hrs j hj']
            calc
              0 < (ε j*p.eval x)*(r-x) := mul_pos hp hrx
              _ = ε j*(p.eval x*(r-x)) := by ring
        · intro x hx
          have hp := htail x (fun j hj => hx j (Finset.mem_insert_of_mem hj))
          have hrx : 0<x-r := by
            have hx' := hx i (Finset.mem_insert_self i s)
            linarith [c.width i]
          simp only [Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_X]
          rw [hopp]
          calc
            0 < (t*p.eval x)*(x-r) := mul_pos hp hrx
            _ = -t*(p.eval x*(r-x)) := by ring
    · have he : s=∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      refine ⟨C (ε i),ε i,?_,hε i,?_,?_⟩
      · simp [he]
      · intro j hj x _
        have hji : j=i := by simpa [he] using hj
        subst j
        rw [Polynomial.eval_C,hill_s298_sign_square (ε i) (hε i)]
        norm_num
      · intro x _
        rw [Polynomial.eval_C,hill_s298_sign_square (ε i) (hε i)]
        norm_num

theorem hill_s298_sign_polynomial (ε : Fin m → ℝ) (hε : ∀ i, ε i=1 ∨ ε i= -1) :
    ∃ p : ℝ[X], p.natDegree ≤ m-1 ∧
      ∀ i x, x ∈ Icc (c.a i) (c.b i) → 0<ε i*p.eval x := by
  obtain ⟨p,t,hd,ht,hg,htail⟩ := hill_s298_sign_polynomial_tail c ε hε Finset.univ
  refine ⟨p,by simpa using hd,?_⟩
  intro i x hx
  exact hg i (Finset.mem_univ i) x hx

/-- Strict positivity of the signed differential holds on the entire
universal cover, including every branch-point angle. -/
theorem hill_s298_signed_differential_positive (p : ℝ[X]) (i : Fin m) (e : ℝ)
    (hp : ∀ x ∈ Icc (c.a i) (c.b i), 0<e*p.eval x) (u : ℝ) :
    0<e*hillS297Differential c p i u := by
  unfold hillS297Differential
  rw [← mul_div_assoc]
  exact div_pos (hp _ (hill_s297_coordinate_bounds c i u)) (hill_s297_weight_positive c i u)

theorem hill_s298_signed_primitive_strictMono (p : ℝ[X]) (i : Fin m) (e : ℝ)
    (hp : ∀ x ∈ Icc (c.a i) (c.b i), 0<e*p.eval x) :
    StrictMono (fun u : ℝ => e*hillS297Primitive c p i u) := by
  apply strictMono_of_hasDerivAt_pos (f' := fun u => e*hillS297Differential c p i u)
  · intro u
    exact (hill_s297_primitive_derivative c p i u).const_mul e
  · exact hill_s298_signed_differential_positive c p i e hp

theorem hill_s298_primitive_difference_nonnegative (p : ℝ[X]) (i : Fin m) (x y : ℝ)
    (hp : ∀ z ∈ Icc (c.a i) (c.b i), 0<(if x<y then (-1:ℝ) else 1)*p.eval z) :
    0≤hillS297Primitive c p i x-hillS297Primitive c p i y := by
  have hm := hill_s298_signed_primitive_strictMono c p i (if x<y then (-1:ℝ) else 1) hp
  by_cases h : x<y
  · have hh := hm h
    simp only [ite_eq_left h] at hh
    linarith
  · have hh := hm.monotone (le_of_not_gt h)
    simp only [ite_eq_right h,one_mul] at hh
    linarith

theorem hill_s298_primitive_difference_positive (p : ℝ[X]) (i : Fin m) (x y : ℝ)
    (hne : x≠y)
    (hp : ∀ z ∈ Icc (c.a i) (c.b i), 0<(if x<y then (-1:ℝ) else 1)*p.eval z) :
    0<hillS297Primitive c p i x-hillS297Primitive c p i y := by
  have hm := hill_s298_signed_primitive_strictMono c p i (if x<y then (-1:ℝ) else 1) hp
  rcases lt_or_gt_of_ne hne with h | h
  · have hh := hm h
    simp only [ite_eq_left h] at hh
    linarith
  · have hh := hm h
    simp only [ite_eq_right (not_lt_of_ge h.le),one_mul] at hh
    linarith

/-- Global separation, not merely local invertibility. -/
theorem hill_s298_abel_separates (θ η : Fin m → ℝ) (hne : θ≠η) :
    ∃ p : ℝ[X], p.natDegree ≤ m-1 ∧ hillS297Abel c p η<hillS297Abel c p θ := by
  classical
  let ε : Fin m → ℝ := fun i => if θ i<η i then -1 else 1
  have hε (i : Fin m) : ε i=1 ∨ ε i= -1 := by
    unfold ε
    split <;> simp
  obtain ⟨p,hd,hp⟩ := hill_s298_sign_polynomial c ε hε
  have hex : ∃ i : Fin m, θ i≠η i := by
    by_contra hn
    push Not at hn
    exact hne (funext hn)
  obtain ⟨i,hi⟩ := hex
  have hn (j : Fin m) : 0≤hillS297Primitive c p j (θ j)-hillS297Primitive c p j (η j) :=
    hill_s298_primitive_difference_nonnegative c p j (θ j) (η j) (hp j)
  have hpos := hill_s298_primitive_difference_positive c p i (θ i) (η i) hi (hp i)
  have hs : hillS297Primitive c p i (θ i)-hillS297Primitive c p i (η i) ≤
      ∑ j, (hillS297Primitive c p j (θ j)-hillS297Primitive c p j (η j)) :=
    Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)
  refine ⟨p,hd,?_⟩
  unfold hillS297Abel
  rw [Finset.sum_sub_distrib] at hs
  linarith

/-- The exact previously open proposition from S297 is proved, with no
extra assumptions on the curve and no restriction to a fundamental cell. -/
theorem hill_s298_abel_injective : HillS297AbelInjective c := by
  intro θ η he
  by_contra hn
  obtain ⟨p,hd,hp⟩ := hill_s298_abel_separates c θ η hn
  have hh := he p hd
  linarith

end S298Injectivity

section S298Periods
variable {m : ℕ} (c : HillS295Curve m)

/-- The intrinsic period condition contains only the curve and L. -/
def HillS298IntrinsicPeriod (L : ℝ) : Prop :=
  ∃ k : Fin m → ℤ, ∀ p : ℝ[X], p.natDegree ≤ m-1 →
    (∑ i, (k i:ℝ)*hillS297Cycle c p i)=2*p.coeff (m-1)*L

theorem hill_s298_period_iff (θ₀ : Fin m → ℝ) (L : ℝ) (hm : 0 < m) :
    hillS295PeriodCertificate c θ₀ L ↔ HillS298IntrinsicPeriod c L :=
  hill_s297_period_iff_of_injective c (hill_s298_abel_injective c) θ₀ L hm

theorem hill_s298_period_sufficient (θ₀ : Fin m → ℝ) (L : ℝ) (hm : 0 < m)
    (h : HillS298IntrinsicPeriod c L) : hillS295PeriodCertificate c θ₀ L :=
  (hill_s298_period_iff c θ₀ L hm).mpr h

theorem hill_s298_period_independent (θ η : Fin m → ℝ) (L : ℝ) (hm : 0 < m) :
    hillS295PeriodCertificate c θ L ↔ hillS295PeriodCertificate c η L :=
  (hill_s298_period_iff c θ L hm).trans (hill_s298_period_iff c η L hm).symm

/-- Genus zero has no angle variables, so every return time is admissible.
The positive-genus coefficient formula is intentionally not used at m=0. -/
theorem hill_s298_genus_zero_period (c₀ : HillS295Curve 0) (θ : Fin 0 → ℝ) (L : ℝ) :
    hillS295PeriodCertificate c₀ θ L := by
  exact ⟨fun _ => 0,fun i => Fin.elim0 i⟩

/-- Unified return condition including the empty divisor. -/
def HillS298Period (L : ℝ) : Prop := m=0 ∨ HillS298IntrinsicPeriod c L

theorem hill_s298_period_all_genus (θ : Fin m → ℝ) (L : ℝ) :
    hillS295PeriodCertificate c θ L ↔ HillS298Period c L := by
  by_cases hm : m=0
  · subst m
    constructor
    · intro _
      exact Or.inl rfl
    · intro _
      exact hill_s298_genus_zero_period c θ L
  · have hpos : 0 < m := Nat.pos_of_ne_zero hm
    unfold HillS298Period
    rw [or_iff_right hm]
    exact hill_s298_period_iff c θ L hpos

/-- Integer winding is unique: no nonzero integer cycle combination can
vanish on all the Abel differentials. -/
theorem hill_s298_cycle_integer_kernel (k : Fin m → ℤ)
    (hk : ∀ p : ℝ[X], p.natDegree ≤ m-1 → ∑ i, (k i:ℝ)*hillS297Cycle c p i=0) :
    k=0 := by
  let θ : Fin m → ℝ := fun _ => 0
  let η : Fin m → ℝ := fun i => θ i+(k i:ℝ)*(2*Real.pi)
  have he : η=θ := by
    apply hill_s298_abel_injective c
    intro p hp
    change hillS297Abel c p (fun i => θ i+(k i:ℝ)*(2*Real.pi))=hillS297Abel c p θ
    rw [hill_s297_abel_winding,hk p hp,add_zero]
  funext i
  have hh := congrFun he i
  change 0+(k i:ℝ)*(2*Real.pi)=0 at hh
  have hz : (k i:ℝ)=0 := by
    have hm : (k i:ℝ)*(2*Real.pi)=0 := by linarith
    rcases mul_eq_zero.mp hm with h | h
    · exact h
    · linarith [Real.pi_pos]
  change k i=0
  exact_mod_cast hz

end S298Periods

section S298Inverse
variable {m : ℕ} (e : ℝ) (a b : Fin m → ℝ)
variable (hbottom : ∀ i, e<a i) (hwidth : ∀ i, a i<b i)
variable (hsep : ∀ i j, i≠j → b i<a j ∨ b j<a i)
include hbottom hwidth hsep

/-- Final constructive inverse statement with intrinsic spectral periods.
The return condition is now derived, rather than supplied as a hypothesis.
The explicit spectrum and covariance conclusion are inherited unchanged
from the verified S296 theorem. -/
theorem hill_s298_inverse_intrinsic_spectral
    (θ₀ : Fin m → ℝ) {L : ℝ} (hL : 0<L)
    (hper : HillS298Period (hillS295OrderedCurve e a b hbottom hwidth hsep) L) :
    let c := hillS295OrderedCurve e a b hbottom hwidth hsep
    ∃! s : HillSAPStationarySolution m c.R,
      s.P 0=hillS294SeedP (hillS295Mu c θ₀) ∧
      (∀ i, (s.G 0).eval (hillS295Mu c θ₀ i)=2*hillS295Nu c θ₀ i) ∧
      Function.Periodic s.q L ∧ Function.Periodic s.P L ∧
      (∀ t, AnalyticAt ℝ s.q t) ∧
      ∃ hc : Continuous s.q, ∃ hp : Function.Periodic s.q L,
        hillRealSpectrum hc = {E : ℝ | e ≤ E ∧ ∀ i, ¬ (a i<E ∧ E<b i)} ∧
        (HillSAPCanonicalPure hL hc hp ↔ e ≤ 0 ∧ ∀ i, b i ≤ 0) := by
  exact hill_s296_inverse_periodic_spectral e a b hbottom hwidth hsep θ₀ hL
    ((hill_s298_period_all_genus _ θ₀ L).mpr hper)

end S298Inverse
end SAP

#print axioms SAP.hill_s298_gap_left_of_order
#print axioms SAP.hill_s298_separator
#print axioms SAP.hill_s298_sign_square
#print axioms SAP.hill_s298_sign_opposite
#print axioms SAP.hill_s298_separator_degree
#print axioms SAP.hill_s298_sign_polynomial_tail
#print axioms SAP.hill_s298_sign_polynomial
#print axioms SAP.hill_s298_signed_differential_positive
#print axioms SAP.hill_s298_signed_primitive_strictMono
#print axioms SAP.hill_s298_primitive_difference_nonnegative
#print axioms SAP.hill_s298_primitive_difference_positive
#print axioms SAP.hill_s298_abel_separates
#print axioms SAP.hill_s298_abel_injective
#print axioms SAP.hill_s298_period_iff
#print axioms SAP.hill_s298_period_sufficient
#print axioms SAP.hill_s298_period_independent
#print axioms SAP.hill_s298_genus_zero_period
#print axioms SAP.hill_s298_period_all_genus
#print axioms SAP.hill_s298_cycle_integer_kernel
#print axioms SAP.hill_s298_inverse_intrinsic_spectral

namespace SAP
open Polynomial

/-! S299 consolidation. The four targets are tracked separately:
A direct/inverse reconstruction (fixed ordered curve, then arbitrary actual potentials),
B uniqueness of stationary jets from the potential and potential-only periodicity,
C real Abel coordinates and their period lattice,
D a common classification theorem. No new mathematical axiom is introduced. -/

section S299Uniqueness
variable {m : ℕ} {R : ℝ[X]}

theorem hill_s299_jet_coeff_eq (P Q G H : ℝ → ℝ[X])
    (hp : ∀ t, (P t).natDegree ≤ m) (hq : ∀ t, (Q t).natDegree ≤ m)
    (hg : ∀ t, (G t).natDegree ≤ m) (hh : ∀ t, (H t).natDegree ≤ m)
    (h1 : ∀ E t, HasDerivAt (fun x => (P x).eval E) ((G t).eval E) t)
    (h2 : ∀ E t, HasDerivAt (fun x => (Q x).eval E) ((H t).eval E) t)
    (k : ℕ) (he : ∀ t, (P t).coeff k = (Q t).coeff k) (t : ℝ) :
    (G t).coeff k = (H t).coeff k := by
  have h := hill_polynomial_coeff_time_derivative P G hp hg h1 k t
  rw [show (fun x => (P x).coeff k) = (fun x => (Q x).coeff k) from funext he] at h
  exact h.unique (hill_polynomial_coeff_time_derivative Q H hq hh h2 k t)

theorem hill_s299_difference_degree (P Q : ℝ[X]) (n : ℕ)
    (h : ∀ k, n < k → P.coeff k = Q.coeff k) : (P-Q).natDegree ≤ n := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [Polynomial.coeff_sub,h k hk,sub_self]

/-- Compare the top coefficient of the difference of the two spectral identities.
The terms containing time jets have one degree less than the leading X term. -/
theorem hill_s299_spectral_coeff_step (q : ℝ) (P Q G H J K : ℝ[X]) (m n : ℕ)
    (hp : P.natDegree ≤ m) (hq : Q.natDegree ≤ m)
    (hg : G.natDegree ≤ m) (hh : H.natDegree ≤ m)
    (hj : J.natDegree ≤ m) (_hk : K.natDegree ≤ m)
    (htp : P.coeff m = 1) (htq : Q.coeff m = 1)
    (hd : (P-Q).natDegree ≤ n) (he : (G-H).natDegree ≤ n)
    (hf : (J-K).natDegree ≤ n)
    (hi : hillSpectralPolynomial q P G J = hillSpectralPolynomial q Q H K) :
    P.coeff n = Q.coeff n := by
  let T := (P-Q)*(P+Q)
  let U := (P-Q)*J+Q*(J-K)
  let V := (G-H)*(G+H)
  have hsum : (P+Q).natDegree ≤ m := (Polynomial.natDegree_add_le _ _).trans (max_le hp hq)
  have hsumG : (G+H).natDegree ≤ m := (Polynomial.natDegree_add_le _ _).trans (max_le hg hh)
  have hT : T.natDegree ≤ n+m := hill_natDegree_product_bound _ _ hd hsum
  have hU : U.natDegree ≤ n+m := by
    unfold U
    apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · exact hill_natDegree_product_bound _ _ hd hj
    · simpa only [Nat.add_comm] using (hill_natDegree_product_bound Q (J-K) hq hf)
  have hV : V.natDegree ≤ n+m := hill_natDegree_product_bound _ _ he hsumG
  let W := C q*T+C (1/2:ℝ)*U-C (1/4:ℝ)*V
  have hW : W.natDegree ≤ n+m := by
    unfold W
    apply (Polynomial.natDegree_sub_le _ _).trans
    apply max_le
    · exact (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_C_mul_le q T).trans hT)
        ((Polynomial.natDegree_C_mul_le (1/2:ℝ) U).trans hU))
    · exact (Polynomial.natDegree_C_mul_le (1/4:ℝ) V).trans hV
  have hzero : X*T+W=0 := by
    calc
      X*T+W = hillSpectralPolynomial q P G J-hillSpectralPolynomial q Q H K := by
        unfold T W U V hillSpectralPolynomial
        ring
      _ = 0 := sub_eq_zero.mpr hi
  have ht : T.coeff (n+m) = (P-Q).coeff n*(P+Q).coeff m :=
    Polynomial.coeff_mul_add_eq_of_natDegree_le hd hsum
  have htop : (P+Q).coeff m = 2 := by rw [Polynomial.coeff_add,htp,htq]; norm_num
  have hz := congrArg (fun p : ℝ[X] => p.coeff (n+m+1)) hzero
  rw [Polynomial.coeff_add,Polynomial.coeff_X_mul,
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : W.natDegree < n+m+1),
    Polynomial.coeff_zero,add_zero,ht,htop,Polynomial.coeff_sub] at hz
  linarith

/-- Fixed spectral polynomial and potential determine every coefficient of P.
Descending induction uses the differential jets only above the current degree. -/
theorem hill_s299_stationary_P_of_potential (s v : HillSAPStationarySolution m R)
    (hq : s.q = v.q) : s.P = v.P := by
  have hhigh (k : ℕ) (hk : m < k) (t : ℝ) : (s.P t).coeff k = (v.P t).coeff k := by
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [s.degreeP]; exact hk),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [v.degreeP]; exact hk)]
  have hstep (n : ℕ) (h : ∀ k, n < k → ∀ t, (s.P t).coeff k = (v.P t).coeff k) (t : ℝ) :
      (s.P t).coeff n = (v.P t).coeff n := by
    have hg (k : ℕ) (hk : n < k) (x : ℝ) : (s.G x).coeff k = (v.G x).coeff k :=
      hill_s299_jet_coeff_eq s.P v.P s.G v.G (fun t => (s.degreeP t).le)
        (fun t => (v.degreeP t).le) s.degreeG v.degreeG s.jetP v.jetP k (h k hk) x
    have hj (k : ℕ) (hk : n < k) (x : ℝ) : (s.J x).coeff k = (v.J x).coeff k :=
      hill_s299_jet_coeff_eq s.G v.G s.J v.J s.degreeG v.degreeG s.degreeJ v.degreeJ
        s.jetG v.jetG k (hg k hk) x
    apply hill_s299_spectral_coeff_step (s.q t) (s.P t) (v.P t) (s.G t) (v.G t) (s.J t) (v.J t) m n
      (s.degreeP t).le (v.degreeP t).le (s.degreeG t) (v.degreeG t) (s.degreeJ t) (v.degreeJ t)
      (hill_monic_top_coeff _ (s.monic t) (s.degreeP t)) (hill_monic_top_coeff _ (v.monic t) (v.degreeP t))
      (hill_s299_difference_degree _ _ n (fun k hk => h k hk t))
      (hill_s299_difference_degree _ _ n (fun k hk => hg k hk t))
      (hill_s299_difference_degree _ _ n (fun k hk => hj k hk t))
    rw [s.invariant t,show s.q t = v.q t from congrFun hq t,v.invariant t]
  have hdown : ∀ d k : ℕ, m-k=d → ∀ t, (s.P t).coeff k = (v.P t).coeff k := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro k hk
      by_cases hmk : m < k
      · exact hhigh k hmk
      · intro t
        apply hstep k _ t
        intro j hj x
        by_cases hmj : m < j
        · exact hhigh j hmj x
        · exact ih (m-j) (by omega) j rfl x
  funext t
  apply AddMonoidAlgebra.ext
  ext k
  exact hdown (m-k) k rfl t

end S299Uniqueness

section S299PotentialPeriod
variable {m : ℕ} (c : HillS295Curve m)

theorem hill_s299_stationary_potential_injective (s v : HillSAPStationarySolution m c.R)
    (hq : s.q = v.q) : s = v := by
  have hp := hill_s299_stationary_P_of_potential s v hq
  have hg := hill_s295_stationary_G_unique c s v hp
  exact hill_s295_stationary_solution_unique c s v (congrFun hp 0) (congrFun hg 0)

theorem hill_s299_potential_period_P (s : HillSAPStationarySolution m c.R) (L : ℝ)
    (hq : Function.Periodic s.q L) : Function.Periodic s.P L := by
  have he : hillS296Translate c s L = s :=
    hill_s299_stationary_potential_injective c _ _ (funext hq)
  intro t
  exact congrArg (fun v : HillSAPStationarySolution m c.R => v.P t) he

theorem hill_s299_potential_period_return (s : HillSAPStationarySolution m c.R) (L : ℝ) :
    Function.Periodic s.q L ↔ s.P L=s.P 0 ∧ s.G L=s.G 0 := by
  constructor
  · intro h
    exact (hill_s296_periodic_iff_return c s L).mp ⟨h,hill_s299_potential_period_P c s L h⟩
  · exact fun h => ((hill_s296_periodic_iff_return c s L).mpr h).1

theorem hill_s299_potential_period_all_jets (s : HillSAPStationarySolution m c.R) (L : ℝ)
    (h : Function.Periodic s.q L) : Function.Periodic s.dq L ∧ Function.Periodic s.P L ∧
      Function.Periodic s.G L ∧ Function.Periodic s.J L ∧ Function.Periodic s.K L := by
  obtain ⟨hp,hg⟩ := (hill_s299_potential_period_return c s L).mp h
  exact (hill_s296_return_periodic c s L hp hg).2

/-- The labelled root in each separated gap is uniquely determined by P. -/
theorem hill_s299_seedP_injective (μ η : Fin m → ℝ) (hμ : μ ∈ hillS295Box c)
    (hη : η ∈ hillS295Box c) (h : hillS294SeedP μ = hillS294SeedP η) : μ = η := by
  classical
  funext i
  have hz := hill_s294_seed_root μ i
  rw [h,hill_s295_seed_eval_product η (hill_s295_box_injective c hη)] at hz
  obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp hz
  have he : μ i = η j := sub_eq_zero.mp hj
  have hij : i=j := by
    by_contra hn
    rcases c.separate i j hn with h1 | h1
    · linarith [hμ.2 i,hη.1 j]
    · linarith [hμ.1 i,hη.2 j]
  simpa [hij] using he

/-- Potential equality implies equality of the complete lifted divisor, not just
its unordered first coordinates. -/
theorem hill_s299_potential_determines_seed (s v : HillSAPStationarySolution m c.R)
    (μ ν η ξ : Fin m → ℝ) (hμ : μ ∈ hillS295Box c) (hη : η ∈ hillS295Box c)
    (hs : s.P 0=hillS294SeedP μ) (hv : v.P 0=hillS294SeedP η)
    (hgs : ∀ i, (s.G 0).eval (μ i)=2*ν i) (hgv : ∀ i, (v.G 0).eval (η i)=2*ξ i)
    (hq : s.q=v.q) : μ=η ∧ ν=ξ := by
  have he := hill_s299_stationary_potential_injective c s v hq
  have hm : μ=η := hill_s299_seedP_injective c μ η hμ hη (by rw [← hs,← hv,he])
  refine ⟨hm,?_⟩
  funext i
  have h1 := hgs i
  rw [he,hm] at h1
  linarith [hgv i]

/-- Actual inverse map on the subset of stationary solutions whose initial roots
are labelled by the separated gaps. No claim that every actual Hill potential
belongs to this subset is made by this definition. -/
def HillS299Divisor := { d : (Fin m → ℝ) × (Fin m → ℝ) //
    d.1 ∈ hillS295Box c ∧ ∀ i, (d.2 i)^2 = -c.R.eval (d.1 i) }

def HillS299SeedRelation (d : HillS299Divisor c) (s : HillSAPStationarySolution m c.R) : Prop :=
  s.P 0=hillS294SeedP d.val.1 ∧ ∀ i, (s.G 0).eval (d.val.1 i)=2*d.val.2 i

noncomputable def hillS299Reconstruct (d : HillS299Divisor c) : HillSAPStationarySolution m c.R :=
  Classical.choose (ExistsUnique.exists (hill_s295_inverse_stationary_exists_unique c d.val.1 d.val.2 d.property.1 d.property.2))

theorem hill_s299_reconstruct_seed (d : HillS299Divisor c) :
    HillS299SeedRelation c d (hillS299Reconstruct c d) :=
  Classical.choose_spec (ExistsUnique.exists (hill_s295_inverse_stationary_exists_unique c d.val.1 d.val.2 d.property.1 d.property.2))

theorem hill_s299_reconstruct_unique (d : HillS299Divisor c) (s : HillSAPStationarySolution m c.R)
    (h : HillS299SeedRelation c d s) : s=hillS299Reconstruct c d := by
  have hs := hill_s299_reconstruct_seed c d
  apply hill_s295_stationary_solution_unique c s (hillS299Reconstruct c d) (h.1.trans hs.1.symm)
  exact hill_s295_seed_jet_unique d.val.1 (hill_s295_box_injective c d.property.1) _ _
    (s.degreeG 0) ((hillS299Reconstruct c d).degreeG 0)
    (hill_s295_stationary_G_top_zero c s 0) (hill_s295_stationary_G_top_zero c (hillS299Reconstruct c d) 0)
    (fun i => (h.2 i).trans (hs.2 i).symm)

theorem hill_s299_reconstructed_potential_injective :
    Function.Injective (fun d : HillS299Divisor c => (hillS299Reconstruct c d).q) := by
  intro d f h
  have hd := hill_s299_reconstruct_seed c d
  have hf := hill_s299_reconstruct_seed c f
  obtain ⟨h1,h2⟩ := hill_s299_potential_determines_seed c _ _ d.val.1 d.val.2 f.val.1 f.val.2
    d.property.1 f.property.1 hd.1 hf.1 hd.2 hf.2 h
  apply Subtype.ext
  exact Prod.ext h1 h2

/-- The range is described intrinsically by existence of a stationary solution
with one real divisor in each gap, rather than by membership in the image. -/
def HillS299SeededPotential := { q : ℝ → ℝ // ∃ s : HillSAPStationarySolution m c.R,
    s.q=q ∧ ∃ d : HillS299Divisor c, HillS299SeedRelation c d s }

noncomputable def hillS299PotentialMap (d : HillS299Divisor c) : HillS299SeededPotential c :=
  ⟨(hillS299Reconstruct c d).q,⟨hillS299Reconstruct c d,rfl,d,hill_s299_reconstruct_seed c d⟩⟩

theorem hill_s299_potential_map_bijective : Function.Bijective (hillS299PotentialMap c) := by
  constructor
  · intro d f h
    exact hill_s299_reconstructed_potential_injective c (congrArg Subtype.val h)
  · intro q
    obtain ⟨s,hq,d,hd⟩ := q.property
    refine ⟨d,Subtype.ext ?_⟩
    change (hillS299Reconstruct c d).q=q.val
    rw [← hill_s299_reconstruct_unique c d s hd,hq]

noncomputable def hillS299DivisorPotentialEquiv : HillS299Divisor c ≃ HillS299SeededPotential c :=
  Equiv.ofBijective (hillS299PotentialMap c) (hill_s299_potential_map_bijective c)

end S299PotentialPeriod

section S299AbelCoordinates
variable {m : ℕ} (c : HillS295Curve m)

theorem hill_s299_primitive_add (p q : ℝ[X]) (i : Fin m) (x : ℝ) :
    hillS297Primitive c (p+q) i x = hillS297Primitive c p i x + hillS297Primitive c q i x := by
  have he : hillS297Differential c (p+q) i = fun u => hillS297Differential c p i u + hillS297Differential c q i u := by
    funext u
    simp only [hillS297Differential,Polynomial.eval_add,add_div]
  unfold hillS297Primitive
  rw [he,intervalIntegral.integral_add ((hill_s297_differential_continuous c p i).intervalIntegrable 0 x)
    ((hill_s297_differential_continuous c q i).intervalIntegrable 0 x)]

theorem hill_s299_primitive_scale (a : ℝ) (p : ℝ[X]) (i : Fin m) (x : ℝ) :
    hillS297Primitive c (C a*p) i x = a*hillS297Primitive c p i x := by
  have he : hillS297Differential c (C a*p) i = fun u => a*hillS297Differential c p i u := by
    funext u
    simp only [hillS297Differential,Polynomial.eval_mul,Polynomial.eval_C,mul_div_assoc]
  unfold hillS297Primitive
  rw [he,intervalIntegral.integral_const_mul]

theorem hill_s299_primitive_zero_poly (i : Fin m) (x : ℝ) : hillS297Primitive c 0 i x=0 := by
  simp [hillS297Primitive,hillS297Differential]

theorem hill_s299_abel_add (p q : ℝ[X]) (θ : Fin m → ℝ) :
    hillS297Abel c (p+q) θ=hillS297Abel c p θ+hillS297Abel c q θ := by
  unfold hillS297Abel
  simp only [hill_s299_primitive_add,Finset.sum_add_distrib]

theorem hill_s299_abel_scale (a : ℝ) (p : ℝ[X]) (θ : Fin m → ℝ) :
    hillS297Abel c (C a*p) θ=a*hillS297Abel c p θ := by
  unfold hillS297Abel
  simp only [hill_s299_primitive_scale,Finset.mul_sum]

theorem hill_s299_abel_sum {ι : Type*} (s : Finset ι) (p : ι → ℝ[X]) (θ : Fin m → ℝ) :
    hillS297Abel c (∑ i ∈ s,p i) θ=∑ i ∈ s,hillS297Abel c (p i) θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hillS297Abel,hill_s299_primitive_zero_poly]
  | @insert i s hi ih => rw [Finset.sum_insert hi,hill_s299_abel_add,ih,Finset.sum_insert hi]

theorem hill_s299_primitive_sum {ι : Type*} (s : Finset ι) (p : ι → ℝ[X]) (i : Fin m) (x : ℝ) :
    hillS297Primitive c (∑ j ∈ s,p j) i x=∑ j ∈ s,hillS297Primitive c (p j) i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hill_s299_primitive_zero_poly]
  | @insert j s hj ih => rw [Finset.sum_insert hj,hill_s299_primitive_add,ih,Finset.sum_insert hj]

noncomputable def hillS299Nodes (m : ℕ) : Fin m → ℝ := fun j => (j.val : ℝ)

theorem hill_s299_nodes_injective (m : ℕ) : Function.Injective (hillS299Nodes m) := by
  intro i j h
  apply Fin.ext
  change (i.val : ℝ) = (j.val : ℝ) at h
  exact_mod_cast h

noncomputable def hillS299Basis (j : Fin m) : ℝ[X] :=
  C ((hillS294DivisorDenominator (hillS299Nodes m) j)⁻¹)*hillS297Cofactor (hillS299Nodes m) j

theorem hill_s299_basis_degree (j : Fin m) : (hillS299Basis j).natDegree ≤ m-1 := by
  unfold hillS299Basis
  exact (Polynomial.natDegree_C_mul_le _ _).trans (hill_s297_cofactor_degree _ _).le

theorem hill_s299_basis_eval (i j : Fin m) : (hillS299Basis i).eval (hillS299Nodes m j)=if i=j then 1 else 0 := by
  classical
  by_cases h : i=j
  · subst j
    have hd := hill_s294_divisor_denominator_ne (hillS299Nodes m) (hill_s299_nodes_injective m) i
    simp only [hillS299Basis,Polynomial.eval_mul,Polynomial.eval_C,hill_s297_cofactor_self]
    exact inv_mul_cancel₀ hd
  · simp [hillS299Basis,h,hill_s297_cofactor_other _ _ _ (Ne.symm h)]

theorem hill_s299_basis_expansion (p : ℝ[X]) (hm : 0 < m) (hp : p.natDegree ≤ m-1) :
    p = ∑ j : Fin m, C (p.eval (hillS299Nodes m j))*hillS299Basis j := by
  calc
    p = hillS297Interpolation (hillS299Nodes m) p :=
      (hill_s297_interpolation_exact (hillS299Nodes m) (hill_s299_nodes_injective m) p hm hp).symm
    _ = _ := by
      unfold hillS297Interpolation hillS299Basis
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_assoc,← Polynomial.C_mul,div_eq_mul_inv]

/-- Finite dimensional Abel coordinates in the fixed interpolation basis. -/
noncomputable def hillS299AbelCoordinates (θ : Fin m → ℝ) : Fin m → ℝ :=
  fun j => hillS297Abel c (hillS299Basis j) θ

theorem hill_s299_abel_basis_expansion (p : ℝ[X]) (hm : 0 < m) (hp : p.natDegree ≤ m-1) (θ : Fin m → ℝ) :
    hillS297Abel c p θ=∑ j, p.eval (hillS299Nodes m j)*hillS299AbelCoordinates c θ j := by
  calc
    hillS297Abel c p θ = hillS297Abel c (∑ j, C (p.eval (hillS299Nodes m j))*hillS299Basis j) θ :=
      congrArg (fun q => hillS297Abel c q θ) (hill_s299_basis_expansion p hm hp)
    _ = _ := by rw [hill_s299_abel_sum]; simp only [hill_s299_abel_scale,hillS299AbelCoordinates]

theorem hill_s299_abel_coordinates_injective : Function.Injective (hillS299AbelCoordinates c) := by
  intro θ η h
  by_cases hm : m=0
  · subst m
    funext i
    exact Fin.elim0 i
  · apply hill_s298_abel_injective c
    intro p hp
    rw [hill_s299_abel_basis_expansion c p (Nat.pos_of_ne_zero hm) hp,
      hill_s299_abel_basis_expansion c p (Nat.pos_of_ne_zero hm) hp,h]

theorem hill_s299_abel_coordinates_zero : hillS299AbelCoordinates c (fun _ => 0)=0 := by
  funext i
  exact by simp [hillS299AbelCoordinates,hillS297Abel,hill_s297_primitive_zero]

theorem hill_s299_abel_coordinates_continuous : Continuous (hillS299AbelCoordinates c) := by
  apply continuous_pi
  intro j
  unfold hillS299AbelCoordinates hillS297Abel
  exact continuous_finsetSum _ (fun i _ => (hill_s297_primitive_continuous c (hillS299Basis j) i).comp (continuous_apply i))

/-- A stronger real-kernel theorem than the integer-kernel theorem S298. -/
theorem hill_s299_cycle_real_kernel (k : Fin m → ℝ)
    (hk : ∀ p : ℝ[X], p.natDegree ≤ m-1 → ∑ i,k i*hillS297Cycle c p i=0) : k=0 := by
  classical
  by_contra hne
  have hex : ∃ i : Fin m,k i≠0 := by
    by_contra hn
    push Not at hn
    exact hne (funext hn)
  obtain ⟨i,hi⟩ := hex
  let ε : Fin m → ℝ := fun j => if k j<0 then -1 else 1
  have hε (j : Fin m) : ε j=1 ∨ ε j= -1 := by unfold ε; split <;> simp
  obtain ⟨p,hd,hp⟩ := hill_s298_sign_polynomial c ε hε
  have hs (j : Fin m) : 0<ε j*hillS297Cycle c p j := by
    have hh := hill_s298_signed_primitive_strictMono c p j (ε j) (hp j) (show (0:ℝ)<2*Real.pi by positivity)
    change ε j * hillS297Primitive c p j 0 < ε j * hillS297Primitive c p j (2*Real.pi) at hh
    rw [hill_s297_primitive_zero,mul_zero] at hh
    exact hh
  have hn (j : Fin m) : 0≤ k j*hillS297Cycle c p j := by
    have hh := hs j
    by_cases h : k j<0
    · simp only [ε,ite_eq_left h] at hh
      exact mul_nonneg_of_nonpos_of_nonpos h.le (by linarith)
    · simp only [ε,ite_eq_right h,one_mul] at hh
      exact mul_nonneg (le_of_not_gt h) hh.le
  have hpos : 0<k i*hillS297Cycle c p i := by
    have hh := hs i
    by_cases h : k i<0
    · simp only [ε,ite_eq_left h] at hh
      exact mul_pos_of_neg_of_neg h (by linarith)
    · simp only [ε,ite_eq_right h,one_mul] at hh
      exact mul_pos (lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hi)) hh
  have hle := Finset.single_le_sum (f:=fun j => k j*hillS297Cycle c p j) (fun j _ => hn j) (Finset.mem_univ i)
  rw [hk p hd] at hle
  linarith

theorem hill_s299_cycle_basis_expansion (p : ℝ[X]) (hm : 0 < m) (hp : p.natDegree ≤ m-1) (i : Fin m) :
    hillS297Cycle c p i=∑ j, p.eval (hillS299Nodes m j)*hillS297Cycle c (hillS299Basis j) i := by
  unfold hillS297Cycle
  calc
    hillS297Primitive c p i (2*Real.pi) = hillS297Primitive c (∑ j, C (p.eval (hillS299Nodes m j))*hillS299Basis j) i (2*Real.pi) :=
      congrArg (fun q => hillS297Primitive c q i (2*Real.pi)) (hill_s299_basis_expansion p hm hp)
    _ = _ := by rw [hill_s299_primitive_sum]; simp only [hill_s299_primitive_scale]

noncomputable def hillS299PeriodVector (k : Fin m → ℝ) : Fin m → ℝ :=
  fun j => ∑ i,k i*hillS297Cycle c (hillS299Basis j) i

theorem hill_s299_period_vector_real_injective : Function.Injective (hillS299PeriodVector c) := by
  intro k l h
  by_cases hm : m=0
  · subst m
    funext i
    exact Fin.elim0 i
  · have hz : (fun i => k i-l i) = 0 := by
      apply hill_s299_cycle_real_kernel c
      intro p hp
      calc
        (∑ i,(k i-l i)*hillS297Cycle c p i) =
          ∑ i,∑ j,p.eval (hillS299Nodes m j)*((k i-l i)*hillS297Cycle c (hillS299Basis j) i) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [hill_s299_cycle_basis_expansion c p (Nat.pos_of_ne_zero hm) hp i,Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
        _ = ∑ j,∑ i,p.eval (hillS299Nodes m j)*((k i-l i)*hillS297Cycle c (hillS299Basis j) i) := Finset.sum_comm
        _ = 0 := by
          apply Finset.sum_eq_zero
          intro j _
          rw [← Finset.mul_sum]
          have hh := congrFun h j
          change (∑ i,k i*hillS297Cycle c (hillS299Basis j) i) = ∑ i,l i*hillS297Cycle c (hillS299Basis j) i at hh
          simp only [sub_mul,Finset.sum_sub_distrib,hh,sub_self,mul_zero]
    funext i
    exact sub_eq_zero.mp (congrFun hz i)

/-- The real period matrix is a linear endomorphism of a finite dimensional space. -/
noncomputable def hillS299PeriodLinearMap : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun := hillS299PeriodVector c
  map_add' := by
    intro k l
    funext j
    simp [hillS299PeriodVector,add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intro a k
    funext j
    change (∑ i,(a*k i)*hillS297Cycle c (hillS299Basis j) i)=a*∑ i,k i*hillS297Cycle c (hillS299Basis j) i
    simp only [Finset.mul_sum,mul_assoc]

theorem hill_s299_period_matrix_bijective : Function.Bijective (hillS299PeriodVector c) := by
  have hi : Function.Injective (hillS299PeriodLinearMap c) := hill_s299_period_vector_real_injective c
  refine ⟨hi,?_⟩
  change Function.Surjective (hillS299PeriodLinearMap c)
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rfl)).mp hi

end S299AbelCoordinates

section S299GlobalAbel
variable {m : ℕ} (c : HillS295Curve m)

/-- Arbitrary constant Abel velocity, realized by the moving interpolation
cofactors. This extends the single KdV velocity in S297. -/
noncomputable def hillS299FieldOnMu (w μ : Fin m → ℝ) : Fin m → ℝ := fun i =>
  Real.sqrt ((c.S i).eval (μ i)) / hillS294DivisorDenominator μ i *
    ∑ j, w j*(hillS297Cofactor μ i).eval (hillS299Nodes m j)

noncomputable def hillS299Field (w θ : Fin m → ℝ) : Fin m → ℝ :=
  hillS299FieldOnMu c w (hillS295Mu c θ)

theorem hill_s299_cofactor_eval_smooth (i : Fin m) (z : ℝ) {n : WithTop ENat} :
    ContDiff ℝ n (fun μ : Fin m → ℝ => (hillS297Cofactor μ i).eval z) := by
  unfold hillS297Cofactor
  simp only [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  classical
  generalize Finset.univ.erase i = S
  induction S using Finset.induction_on with
  | empty => simpa using (contDiff_const : ContDiff ℝ n (fun _ : Fin m → ℝ => (1:ℝ)))
  | @insert j S hj ih =>
    simp only [Finset.prod_insert hj]
    exact (contDiff_const.sub (contDiff_apply ℝ (fun _ : Fin m => ℝ) j)).mul ih

theorem hill_s299_field_on_box_smooth (w : Fin m → ℝ) {μ : Fin m → ℝ}
    (hμ : μ ∈ hillS295Box c) {n : WithTop ENat} : ContDiffAt ℝ n (hillS299FieldOnMu c w) μ := by
  apply contDiffAt_pi.mpr
  intro i
  have hS : ContDiff ℝ n (fun z : Fin m → ℝ => (c.S i).eval (z i)) :=
    (hill_s295_polynomial_contDiff (c.S i)).comp (contDiff_apply ℝ (fun _ : Fin m => ℝ) i)
  have hs := hS.contDiffAt.sqrt (ne_of_gt (hill_s295_box_factor_pos c hμ i))
  have hd : ContDiffAt ℝ n (fun z : Fin m → ℝ => hillS294DivisorDenominator z i) μ :=
    (hill_s295_denominator_smooth i (n:=n)).contDiffAt
  have hsum : ContDiff ℝ n (fun z : Fin m → ℝ => ∑ j, w j*(hillS297Cofactor z i).eval (hillS299Nodes m j)) :=
    ContDiff.sum (fun j _ => contDiff_const.mul (hill_s299_cofactor_eval_smooth i (hillS299Nodes m j)))
  exact (hs.div hd (hill_s295_box_denominator c hμ i)).mul hsum.contDiffAt

theorem hill_s299_field_bounded (w : Fin m → ℝ) : ∃ M : ℝ≥0, ∀ θ, ‖hillS299Field c w θ‖ ≤ (M:ℝ) := by
  have hcont : ContinuousOn (fun μ => ‖hillS299FieldOnMu c w μ‖) (hillS295Box c) := by
    intro μ hμ
    exact ((hill_s299_field_on_box_smooth c w hμ (n:=1)).continuousAt.norm).continuousWithinAt
  obtain ⟨M,hM⟩ := ((hill_s295_box_compact c).image_of_continuousOn hcont).bddAbove
  refine ⟨⟨max M 0,le_max_right _ _⟩,?_⟩
  intro θ
  exact (hM ⟨hillS295Mu c θ,hill_s295_mu_box c θ,rfl⟩).trans (le_max_left _ _)

theorem hill_s299_field_box_lipschitz (w : Fin m → ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (hillS299FieldOnMu c w) (hillS295Box c) := by
  have hcont : ContinuousOn (fun μ => ‖fderiv ℝ (hillS299FieldOnMu c w) μ‖) (hillS295Box c) := by
    intro μ hμ
    have h := hill_s299_field_on_box_smooth c w hμ (n:=1)
    exact ((h.continuousAt_fderiv (by norm_num)).norm).continuousWithinAt
  obtain ⟨M,hM⟩ := ((hill_s295_box_compact c).image_of_continuousOn hcont).bddAbove
  let K : ℝ≥0 := ⟨max M 0,le_max_right _ _⟩
  refine ⟨K,?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hd := (hill_s295_box_convex c).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hill_s299_field_on_box_smooth c w hz (n:=1)).differentiableAt (by norm_num))
    (C:=(K:ℝ)) (fun z hz => (hM ⟨z,hz,rfl⟩).trans (le_max_left _ _)) hy hx
  simpa only [dist_eq_norm] using hd

theorem hill_s299_field_lipschitz (w : Fin m → ℝ) : ∃ K : ℝ≥0, LipschitzWith K (hillS299Field c w) := by
  obtain ⟨K,hK⟩ := hill_s299_field_box_lipschitz c w
  obtain ⟨M,hM⟩ := hill_s295_mu_lipschitz c
  refine ⟨K*M,LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  calc
    dist (hillS299Field c w x) (hillS299Field c w y) ≤ (K:ℝ)*dist (hillS295Mu c x) (hillS295Mu c y) :=
      hK.dist_le_mul (hillS295Mu c x) (hill_s295_mu_box c x) (hillS295Mu c y) (hill_s295_mu_box c y)
    _ ≤ (K:ℝ)*((M:ℝ)*dist x y) := mul_le_mul_of_nonneg_left (hM.dist_le_mul x y) K.coe_nonneg
    _ = ((K*M:ℝ≥0):ℝ)*dist x y := by push_cast; ring

theorem hill_s299_field_global_exists (w θ₀ : Fin m → ℝ) :
    ∃ θ : ℝ → Fin m → ℝ, θ 0=θ₀ ∧ ∀ t, HasDerivAt θ (hillS299Field c w (θ t)) t := by
  obtain ⟨K,hK⟩ := hill_s299_field_lipschitz c w
  obtain ⟨M,hM⟩ := hill_s299_field_bounded c w
  exact hill_s295_ode_global_exists _ K M hK hM θ₀

theorem hill_s299_interpolation_eval_sum (μ : Fin m → ℝ) (hμ : Function.Injective μ)
    (p : ℝ[X]) (hm : 0 < m) (hp : p.natDegree ≤ m-1) (z : ℝ) :
    (∑ i,p.eval (μ i)/hillS294DivisorDenominator μ i*(hillS297Cofactor μ i).eval z)=p.eval z := by
  have he := congrArg (fun P : ℝ[X] => P.eval z) (hill_s297_interpolation_exact μ hμ p hm hp)
  simpa only [hillS297Interpolation,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C] using he

theorem hill_s299_general_rate (w θ : Fin m → ℝ) (p : ℝ[X]) (hm : 0 < m) (hp : p.natDegree ≤ m-1) :
    (∑ i,hillS297Differential c p i (θ i)*hillS299Field c w θ i)=∑ j,w j*p.eval (hillS299Nodes m j) := by
  let μ := hillS295Mu c θ
  calc
    _ = ∑ i,∑ j,w j*(p.eval (μ i)/hillS294DivisorDenominator μ i*(hillS297Cofactor μ i).eval (hillS299Nodes m j)) := by
      apply Finset.sum_congr rfl
      intro i _
      have hs := hill_s297_weight_ne c i (θ i)
      have he : hillS297Differential c p i (θ i)*hillS299Field c w θ i =
          (p.eval (μ i)/hillS294DivisorDenominator μ i)*(∑ j,w j*(hillS297Cofactor μ i).eval (hillS299Nodes m j)) := by
        change (p.eval (μ i)/hillS297Weight c i (θ i))*(hillS297Weight c i (θ i)/hillS294DivisorDenominator μ i * _) = _
        dsimp only [μ]
        field_simp [hs,hill_s295_mu_denominator c θ i]
      rw [he,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ j,∑ i,w j*(p.eval (μ i)/hillS294DivisorDenominator μ i*(hillS297Cofactor μ i).eval (hillS299Nodes m j)) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.mul_sum,hill_s299_interpolation_eval_sum μ (hill_s295_mu_injective c θ) p hm hp]

theorem hill_s299_general_abel_derivative (w : Fin m → ℝ) (p : ℝ[X]) (hm : 0 < m) (hp : p.natDegree ≤ m-1)
    (θ : ℝ → Fin m → ℝ) (hθ : ∀ t, HasDerivAt θ (hillS299Field c w (θ t)) t) (t : ℝ) :
    HasDerivAt (fun x => hillS297Abel c p (θ x)) (∑ j,w j*p.eval (hillS299Nodes m j)) t := by
  have h : HasDerivAt (fun x => hillS297Abel c p (θ x))
      (∑ i,hillS297Differential c p i (θ t i)*hillS299Field c w (θ t) i) t := by
    unfold hillS297Abel
    apply HasDerivAt.fun_sum
    intro i _
    exact (hill_s297_primitive_derivative c p i (θ t i)).comp t ((hasDerivAt_pi.mp (hθ t)) i)
  rwa [hill_s299_general_rate c w (θ t) p hm hp] at h

theorem hill_s299_general_abel_linear (w : Fin m → ℝ) (p : ℝ[X]) (hm : 0 < m) (hp : p.natDegree ≤ m-1)
    (θ : ℝ → Fin m → ℝ) (hθ : ∀ t, HasDerivAt θ (hillS299Field c w (θ t)) t) (t : ℝ) :
    hillS297Abel c p (θ t)=hillS297Abel c p (θ 0)+(∑ j,w j*p.eval (hillS299Nodes m j))*t := by
  let a := ∑ j,w j*p.eval (hillS299Nodes m j)
  let f : ℝ → ℝ := fun x => hillS297Abel c p (θ x)-a*x
  have hd (x : ℝ) : HasDerivAt f 0 x := by
    have hh := (hill_s299_general_abel_derivative c w p hm hp θ hθ x).sub ((hasDerivAt_id x).const_mul a)
    apply hh.congr_deriv
    change a-a*1=0
    ring
  have he := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) t 0
  change hillS297Abel c p (θ t)-a*t=hillS297Abel c p (θ 0)-a*0 at he
  dsimp only [a] at he
  linarith

/-- Global surjectivity by integrating a bounded Lipschitz field whose Abel
velocity is the prescribed target. No inverse-function theorem assumption. -/
theorem hill_s299_abel_coordinates_surjective : Function.Surjective (hillS299AbelCoordinates c) := by
  classical
  intro w
  by_cases hm : m=0
  · subst m
    exact ⟨fun i => Fin.elim0 i,funext (fun i => Fin.elim0 i)⟩
  · obtain ⟨θ,h0,hθ⟩ := hill_s299_field_global_exists c w (fun _ => 0)
    refine ⟨θ 1,?_⟩
    funext j
    have he := hill_s299_general_abel_linear c w (hillS299Basis j) (Nat.pos_of_ne_zero hm)
      (hill_s299_basis_degree j) θ hθ 1
    rw [h0] at he
    have hz : hillS297Abel c (hillS299Basis j) (fun _ => 0)=0 := by
      simp [hillS297Abel,hill_s297_primitive_zero]
    rw [hz,zero_add,mul_one] at he
    change hillS297Abel c (hillS299Basis j) (θ 1)=w j
    rw [he]
    simp only [hill_s299_basis_eval]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · simp

theorem hill_s299_abel_coordinates_bijective : Function.Bijective (hillS299AbelCoordinates c) :=
  ⟨hill_s299_abel_coordinates_injective c,hill_s299_abel_coordinates_surjective c⟩

noncomputable def hillS299AbelEquiv : (Fin m → ℝ) ≃ (Fin m → ℝ) :=
  Equiv.ofBijective (hillS299AbelCoordinates c) (hill_s299_abel_coordinates_bijective c)

theorem hill_s299_abel_coordinates_winding (θ : Fin m → ℝ) (k : Fin m → ℤ) :
    hillS299AbelCoordinates c (fun i => θ i+(k i:ℝ)*(2*Real.pi)) =
      hillS299AbelCoordinates c θ+hillS299PeriodVector c (fun i => (k i:ℝ)) := by
  funext j
  exact hill_s297_abel_winding c (hillS299Basis j) θ k

theorem hill_s299_abel_congruence_iff (θ η : Fin m → ℝ) :
    (∃ k : Fin m → ℤ, η=(fun i => θ i+(k i:ℝ)*(2*Real.pi))) ↔
    (∃ k : Fin m → ℤ, hillS299AbelCoordinates c η =
      hillS299AbelCoordinates c θ+hillS299PeriodVector c (fun i => (k i:ℝ))) := by
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨k,hill_s299_abel_coordinates_winding c θ k⟩
  · rintro ⟨k,hk⟩
    refine ⟨k,hill_s299_abel_coordinates_injective c ?_⟩
    rw [hk,hill_s299_abel_coordinates_winding]

end S299GlobalAbel

section S299IntrinsicPotential
variable {m : ℕ} (c : HillS295Curve m)

/-- The lifted divisor is precisely an angular class modulo integer turns. -/
theorem hill_s299_divisor_winding (θ η : Fin m → ℝ)
    (hμ : hillS295Mu c θ=hillS295Mu c η) (hν : hillS295Nu c θ=hillS295Nu c η) :
    ∃ k : Fin m → ℤ, ∀ i, θ i=η i+(k i:ℝ)*(2*Real.pi) := by
  classical
  have he (i : Fin m) : ∃ k : ℤ, θ i=η i+(k:ℝ)*(2*Real.pi) := by
    have hr : (c.b i-c.a i)/2 ≠ 0 := ne_of_gt (by linarith [c.width i])
    have hm := congrFun hμ i
    change (c.a i+c.b i)/2+(c.b i-c.a i)/2*Real.cos (θ i)=
      (c.a i+c.b i)/2+(c.b i-c.a i)/2*Real.cos (η i) at hm
    have hc : Real.cos (θ i)=Real.cos (η i) := mul_left_cancel₀ hr (add_left_cancel hm)
    have hn := congrFun hν i
    change (c.b i-c.a i)/2*Real.sin (θ i)*Real.sqrt ((c.S i).eval (hillS295Mu c θ i))=
      (c.b i-c.a i)/2*Real.sin (η i)*Real.sqrt ((c.S i).eval (hillS295Mu c η i)) at hn
    rw [hμ] at hn
    have hs : Real.sin (θ i)=Real.sin (η i) := mul_left_cancel₀ hr
      (mul_right_cancel₀ (ne_of_gt (Real.sqrt_pos.2 (hill_s295_box_factor_pos c (hill_s295_mu_box c η) i))) hn)
    have hcos : Real.cos (θ i-η i)=1 := by
      rw [Real.cos_sub,hc,hs]
      nlinarith only [Real.sin_sq_add_cos_sq (η i)]
    obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff (θ i-η i)).mp hcos
    exact ⟨k,by linarith⟩
  choose k hk using he
  exact ⟨k,hk⟩

theorem hill_s299_flow_potential_period_iff (θ₀ : Fin m → ℝ) (L : ℝ) :
    Function.Periodic (hillS295Potential c (hillS295Flow c θ₀)) L ↔ HillS298Period c L := by
  let θ := hillS295Flow c θ₀
  have hθ := hill_s295_flow_ode c θ₀
  have h0 := hill_s295_flow_initial c θ₀
  let s := hillS295StationarySolution c θ hθ
  constructor
  · intro hq
    have hper : Function.Periodic s.q L := hq
    obtain ⟨hp,hg⟩ := (hill_s299_potential_period_return c s L).mp hper
    have hm : hillS295Mu c (θ L)=hillS295Mu c (θ 0) :=
      hill_s299_seedP_injective c _ _ (hill_s295_mu_box c _) (hill_s295_mu_box c _) hp
    have hn : hillS295Nu c (θ L)=hillS295Nu c (θ 0) := by
      funext i
      have h1 := hill_s295_G_at_divisor c θ hθ L i
      have h2 := hill_s295_G_at_divisor c θ hθ 0 i
      change hillS295G c θ L=hillS295G c θ 0 at hg
      rw [hg,hm] at h1
      linarith
    obtain ⟨k,hk⟩ := hill_s299_divisor_winding c (θ L) (θ 0) hm hn
    apply (hill_s298_period_all_genus c θ₀ L).mp
    refine ⟨k,?_⟩
    intro i
    simpa only [θ,h0] using hk i
  · intro h
    obtain ⟨k,hk⟩ := (hill_s298_period_all_genus c θ₀ L).mpr h
    have hw := hill_s295_winding_global c θ hθ L k (by simpa only [θ,h0] using hk)
    exact hill_s295_potential_periodic c θ (hill_s295_P_periodic c θ (hill_s295_mu_periodic c θ L k hw))

theorem hill_s299_reconstruct_period_iff (d : HillS299Divisor c) (L : ℝ) :
    Function.Periodic (hillS299Reconstruct c d).q L ↔ HillS298Period c L := by
  obtain ⟨θ₀,hμ,hν⟩ := hill_s295_seed_angles c d.val.1 d.val.2 d.property.1 d.property.2
  let θ := hillS295Flow c θ₀
  have hθ := hill_s295_flow_ode c θ₀
  have h0 := hill_s295_flow_initial c θ₀
  let s := hillS295StationarySolution c θ hθ
  have hseed : HillS299SeedRelation c d s := by
    constructor
    · change hillS294SeedP (hillS295Mu c (θ 0))=hillS294SeedP d.val.1
      rw [show θ 0=θ₀ from h0,hμ]
    · intro i
      change (hillS295G c θ 0).eval (d.val.1 i)=2*d.val.2 i
      have hh := hill_s295_G_at_divisor c θ hθ 0 i
      rw [show θ 0=θ₀ from h0,hμ,hν] at hh
      exact hh
  rw [← hill_s299_reconstruct_unique c d s hseed]
  exact hill_s299_flow_potential_period_iff c θ₀ L

end S299IntrinsicPotential

section S299Classification
variable {m : ℕ} (e : ℝ) (a b : Fin m → ℝ)
variable (hbottom : ∀ i, e<a i) (hwidth : ∀ i, a i<b i)
variable (hsep : ∀ i j, i≠j → b i<a j ∨ b j<a i)
include hbottom hwidth hsep

/-- Unified inverse classification at fixed ordered spectral curve. Unlike S298,
periodicity of q alone is equivalent to the intrinsic period condition. The
forward classification of all actual admissible potentials still requires
proving their reduced Dirichlet roots occupy the specified gaps one by one. -/
theorem hill_s299_fixed_curve_classification
    (d : HillS299Divisor (hillS295OrderedCurve e a b hbottom hwidth hsep))
    {L : ℝ} (hL : 0 < L) :
    let c := hillS295OrderedCurve e a b hbottom hwidth hsep
    let s := hillS299Reconstruct c d
    (Function.Periodic s.q L ↔ HillS298Period c L) ∧
    (∀ v : HillSAPStationarySolution m c.R, v.q=s.q → v=s) ∧
    (HillS298Period c L → ∃ hc : Continuous s.q, ∃ hp : Function.Periodic s.q L,
      hillRealSpectrum hc={E : ℝ | e≤E ∧ ∀ i, ¬(a i<E ∧ E<b i)} ∧
      (HillSAPCanonicalPure hL hc hp ↔ e≤0 ∧ ∀ i,b i≤0)) := by
  dsimp only
  let c := hillS295OrderedCurve e a b hbottom hwidth hsep
  let s := hillS299Reconstruct c d
  have hper := hill_s299_reconstruct_period_iff c d L
  refine ⟨hper,fun v hq => hill_s299_stationary_potential_injective c v s hq,?_⟩
  intro h
  have hp : Function.Periodic s.q L := hper.mpr h
  have hP := hill_s299_potential_period_P c s L hp
  have hc : Continuous s.q := continuous_iff_continuousAt.mpr (fun t => (s.qjet t).continuousAt)
  exact ⟨hc,hp,hill_s296_ordered_spectrum e a b hbottom hwidth hsep s hL hc hp hP,
    hill_s296_ordered_admissibility e a b hbottom hwidth hsep s hL hc hp hP⟩

end S299Classification
end SAP

#print axioms SAP.hill_s299_jet_coeff_eq
#print axioms SAP.hill_s299_difference_degree
#print axioms SAP.hill_s299_spectral_coeff_step
#print axioms SAP.hill_s299_stationary_P_of_potential
#print axioms SAP.hill_s299_stationary_potential_injective
#print axioms SAP.hill_s299_potential_period_P
#print axioms SAP.hill_s299_potential_period_return
#print axioms SAP.hill_s299_potential_period_all_jets
#print axioms SAP.hill_s299_seedP_injective
#print axioms SAP.hill_s299_potential_determines_seed
#print axioms SAP.hill_s299_reconstruct_seed
#print axioms SAP.hill_s299_reconstruct_unique
#print axioms SAP.hill_s299_reconstructed_potential_injective
#print axioms SAP.hill_s299_potential_map_bijective
#print axioms SAP.hill_s299_primitive_add
#print axioms SAP.hill_s299_primitive_scale
#print axioms SAP.hill_s299_primitive_zero_poly
#print axioms SAP.hill_s299_abel_add
#print axioms SAP.hill_s299_abel_scale
#print axioms SAP.hill_s299_abel_sum
#print axioms SAP.hill_s299_primitive_sum
#print axioms SAP.hill_s299_nodes_injective
#print axioms SAP.hill_s299_basis_degree
#print axioms SAP.hill_s299_basis_eval
#print axioms SAP.hill_s299_basis_expansion
#print axioms SAP.hill_s299_abel_basis_expansion
#print axioms SAP.hill_s299_abel_coordinates_injective
#print axioms SAP.hill_s299_abel_coordinates_zero
#print axioms SAP.hill_s299_abel_coordinates_continuous
#print axioms SAP.hill_s299_cycle_real_kernel
#print axioms SAP.hill_s299_cycle_basis_expansion
#print axioms SAP.hill_s299_period_vector_real_injective
#print axioms SAP.hill_s299_period_matrix_bijective
#print axioms SAP.hill_s299_cofactor_eval_smooth
#print axioms SAP.hill_s299_field_on_box_smooth
#print axioms SAP.hill_s299_field_bounded
#print axioms SAP.hill_s299_field_box_lipschitz
#print axioms SAP.hill_s299_field_lipschitz
#print axioms SAP.hill_s299_field_global_exists
#print axioms SAP.hill_s299_interpolation_eval_sum
#print axioms SAP.hill_s299_general_rate
#print axioms SAP.hill_s299_general_abel_derivative
#print axioms SAP.hill_s299_general_abel_linear
#print axioms SAP.hill_s299_abel_coordinates_surjective
#print axioms SAP.hill_s299_abel_coordinates_bijective
#print axioms SAP.hill_s299_abel_coordinates_winding
#print axioms SAP.hill_s299_abel_congruence_iff
#print axioms SAP.hill_s299_divisor_winding
#print axioms SAP.hill_s299_flow_potential_period_iff
#print axioms SAP.hill_s299_reconstruct_period_iff
#print axioms SAP.hill_s299_fixed_curve_classification

namespace SAP
open Polynomial

/-! S300: direct reconstruction, potential-only periods, Abel homeomorphism,
and a classification by the actual simple spectral edges. The direct root
placement is derived from the conserved form and the positive Gram form at
simple edges; it is not included in the data as an additional assumption.
This package extends the still CI-unconfirmed S299 source. -/

section S300DirectRoots
variable {m : ℕ} {R : ℝ[X]} (s : HillSAPStationarySolution m R)
variable {L : ℝ} (hL : 0 < L) (hc : Continuous s.q)
variable (hq : Function.Periodic s.q L) (hP : Function.Periodic s.P L)

noncomputable def hillS300B (E : ℝ) : ℝ := (hillEnergyFrame s.q L hL hc hq E).z L
noncomputable def hillS300T (E : ℝ) : ℝ :=
  hillTraceCoefficient (hillEnergyFrame s.q L hL hc hq E)
    (hillEnergyFrame s.q L hL hc hq E) L

include hP in
/-- The discriminant identity uses the actual monodromy entry, not a
prescribed auxiliary entire factor. -/
theorem hill_s300_actual_discriminant (E : ℝ) :
    ((hillEnergyTrace s.q L hL hc hq E)^2-4)*((s.P 0).eval E)^2 =
      -4*R.eval E*(hillS300B s hL hc hq E)^2 := by
  let F := hillEnergyFrame s.q L hL hc hq E
  obtain ⟨_,h2,h3⟩ := hill_s296_frame_form_intertwines s F hq hP
  have hh := hill_s296_discriminant_W _ _ _ _ _ _ _ (hill_frame_det F L) h2 h3
  rw [hill_s295_form_determinant s E 0] at hh
  exact hh

theorem hill_s300_B_derivative (E : ℝ) :
    ∃ v : ℝ, HasDerivAt (hillS300B s hL hc hq) v E := by
  let f : ℂ → ℂ := fun z => (hillComplexEnergyFrame s.q L hL hc hq z).z L
  have hd : DifferentiableAt ℂ f (E:ℂ) :=
    ((hill_complex_frame_entire hL hc hq L).2.2.1 (E:ℂ)).differentiableAt
  have hr := hd.hasDerivAt.real_of_complex
  have he : (fun x : ℝ => (f (x:ℂ)).re) = hillS300B s hL hc hq := by
    funext x
    change ((hillComplexEnergyFrame s.q L hL hc hq (x:ℂ)).z L).re = _
    rw [(hill_complex_energy_frame_real_restriction hL hc hq x L).2.2.1,
      Complex.ofReal_re]
    rfl
  rw [he] at hr
  exact ⟨_,hr⟩

theorem hill_s300_B_continuous : Continuous (hillS300B s hL hc hq) := by
  apply continuous_iff_continuousAt.mpr
  intro E
  obtain ⟨v,hv⟩ := hill_s300_B_derivative s hL hc hq E
  exact hv.continuousAt

include hP in
/-- At a simple zero of R, the actual trace has square exactly four. -/
theorem hill_s300_simple_trace_edge (E : ℝ) (hz : R.eval E = 0)
    (hs : R.derivative.eval E ≠ 0) : (hillEnergyTrace s.q L hL hc hq E)^2 = 4 := by
  have hle := hill_s296_zero_curve_band s hL hc hq hP hz hs
  apply le_antisymm hle
  by_contra! hn
  have hnear : ∀ᶠ x in 𝓝 E, (hillEnergyTrace s.q L hL hc hq x)^2 < 4 :=
    ((hill_energy_trace_continuous hL hc hq).pow 2).continuousAt (Iio_mem_nhds hn)
  have hm : IsLocalMin (fun x : ℝ => R.eval x) E := by
    change ∀ᶠ x in 𝓝 E, R.eval E ≤ R.eval x
    rw [hz]
    filter_upwards [hnear] with x hx
    apply le_of_not_gt
    intro hnR
    have hbad := hill_s296_negative_curve_gap s hL hc hq hP hnR
    linarith
  apply hs
  rw [← (R.hasDerivAt E).deriv]
  exact hm.deriv_eq_zero

include hP in
/-- A simple root of R cannot have scalar monodromy. -/
theorem hill_s300_simple_not_scalar (E : ℝ) (hz : R.eval E = 0)
    (hs : R.derivative.eval E ≠ 0) (a : ℝ) (ha : a^2=1)
    (hy : (hillEnergyFrame s.q L hL hc hq E).y L=a)
    (hb : (hillEnergyFrame s.q L hL hc hq E).z L=0)
    (hp : (hillEnergyFrame s.q L hL hc hq E).p L=0)
    (hr : (hillEnergyFrame s.q L hL hc hq E).r L=a) : False := by
  have hpun := hill_scalar_edge_punctured_elliptic hL hc hq ha hy hb hp hr
  have hnear := eventually_nhdsWithin_iff.mp hpun
  have hm : IsLocalMin (fun x : ℝ => R.eval x) E := by
    change ∀ᶠ x in 𝓝 E, R.eval E ≤ R.eval x
    rw [hz]
    filter_upwards [hnear] with x hx
    by_cases he : x=E
    · simp [he,hz]
    · apply le_of_not_gt
      intro hnR
      have hbnd := hx (show x ∈ ({E}:Set ℝ)ᶜ from he)
      have hbad := hill_s296_negative_curve_gap s hL hc hq hP hnR
      linarith
  apply hs
  rw [← (R.hasDerivAt E).deriv]
  exact hm.deriv_eq_zero

include hP in
theorem hill_s300_simple_B_ne (E : ℝ) (hz : R.eval E = 0)
    (hs : R.derivative.eval E ≠ 0) (hw : (s.P 0).eval E ≠ 0) :
    hillS300B s hL hc hq E ≠ 0 := by
  intro hB
  let F := hillEnergyFrame s.q L hL hc hq E
  have hb : F.z L=0 := hB
  obtain ⟨_,h2,h3⟩ := hill_s296_frame_form_intertwines s F hq hP
  have hW : hillS295FormW s E 0 ≠ 0 := hw
  rw [hb,mul_zero,zero_add] at h2
  rw [hb,mul_zero,sub_zero] at h3
  have hp : F.p L=0 := (mul_eq_zero.mp h2).resolve_left hW
  have he : F.y L=F.r L := sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left hW)
  have hd := hill_frame_det F L
  rw [hb,zero_mul,sub_zero,← he] at hd
  have ha : (F.y L)^2=1 := by nlinarith
  exact hill_s300_simple_not_scalar s hL hc hq hP E hz hs (F.y L) ha rfl hb hp he.symm

include hP in
theorem hill_s300_gap_B_ne (E : ℝ) (hR : R.eval E < 0)
    (hw : (s.P 0).eval E ≠ 0) : hillS300B s hL hc hq E ≠ 0 := by
  intro hb
  have h := hill_s300_actual_discriminant s hL hc hq hP E
  rw [hb,zero_pow (by decide : 2≠0),mul_zero] at h
  have ht := hill_s296_negative_curve_gap s hL hc hq hP hR
  have hpos := mul_pos (sub_pos.mpr ht) (sq_pos_of_ne_zero hw)
  linarith

/-- The Gram form determines the sign of the trace derivative at a simple
edge whose Dirichlet entry is nonzero. -/
theorem hill_s300_gram_trace_sign (E : ℝ)
    (he : (hillEnergyTrace s.q L hL hc hq E)^2=4)
    (hb : hillS300B s hL hc hq E ≠ 0) :
    hillS300B s hL hc hq E * hillS300T s hL hc hq E < 0 := by
  let F := hillEnergyFrame s.q L hL hc hq E
  change (F.y L+F.r L)^2=4 at he
  have hdet := hill_frame_det F L
  have hedge : (F.y L-F.r L)^2+4*F.z L*F.p L=0 := by
    linear_combination he-4*hdet
  have hg := hill_gram_quadratic_pos F hL (F.z L) (-(F.y L-F.r L)/2) (Or.inl hb)
  change F.z L * hillTraceCoefficient F F L < 0
  rw [hill_trace_coefficient_diagonal]
  have hh : F.z L*((F.y L-F.r L)*hillGramY F L-F.z L*hillGramX F L+
      F.p L*hillGramZ F L) =
      -( (F.z L)^2*hillGramX F L+2*F.z L*(-(F.y L-F.r L)/2)*hillGramY F L+
      (-(F.y L-F.r L)/2)^2*hillGramZ F L) := by
    linear_combination (hillGramZ F L/4)*hedge
  rw [hh]
  exact neg_neg_of_pos hg

include hP in
/-- Differentiate the exact identity at a simple spectral endpoint. -/
theorem hill_s300_edge_derivative_identity (E : ℝ) (hz : R.eval E=0)
    (hs : R.derivative.eval E≠0) :
    2*hillEnergyTrace s.q L hL hc hq E*hillS300T s hL hc hq E*((s.P 0).eval E)^2 =
      -4*R.derivative.eval E*(hillS300B s hL hc hq E)^2 := by
  let D := hillEnergyTrace s.q L hL hc hq
  let B := hillS300B s hL hc hq
  let T := hillS300T s hL hc hq
  let P := s.P 0
  have hE : D E^2=4 := hill_s300_simple_trace_edge s hL hc hq hP E hz hs
  have hd : HasDerivAt D (T E) E := hill_energy_trace_hasDerivAt s.q L hL hc hq E
  obtain ⟨v,hv⟩ := hill_s300_B_derivative s hL hc hq E
  have hv' : HasDerivAt B v E := hv
  have hl : HasDerivAt (fun x => (D x^2-4)*(P.eval x)^2)
      (2*D E*T E*(P.eval E)^2) E := by
    apply (((hd.pow 2).sub_const 4).mul ((P.hasDerivAt E).pow 2)).congr_deriv
    simp only [Pi.pow_apply]
    rw [hE]
    ring
  have hr : HasDerivAt (fun x => -4*R.eval x*(B x)^2)
      (-4*R.derivative.eval E*(B E)^2) E := by
    apply (((R.hasDerivAt E).const_mul (-4)).mul (hv'.pow 2)).congr_deriv
    simp only [Pi.pow_apply]
    rw [hz]
    ring
  have heq : (fun x => (D x^2-4)*(P.eval x)^2) =
      (fun x => -4*R.eval x*(B x)^2) := by
    funext x
    exact hill_s300_actual_discriminant s hL hc hq hP x
  rw [heq] at hl
  exact hl.unique hr

include hP in
theorem hill_s300_simple_edge_sign (E : ℝ) (hz : R.eval E=0)
    (hs : R.derivative.eval E≠0) (hw : (s.P 0).eval E≠0) :
    (R.derivative.eval E < 0 → hillEnergyTrace s.q L hL hc hq E*hillS300B s hL hc hq E < 0) ∧
    (0 < R.derivative.eval E → 0 < hillEnergyTrace s.q L hL hc hq E*hillS300B s hL hc hq E) := by
  let D := hillEnergyTrace s.q L hL hc hq E
  let B := hillS300B s hL hc hq E
  let T := hillS300T s hL hc hq E
  let r := R.derivative.eval E
  let W := (s.P 0).eval E
  have hb : B≠0 := hill_s300_simple_B_ne s hL hc hq hP E hz hs hw
  have hbt : B*T < 0 := hill_s300_gram_trace_sign s hL hc hq E
    (hill_s300_simple_trace_edge s hL hc hq hP E hz hs) hb
  have ht : T≠0 := by intro he; rw [he,mul_zero] at hbt; linarith
  have hidentity : 2*(D*T)*W^2 = -4*r*B^2 := by
    have hh := hill_s300_edge_derivative_identity s hL hc hq hP E hz hs
    change 2*D*T*W^2 = -4*r*B^2 at hh
    linear_combination hh
  change (r < 0 → D*B < 0) ∧ (0 < r → 0 < D*B)
  constructor
  · intro hneg
    have hright : 0 < -4*r*B^2 := mul_pos (by linarith) (sq_pos_of_ne_zero hb)
    have hdt : 0 < D*T := by
      by_contra! hn
      have hleft := mul_nonpos_of_nonpos_of_nonneg (show 2*(D*T)≤0 by linarith) (sq_nonneg W)
      linarith
    have hprod : (D*B)*T^2 < 0 := by
      rw [show (D*B)*T^2=(D*T)*(B*T) by ring]
      exact mul_neg_of_pos_of_neg hdt hbt
    by_contra! hn
    exact (not_lt_of_ge (mul_nonneg hn (sq_nonneg T))) hprod
  · intro hpos
    have hright : -4*r*B^2 < 0 := mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_ne_zero hb)
    have hdt : D*T < 0 := by
      by_contra! hn
      have hleft := mul_nonneg (show 0≤2*(D*T) by linarith) (sq_nonneg W)
      linarith
    have hprod : 0 < (D*B)*T^2 := by
      rw [show (D*B)*T^2=(D*T)*(B*T) by ring]
      exact mul_pos_of_neg_of_neg hdt hbt
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg T))) hprod

include hP in
/-- Simple endpoints of the polynomial are precisely the nonscalar edges of
its actual periodic Hill realization. This is not a definition of spectrum. -/
theorem hill_s300_simple_edge_iff_root (hs : ∀ E : ℝ, R.eval E=0 → R.derivative.eval E≠0) (E : ℝ) :
    HillSimpleEdge hL hc hq E ↔ R.eval E=0 := by
  constructor
  · intro he
    have hb := (hill_s296_trace_band_iff s hL hc hq hP hs E).mp he.1.le
    by_contra hn
    have hpos : 0 < R.eval E := lt_of_le_of_ne hb (Ne.symm hn)
    have hnear : ∀ᶠ x in 𝓝 E, 0 < R.eval x := R.continuousAt (Ioi_mem_nhds hpos)
    have hnear' : ∀ᶠ x in 𝓝 E, (hillEnergyTrace s.q L hL hc hq x)^2≤4 := by
      filter_upwards [hnear] with x hx
      exact (hill_s296_trace_band_iff s hL hc hq hP hs x).mpr hx.le
    have hd := hill_interior_edge_derivative_zero
      (hill_energy_trace_hasDerivAt s.q L hL hc hq E) he.1 hnear'
    exact (hill_energy_jordan_derivative_ne hL hc hq he.1 he.2)
      ((hill_energy_trace_hasDerivAt s.q L hL hc hq E).deriv.trans hd)
  · intro hz
    have he := hill_s300_simple_trace_edge s hL hc hq hP E hz (hs E hz)
    refine ⟨he,?_⟩
    by_contra hn
    push Not at hn
    let F := hillEnergyFrame s.q L hL hc hq E
    have hb : F.z L=0 := hn.1
    have hp : F.p L=0 := hn.2
    have hd := hill_frame_det F L
    rw [hb,hp,mul_zero,sub_zero] at hd
    change (F.y L+F.r L)^2=4 at he
    have hy : F.y L=F.r L := by nlinarith [sq_nonneg (F.y L-F.r L)]
    have ha : (F.y L)^2=1 := by rw [← hy] at hd; nlinarith
    exact hill_s300_simple_not_scalar s hL hc hq hP E hz (hs E hz) (F.y L) ha rfl hb hp hy.symm

end S300DirectRoots

section S300RootPlacement
variable {m : ℕ} (c : HillS295Curve m) (s : HillSAPStationarySolution m c.R)
variable {L : ℝ} (hL : 0 < L) (hc : Continuous s.q) (hq : Function.Periodic s.q L)
variable (hP : Function.Periodic s.P L)

include hP in
theorem hill_s300_gap_trace_nonzero (i : Fin m) (E : ℝ) (hE : E∈Icc (c.a i) (c.b i)) :
    hillEnergyTrace s.q L hL hc hq E≠0 := by
  have ht : 4 ≤ (hillEnergyTrace s.q L hL hc hq E)^2 := by
    by_cases ha : E=c.a i
    · subst E
      exact (hill_s300_simple_trace_edge s hL hc hq hP _ (hill_s295_gap_left_root c i)
        (hill_s295_gap_left_simple c i).ne).ge
    by_cases hb : E=c.b i
    · subst E
      exact (hill_s300_simple_trace_edge s hL hc hq hP _ (hill_s295_gap_right_root c i)
        (hill_s295_gap_right_simple c i).ne').ge
    have hm : E∈Ioo (c.a i) (c.b i) :=
      ⟨lt_of_le_of_ne hE.1 (Ne.symm ha),lt_of_le_of_ne hE.2 hb⟩
    exact (hill_s296_negative_curve_gap s hL hc hq hP (hill_s295_gap_curve_strict c i hm)).le
  intro hzero
  rw [hzero] at ht
  norm_num at ht

include hP in
theorem hill_s300_gap_entry_nonzero (i : Fin m) (E : ℝ) (hE : E∈Icc (c.a i) (c.b i))
    (hw : (s.P 0).eval E≠0) : hillS300B s hL hc hq E≠0 := by
  by_cases ha : E=c.a i
  · subst E
    exact hill_s300_simple_B_ne s hL hc hq hP _ (hill_s295_gap_left_root c i)
      (hill_s295_gap_left_simple c i).ne hw
  by_cases hb : E=c.b i
  · subst E
    exact hill_s300_simple_B_ne s hL hc hq hP _ (hill_s295_gap_right_root c i)
      (hill_s295_gap_right_simple c i).ne' hw
  have hm : E∈Ioo (c.a i) (c.b i) :=
    ⟨lt_of_le_of_ne hE.1 (Ne.symm ha),lt_of_le_of_ne hE.2 hb⟩
  exact hill_s300_gap_B_ne s hL hc hq hP E (hill_s295_gap_curve_strict c i hm) hw

include hL hc hq hP in
/-- One actual stationary Dirichlet root in EVERY closed gap. Neither the
interlacing conclusion nor the existence of a labelled divisor is assumed. -/
theorem hill_s300_gap_has_root (i : Fin m) :
    ∃ E : ℝ, E∈Icc (c.a i) (c.b i) ∧ (s.P 0).eval E=0 := by
  by_contra hn
  have hw (E : ℝ) (hE : E∈Icc (c.a i) (c.b i)) : (s.P 0).eval E≠0 :=
    fun hz => hn ⟨E,hE,hz⟩
  let f : ℝ → ℝ := fun E => hillEnergyTrace s.q L hL hc hq E*hillS300B s hL hc hq E
  have hf : Continuous f := (hill_energy_trace_continuous hL hc hq).mul (hill_s300_B_continuous s hL hc hq)
  have ha : c.a i∈Icc (c.a i) (c.b i) := ⟨le_rfl,(c.width i).le⟩
  have hb : c.b i∈Icc (c.a i) (c.b i) := ⟨(c.width i).le,le_rfl⟩
  have hleft : f (c.a i) < 0 :=
    (hill_s300_simple_edge_sign s hL hc hq hP _ (hill_s295_gap_left_root c i)
      (hill_s295_gap_left_simple c i).ne (hw _ ha)).1 (hill_s295_gap_left_simple c i)
  have hright : 0 < f (c.b i) :=
    (hill_s300_simple_edge_sign s hL hc hq hP _ (hill_s295_gap_right_root c i)
      (hill_s295_gap_right_simple c i).ne' (hw _ hb)).2 (hill_s295_gap_right_simple c i)
  obtain ⟨E,hE,hzero⟩ := intermediate_value_Icc (c.width i).le hf.continuousOn
    (show (0:ℝ) ∈ Icc (f (c.a i)) (f (c.b i)) from ⟨hleft.le,hright.le⟩)
  exact (mul_ne_zero (hill_s300_gap_trace_nonzero c s hL hc hq hP i E hE)
    (hill_s300_gap_entry_nonzero c s hL hc hq hP i E hE (hw E hE))) hzero

/-- The lifting sign is not chosen arbitrarily: it is recovered from the
actual first time jet at the root. -/
theorem hill_s300_root_lift (E : ℝ) (hE : (s.P 0).eval E=0) :
    ((s.G 0).eval E/2)^2 = -c.R.eval E := by
  have hi := congrArg (fun P : ℝ[X] => P.eval E) (s.invariant 0)
  rw [hill_spectral_polynomial_eval,hE] at hi
  ring_nf at hi ⊢
  linarith

include hL hc hq hP in
/-- All m gap roots exhaust the degree-m monic polynomial. The construction
also includes genus zero. -/
theorem hill_s300_stationary_has_seed :
    ∃ d : HillS299Divisor c, HillS299SeedRelation c d s := by
  classical
  choose μ hμ hroot using (fun i : Fin m => hill_s300_gap_has_root c s hL hc hq hP i)
  have hbox : μ∈hillS295Box c := ⟨fun i => (hμ i).1,fun i => (hμ i).2⟩
  let ν : Fin m → ℝ := fun i => (s.G 0).eval (μ i)/2
  have hν (i : Fin m) : (ν i)^2 = -c.R.eval (μ i) := hill_s300_root_lift c s (μ i) (hroot i)
  let d : HillS299Divisor c := ⟨(μ,ν),hbox,hν⟩
  refine ⟨d,?_⟩
  constructor
  · exact hill_s295_seed_unique μ (hill_s295_box_injective c hbox) (s.P 0) (s.monic 0) (s.degreeP 0) hroot
  · intro i
    change (s.G 0).eval (μ i)=2*((s.G 0).eval (μ i)/2)
    ring

include hL hc hq hP in
theorem hill_s300_stationary_has_unique_seed :
    ∃! d : HillS299Divisor c, HillS299SeedRelation c d s := by
  obtain ⟨d,hd⟩ := hill_s300_stationary_has_seed c s hL hc hq hP
  refine ⟨d,hd,?_⟩
  intro f hf
  apply hill_s299_reconstructed_potential_injective c
  change (hillS299Reconstruct c f).q = (hillS299Reconstruct c d).q
  rw [← hill_s299_reconstruct_unique c f s hf,← hill_s299_reconstruct_unique c d s hd]

include hL hc hq hP in
theorem hill_s300_stationary_reconstructed :
    ∃! d : HillS299Divisor c, hillS299Reconstruct c d=s := by
  obtain ⟨d,hd⟩ := hill_s300_stationary_has_seed c s hL hc hq hP
  refine ⟨d,(hill_s299_reconstruct_unique c d s hd).symm,?_⟩
  intro f hf
  apply hill_s299_reconstructed_potential_injective c
  change (hillS299Reconstruct c f).q = (hillS299Reconstruct c d).q
  rw [hf,← hill_s299_reconstruct_unique c d s hd]

include hL hc hq hP in
/-- Potential-only period equivalence for ANY periodic stationary realization,
not merely for a potential already supplied by the inverse construction. -/
theorem hill_s300_stationary_intrinsic_period (T : ℝ) :
    Function.Periodic s.q T ↔ HillS298Period c T := by
  obtain ⟨d,hd⟩ := hill_s300_stationary_has_seed c s hL hc hq hP
  rw [hill_s299_reconstruct_unique c d s hd]
  exact hill_s299_reconstruct_period_iff c d T

end S300RootPlacement

section S300Sorting
variable {m : ℕ} (A : Finset ℝ) (hA : A.card=2*m+1)

noncomputable def hillS300Bottom : ℝ := A.orderEmbOfFin hA ⟨0,by omega⟩
noncomputable def hillS300Left (i : Fin m) : ℝ := A.orderEmbOfFin hA ⟨2*i.val+1,by omega⟩
noncomputable def hillS300Right (i : Fin m) : ℝ := A.orderEmbOfFin hA ⟨2*i.val+2,by omega⟩

theorem hill_s300_sorted_bottom_mem : hillS300Bottom A hA∈A := A.orderEmbOfFin_mem hA _
theorem hill_s300_sorted_left_mem (i : Fin m) : hillS300Left A hA i∈A := A.orderEmbOfFin_mem hA _
theorem hill_s300_sorted_right_mem (i : Fin m) : hillS300Right A hA i∈A := A.orderEmbOfFin_mem hA _

theorem hill_s300_sorted_bottom_lt (i : Fin m) : hillS300Bottom A hA < hillS300Left A hA i := by
  apply (A.orderEmbOfFin hA).strictMono
  change 0 < 2*i.val+1
  omega

theorem hill_s300_sorted_width (i : Fin m) : hillS300Left A hA i < hillS300Right A hA i := by
  apply (A.orderEmbOfFin hA).strictMono
  change 2*i.val+1 < 2*i.val+2
  omega

theorem hill_s300_sorted_order (i j : Fin m) (hij : i < j) :
    hillS300Right A hA i < hillS300Left A hA j := by
  apply (A.orderEmbOfFin hA).strictMono
  change 2*i.val+2 < 2*j.val+1
  have hh : i.val < j.val := hij
  omega

theorem hill_s300_sorted_separate (i j : Fin m) (hne : i≠j) :
    hillS300Right A hA i < hillS300Left A hA j ∨ hillS300Right A hA j < hillS300Left A hA i := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inl (hill_s300_sorted_order A hA i j h)
  · exact Or.inr (hill_s300_sorted_order A hA j i h)

theorem hill_s300_sorted_exhaustive (E : ℝ) :
    E∈A ↔ E=hillS300Bottom A hA ∨ ∃ i, E=hillS300Left A hA i ∨ E=hillS300Right A hA i := by
  constructor
  · intro he
    have hr : E∈Set.range (A.orderEmbOfFin hA) := by
      rw [Finset.range_orderEmbOfFin]
      exact he
    obtain ⟨j,hj⟩ := hr
    by_cases hz : j.val=0
    · left
      have heq : j=(⟨0,by omega⟩:Fin (2*m+1)) := Fin.ext hz
      rw [← hj,heq]
      rfl
    · right
      let i : Fin m := ⟨(j.val-1)/2,by omega⟩
      refine ⟨i,?_⟩
      by_cases ho : j.val%2=1
      · left
        have heq : j=(⟨2*i.val+1,by omega⟩:Fin (2*m+1)) := by
          apply Fin.ext
          change j.val=2*((j.val-1)/2)+1
          omega
        rw [← hj,heq]
        rfl
      · right
        have heq : j=(⟨2*i.val+2,by omega⟩:Fin (2*m+1)) := by
          apply Fin.ext
          change j.val=2*((j.val-1)/2)+2
          omega
        rw [← hj,heq]
        rfl
  · rintro (rfl | ⟨i,rfl | rfl⟩)
    · exact hill_s300_sorted_bottom_mem A hA
    · exact hill_s300_sorted_left_mem A hA i
    · exact hill_s300_sorted_right_mem A hA i

noncomputable def hillS300SortedCurve : HillS295Curve m :=
  hillS295OrderedCurve (hillS300Bottom A hA) (hillS300Left A hA) (hillS300Right A hA)
    (hill_s300_sorted_bottom_lt A hA) (hill_s300_sorted_width A hA) (hill_s300_sorted_separate A hA)

theorem hill_s300_sorted_root_iff (E : ℝ) : (hillS300SortedCurve A hA).R.eval E=0 ↔ E∈A := by
  exact (hill_s295_endpoint_root_iff _ _ _ E).trans (hill_s300_sorted_exhaustive A hA E).symm

theorem hill_s300_sorted_all_simple (E : ℝ) (he : (hillS300SortedCurve A hA).R.eval E=0) :
    (hillS300SortedCurve A hA).R.derivative.eval E≠0 :=
  hill_s295_endpoint_all_simple _ _ _ (hill_s300_sorted_bottom_lt A hA)
    (hill_s300_sorted_width A hA) (hill_s300_sorted_separate A hA) he

/-- A monic divisor of the same degree is the whole polynomial. -/
theorem hill_s300_monic_dvd_same_degree (P Q : ℝ[X]) (hp : P.Monic) (hq : Q.Monic)
    (hd : P.natDegree=Q.natDegree) (h : P∣Q) : P=Q := by
  obtain ⟨V,hV⟩ := h
  have hn : V≠0 := by intro he; rw [he,mul_zero] at hV; exact hq.ne_zero hV
  have hh := congrArg Polynomial.natDegree hV
  rw [Polynomial.natDegree_mul hp.ne_zero hn,← hd] at hh
  have hz : V.natDegree=0 := by omega
  have hm : V.Monic := by
    unfold Polynomial.Monic at *
    rw [hV,Polynomial.leadingCoeff_mul,hp,one_mul] at hq
    exact hq
  have he : V=1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hz]
    have hc : V.coeff 0=1 := by rw [← hz,Polynomial.coeff_natDegree]; exact hm
    simp [hc]
  rw [hV,he,mul_one]

theorem hill_s300_sorted_polynomial : hillEndpointPolynomial A=(hillS300SortedCurve A hA).R := by
  apply hill_s300_monic_dvd_same_degree _ _ (hill_endpoint_polynomial_monic A) (hillS300SortedCurve A hA).monic
  · rw [hill_real_endpoint_polynomial_natDegree,(hillS300SortedCurve A hA).degree,hA]
  · apply hill_s294_divisor_product_dvd
    intro E he
    exact (hill_s300_sorted_root_iff A hA E).mpr he

theorem hill_s300_sorted_nonpositive (hn : ∀ E∈A,E≤0) :
    hillS300Bottom A hA≤0 ∧ ∀ i, hillS300Right A hA i≤0 :=
  ⟨hn _ (hill_s300_sorted_bottom_mem A hA),fun i => hn _ (hill_s300_sorted_right_mem A hA i)⟩

end S300Sorting

section S300ActualClassification

/-- Change the polynomial index without changing the actual potential. -/
def hillS300ChangeCurve {m : ℕ} {R T : ℝ[X]} (he : R=T)
    (s : HillSAPStationarySolution m R) : HillSAPStationarySolution m T := he ▸ s

theorem hill_s300_change_curve_q {m : ℕ} {R T : ℝ[X]} (he : R=T)
    (s : HillSAPStationarySolution m R) : (hillS300ChangeCurve he s).q=s.q := by
  cases he
  rfl

/-- Canonically sorted spectral data: the unordered finite set of actual
simple edges determines the genus and the ordered pairing. -/
structure HillS300AdmissibleData (L : ℝ) where
  A : Finset ℝ
  m : ℕ
  card_eq : A.card=2*m+1
  nonpositive : ∀ E∈A,E≤0
  period : HillS298Period (hillS300SortedCurve A card_eq) L
  divisor : HillS299Divisor (hillS300SortedCurve A card_eq)

noncomputable def hillS300DataSolution {L : ℝ} (d : HillS300AdmissibleData L) :
    HillSAPStationarySolution d.m (hillS300SortedCurve d.A d.card_eq).R :=
  hillS299Reconstruct _ d.divisor

noncomputable def hillS300DataPotential {L : ℝ} (d : HillS300AdmissibleData L) : ℝ → ℝ :=
  (hillS300DataSolution d).q

theorem hill_s300_data_continuous {L : ℝ} (d : HillS300AdmissibleData L) :
    Continuous (hillS300DataPotential d) :=
  continuous_iff_continuousAt.mpr (fun t => ((hillS300DataSolution d).qjet t).continuousAt)

theorem hill_s300_data_periodic {L : ℝ} (d : HillS300AdmissibleData L) :
    Function.Periodic (hillS300DataPotential d) L :=
  (hill_s299_reconstruct_period_iff _ d.divisor L).mpr d.period

theorem hill_s300_data_P_periodic {L : ℝ} (d : HillS300AdmissibleData L) :
    Function.Periodic (hillS300DataSolution d).P L :=
  hill_s299_potential_period_P _ _ L (hill_s300_data_periodic d)

theorem hill_s300_data_admissible {L : ℝ} (hL : 0 < L) (d : HillS300AdmissibleData L) :
    HillSAPCanonicalPure hL (hill_s300_data_continuous d) (hill_s300_data_periodic d) := by
  apply (hill_s296_ordered_admissibility _ _ _ (hill_s300_sorted_bottom_lt d.A d.card_eq)
    (hill_s300_sorted_width d.A d.card_eq) (hill_s300_sorted_separate d.A d.card_eq)
    (hillS300DataSolution d) hL (hill_s300_data_continuous d) (hill_s300_data_periodic d)
    (hill_s300_data_P_periodic d)).mpr
  exact hill_s300_sorted_nonpositive d.A d.card_eq d.nonpositive

theorem hill_s300_data_edges {L : ℝ} (hL : 0 < L) (d : HillS300AdmissibleData L) (E : ℝ) :
    HillSimpleEdge hL (hill_s300_data_continuous d) (hill_s300_data_periodic d) E ↔ E∈d.A := by
  exact (hill_s300_simple_edge_iff_root (hillS300DataSolution d) hL (hill_s300_data_continuous d)
    (hill_s300_data_periodic d) (hill_s300_data_P_periodic d)
    (hill_s300_sorted_all_simple d.A d.card_eq) E).trans (hill_s300_sorted_root_iff d.A d.card_eq E)

theorem hill_s300_data_spectrum {L : ℝ} (hL : 0 < L) (d : HillS300AdmissibleData L) :
    hillRealSpectrum (hill_s300_data_continuous d) =
      {E : ℝ | 0≤(hillEndpointPolynomial d.A).eval E} := by
  change hillRealSpectrum (show Continuous (hillS300DataSolution d).q from hill_s300_data_continuous d) = _
  rw [hill_s296_actual_spectrum (hillS300DataSolution d) hL (hill_s300_data_continuous d)
    (hill_s300_data_periodic d) (hill_s300_data_P_periodic d) (hill_s300_sorted_all_simple d.A d.card_eq)]
  rw [hill_s300_sorted_polynomial d.A d.card_eq]

theorem hill_s300_data_analytic {L : ℝ} (hL : 0 < L) (d : HillS300AdmissibleData L) (t : ℝ) :
    AnalyticAt ℝ (hillS300DataPotential d) t :=
  hill_sap_canonical_analytic hL (hill_s300_data_continuous d) (hill_s300_data_periodic d)
    (hill_s300_data_admissible hL d) t

/-- Forward direction starts from the actual covariance certificate alone.
The actual stationary polynomial is transported to the canonically sorted
curve, and the direct root-placement theorem supplies the divisor. -/
theorem hill_s300_admissible_actual_data {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hc : Continuous q) (hp : Function.Periodic q L) (had : HillSAPCanonicalPure hL hc hp) :
    ∃ d : HillS300AdmissibleData L, hillS300DataPotential d=q := by
  have hb := (hill_sap_canonical_iff hL hc hp).mp had
  obtain ⟨A,m,s,hA,hcard,hq,hperP,hperG,hperJ,hperK⟩ := hill_stationary_actual_solution_exists hL hc hp hb
  have hnon (E : ℝ) (he : E∈A) : E≤0 := by
    exact le_of_not_gt (fun h => (hill_gapless_iff_no_positive_simple_edge hL hc hp).mp hb E h ((hA E).mp he))
  let c := hillS300SortedCurve A hcard
  let v : HillSAPStationarySolution m c.R := hillS300ChangeCurve (hill_s300_sorted_polynomial A hcard) s
  have hvq : v.q=q := (hill_s300_change_curve_q (hill_s300_sorted_polynomial A hcard) s).trans hq
  have hvc : Continuous v.q := by rw [hvq]; exact hc
  have hvp : Function.Periodic v.q L := by rw [hvq]; exact hp
  have hvP := hill_s299_potential_period_P c v L hvp
  obtain ⟨d,hd⟩ := hill_s300_stationary_has_seed c v hL hvc hvp hvP
  have hrec := hill_s299_reconstruct_unique c d v hd
  have hperiod : HillS298Period c L := by
    apply (hill_s299_reconstruct_period_iff c d L).mp
    rw [← hrec]
    exact hvp
  let data : HillS300AdmissibleData L := ⟨A,m,hcard,hnon,hperiod,d⟩
  refine ⟨data,?_⟩
  change (hillS299Reconstruct c d).q=q
  rw [← hrec,hvq]

/-- Congruence of simple-edge predicates under equality of actual potentials,
with proof arguments transported by proof irrelevance. -/
theorem hill_s300_edge_congr {q r : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (he : q=r)
    (hc : Continuous q) (hp : Function.Periodic q L) (hd : Continuous r) (hr : Function.Periodic r L) (E : ℝ) :
    HillSimpleEdge hL hc hp E ↔ HillSimpleEdge hL hd hr E := by
  subst r
  rfl

theorem hill_s300_data_edge_set_unique {L : ℝ} (hL : 0 < L) (d f : HillS300AdmissibleData L)
    (h : hillS300DataPotential d=hillS300DataPotential f) : d.A=f.A := by
  ext E
  rw [← hill_s300_data_edges hL d E,← hill_s300_data_edges hL f E]
  exact hill_s300_edge_congr hL h (hill_s300_data_continuous d) (hill_s300_data_periodic d)
    (hill_s300_data_continuous f) (hill_s300_data_periodic f) E

/-- Global uniqueness of the canonical finite-edge data and lifted divisor,
not just uniqueness inside a prescribed spectral curve. -/
theorem hill_s300_data_injective {L : ℝ} (hL : 0 < L) : Function.Injective (@hillS300DataPotential L) := by
  intro d f he
  have hA := hill_s300_data_edge_set_unique hL d f he
  cases d with
  | mk A m hcard hn hper div =>
    cases f with
    | mk B n hcard' hn' hper' div' =>
      change A=B at hA
      subst B
      have hm : m=n := by omega
      subst n
      have hdiv : div=div' := by
        apply hill_s299_reconstructed_potential_injective (hillS300SortedCurve A hcard)
        exact he
      subst div'
      rfl

/-- Exact classification of actual admissible continuous periodic potentials,
with no prior finite-gap, stationary, or divisor assumption. -/
theorem hill_s300_full_classification {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hc : Continuous q) (hp : Function.Periodic q L) :
    HillSAPCanonicalPure hL hc hp ↔ ∃! d : HillS300AdmissibleData L, hillS300DataPotential d=q := by
  constructor
  · intro had
    obtain ⟨d,hd⟩ := hill_s300_admissible_actual_data hL hc hp had
    refine ⟨d,hd,?_⟩
    intro f hf
    exact hill_s300_data_injective hL (hf.trans hd.symm)
  · rintro ⟨d,hd,_⟩
    subst q
    exact hill_s300_data_admissible hL d

/-- The codomain is defined entirely using the original physical certificate,
not the image of the inverse map. -/
def HillS300ActualPotential (L : ℝ) (hL : 0 < L) :=
  {q : ℝ → ℝ // ∃ hc : Continuous q, ∃ hp : Function.Periodic q L, HillSAPCanonicalPure hL hc hp}

noncomputable def hillS300ActualMap {L : ℝ} (hL : 0 < L) (d : HillS300AdmissibleData L) : HillS300ActualPotential L hL :=
  ⟨hillS300DataPotential d,hill_s300_data_continuous d,hill_s300_data_periodic d,hill_s300_data_admissible hL d⟩

theorem hill_s300_actual_map_bijective {L : ℝ} (hL : 0 < L) : Function.Bijective (hillS300ActualMap hL) := by
  constructor
  · intro d f he
    exact hill_s300_data_injective hL (congrArg Subtype.val he)
  · intro q
    obtain ⟨hc,hp,had⟩ := q.property
    obtain ⟨d,hd⟩ := hill_s300_admissible_actual_data hL hc hp had
    exact ⟨d,Subtype.ext hd⟩

noncomputable def hillS300ActualEquiv {L : ℝ} (hL : 0 < L) : HillS300AdmissibleData L ≃ HillS300ActualPotential L hL :=
  Equiv.ofBijective (hillS300ActualMap hL) (hill_s300_actual_map_bijective hL)

/-- The reconstructed potential has precisely its intrinsic period group. -/
theorem hill_s300_data_all_periods {L : ℝ} (d : HillS300AdmissibleData L) (T : ℝ) :
    Function.Periodic (hillS300DataPotential d) T ↔ HillS298Period (hillS300SortedCurve d.A d.card_eq) T :=
  hill_s299_reconstruct_period_iff _ d.divisor T

end S300ActualClassification

section S300AbelHomeomorphism
variable {m : ℕ} (c : HillS295Curve m)

noncomputable def hillS300Unit (j : Fin m) : Fin m → ℝ := fun i => if i=j then 1 else 0

theorem hill_s300_unit_field (θ : Fin m → ℝ) (i j : Fin m) :
    hillS299Field c (hillS300Unit j) θ i =
      Real.sqrt ((c.S i).eval (hillS295Mu c θ i)) / hillS294DivisorDenominator (hillS295Mu c θ) i *
      (hillS297Cofactor (hillS295Mu c θ) i).eval (hillS299Nodes m j) := by
  classical
  unfold hillS299Field hillS299FieldOnMu hillS300Unit
  congr 1
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

theorem hill_s300_field_linear (w θ : Fin m → ℝ) :
    hillS299Field c w θ = ∑ j, w j • hillS299Field c (hillS300Unit j) θ := by
  classical
  funext i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hill_s300_unit_field]
  unfold hillS299Field hillS299FieldOnMu
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The ODE realizing arbitrary Abel velocity has a uniform speed estimate
linear in the prescribed velocity. -/
theorem hill_s300_uniform_velocity_bound : ∃ K : ℝ≥0,
    ∀ w θ : Fin m → ℝ, ‖hillS299Field c w θ‖ ≤ (K:ℝ)*‖w‖ := by
  classical
  choose M hM using (fun j : Fin m => hill_s299_field_bounded c (hillS300Unit j))
  refine ⟨∑ j,M j,?_⟩
  intro w θ
  rw [hill_s300_field_linear c w θ]
  calc
    ‖∑ j,w j • hillS299Field c (hillS300Unit j) θ‖ ≤
        ∑ j,‖w j • hillS299Field c (hillS300Unit j) θ‖ := norm_sum_le _ _
    _ ≤ ∑ j,(M j:ℝ)*‖w‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul,mul_comm ‖w j‖]
      have hw : ‖w j‖≤‖w‖ := by
        exact norm_le_pi_norm w j
      exact mul_le_mul (hM j θ) hw (norm_nonneg _) (M j).coe_nonneg
    _ = ((∑ j,M j : ℝ≥0):ℝ)*‖w‖ := by
      push_cast
      rw [Finset.sum_mul]

/-- For any pair of Abel coordinates, the connecting ODE gives a uniform
Lipschitz estimate on the inverse Abel map. -/
theorem hill_s300_abel_inverse_bound : ∃ K : ℝ≥0, ∀ x y : Fin m → ℝ,
    ‖(hillS299AbelEquiv c).symm y-(hillS299AbelEquiv c).symm x‖ ≤ (K:ℝ)*‖y-x‖ := by
  obtain ⟨K,hK⟩ := hill_s300_uniform_velocity_bound c
  refine ⟨K,?_⟩
  intro x y
  let e := hillS299AbelEquiv c
  let w := y-x
  obtain ⟨θ,h0,hθ⟩ := hill_s299_field_global_exists c w (e.symm x)
  have h1 : e (θ 1)=y := by
    funext j
    have hm : 0 < m := Nat.zero_lt_of_lt j.isLt
    have he := hill_s299_general_abel_linear c w (hillS299Basis j) hm (hill_s299_basis_degree j) θ hθ 1
    have hstart : hillS299AbelCoordinates c (θ 0)=x := by
      rw [h0]
      exact e.apply_symm_apply x
    have hs := congrFun hstart j
    change hillS297Abel c (hillS299Basis j) (θ 0)=x j at hs
    rw [hs,mul_one] at he
    have hsum : (∑ k,w k*(hillS299Basis j).eval (hillS299Nodes m k))=w j := by
      rw [Finset.sum_eq_single j]
      · simp [hill_s299_basis_eval]
      · intro k _ hk
        simp [hill_s299_basis_eval,Ne.symm hk]
      · simp
    rw [hsum] at he
    change hillS297Abel c (hillS299Basis j) (θ 1)=y j
    rw [he]
    change x j+(y j-x j)=y j
    ring
  have h1' : θ 1=e.symm y := by rw [← h1,e.symm_apply_apply]
  have hbound := Convex.norm_image_sub_le_of_norm_deriv_le
    (f:=θ) (s:=(Set.univ:Set ℝ)) (C:=(K:ℝ)*‖w‖)
    (fun t _ => (hθ t).differentiableAt)
    (fun t _ => by rw [(hθ t).deriv]; exact hK w (θ t))
    (convex_univ) (show (0:ℝ)∈Set.univ from Set.mem_univ _) (show (1:ℝ)∈Set.univ from Set.mem_univ _)
  rw [h0,h1'] at hbound
  norm_num at hbound
  exact hbound

theorem hill_s300_abel_inverse_lipschitz : ∃ K : ℝ≥0, LipschitzWith K (hillS299AbelEquiv c).symm := by
  obtain ⟨K,hK⟩ := hill_s300_abel_inverse_bound c
  refine ⟨K,LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  simpa only [dist_eq_norm] using hK y x

theorem hill_s300_abel_inverse_continuous : Continuous (hillS299AbelEquiv c).symm := by
  obtain ⟨K,hK⟩ := hill_s300_abel_inverse_lipschitz c
  exact hK.continuous

/-- Genuine homeomorphism of the full real universal covers. -/
noncomputable def hillS300AbelHomeomorph : (Fin m → ℝ) ≃ₜ (Fin m → ℝ) where
  toEquiv := hillS299AbelEquiv c
  continuous_toFun := hill_s299_abel_coordinates_continuous c
  continuous_invFun := hill_s300_abel_inverse_continuous c

/-- The period map is a real linear isomorphism; its range on integer
vectors is the full period lattice used in the quotient. -/
noncomputable def hillS300PeriodLinearEquiv : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) :=
  LinearEquiv.ofBijective (hillS299PeriodLinearMap c) (hill_s299_period_matrix_bijective c)

def hillS300LatticeSetoid {m : ℕ} (T : (Fin m → ℤ) →+ (Fin m → ℝ)) : Setoid (Fin m → ℝ) where
  r x y := ∃ k, y=x+T k
  iseqv := by
    constructor
    · intro x
      exact ⟨0,by rw [map_zero,add_zero]⟩
    · intro x y h
      obtain ⟨k,hk⟩ := h
      refine ⟨-k,?_⟩
      rw [hk,map_neg,add_neg_cancel_right]
    · intro x y z hxy hyz
      obtain ⟨k,hk⟩ := hxy
      obtain ⟨l,hl⟩ := hyz
      exact ⟨k+l,by rw [hl,hk,map_add,add_assoc]⟩

noncomputable def hillS300AngularTranslation (m : ℕ) : (Fin m → ℤ) →+ (Fin m → ℝ) where
  toFun k := fun i => (k i:ℝ)*(2*Real.pi)
  map_zero' := by funext i; simp
  map_add' := by
    intro k l
    funext i
    change ((k i+l i:ℤ):ℝ)*(2*Real.pi)=(k i:ℝ)*(2*Real.pi)+(l i:ℝ)*(2*Real.pi)
    push_cast
    ring

noncomputable def hillS300PeriodTranslation : (Fin m → ℤ) →+ (Fin m → ℝ) where
  toFun k := hillS299PeriodVector c (fun i => (k i:ℝ))
  map_zero' := by funext i; simp [hillS299PeriodVector]
  map_add' := by
    intro k l
    funext j
    change (∑ i,((k i+l i:ℤ):ℝ)*hillS297Cycle c (hillS299Basis j) i)=_
    push_cast
    simp [hillS299PeriodVector,add_mul,Finset.sum_add_distrib]

def HillS300AngularTorus (m : ℕ) := Quotient (hillS300LatticeSetoid (hillS300AngularTranslation m))
def HillS300AbelTorus := Quotient (hillS300LatticeSetoid (hillS300PeriodTranslation c))

/-- Equivariance in both directions, with the entire period lattice rather
than a selected finite set of period vectors. -/
theorem hill_s300_abel_lattice_iff (x y : Fin m → ℝ) :
    (hillS300LatticeSetoid (hillS300AngularTranslation m)).r x y ↔
    (hillS300LatticeSetoid (hillS300PeriodTranslation c)).r (hillS299AbelEquiv c x) (hillS299AbelEquiv c y) :=
  hill_s299_abel_congruence_iff c x y

theorem hill_s300_abel_inverse_lattice (x y : Fin m → ℝ)
    (h : (hillS300LatticeSetoid (hillS300PeriodTranslation c)).r x y) :
    (hillS300LatticeSetoid (hillS300AngularTranslation m)).r ((hillS299AbelEquiv c).symm x) ((hillS299AbelEquiv c).symm y) := by
  apply (hill_s300_abel_lattice_iff c _ _).mpr
  simpa only [Equiv.apply_symm_apply] using h

noncomputable def hillS300TorusEquiv : HillS300AngularTorus m ≃ HillS300AbelTorus c where
  toFun := Quotient.map' (hillS299AbelEquiv c) (fun x y h => (hill_s300_abel_lattice_iff c x y).mp h)
  invFun := Quotient.map' (hillS299AbelEquiv c).symm (fun x y h => hill_s300_abel_inverse_lattice c x y h)
  left_inv := by
    intro x
    refine Quotient.inductionOn x ?_
    intro a
    change Quotient.mk (hillS300LatticeSetoid (hillS300AngularTranslation m)) ((hillS299AbelEquiv c).symm (hillS299AbelEquiv c a)) = Quotient.mk (hillS300LatticeSetoid (hillS300AngularTranslation m)) a
    rw [Equiv.symm_apply_apply]
  right_inv := by
    intro x
    refine Quotient.inductionOn x ?_
    intro a
    change Quotient.mk (hillS300LatticeSetoid (hillS300PeriodTranslation c)) (hillS299AbelEquiv c ((hillS299AbelEquiv c).symm a)) = Quotient.mk (hillS300LatticeSetoid (hillS300PeriodTranslation c)) a
    rw [Equiv.apply_symm_apply]

/-- Quotient topology is inherited from the actual real vector spaces. -/
instance : TopologicalSpace (HillS300AngularTorus m) := inferInstanceAs (TopologicalSpace (Quotient (hillS300LatticeSetoid (hillS300AngularTranslation m))))
instance : TopologicalSpace (HillS300AbelTorus c) := inferInstanceAs (TopologicalSpace (Quotient (hillS300LatticeSetoid (hillS300PeriodTranslation c))))

theorem hill_s300_torus_forward_continuous : Continuous (hillS300TorusEquiv c) := by
  exact (hill_s299_abel_coordinates_continuous c).quotient_map' (fun x y h => (hill_s300_abel_lattice_iff c x y).mp h)

theorem hill_s300_torus_inverse_continuous : Continuous (hillS300TorusEquiv c).symm := by
  exact (hill_s300_abel_inverse_continuous c).quotient_map' (fun x y h => hill_s300_abel_inverse_lattice c x y h)

/-- Global identification of the angular divisor torus and the real Abel
period torus as topological spaces. -/
noncomputable def hillS300TorusHomeomorph : HillS300AngularTorus m ≃ₜ HillS300AbelTorus c where
  toEquiv := hillS300TorusEquiv c
  continuous_toFun := hill_s300_torus_forward_continuous c
  continuous_invFun := hill_s300_torus_inverse_continuous c

/-- The integer period translation is faithful (no collapse of cycles). -/
theorem hill_s300_period_translation_injective : Function.Injective (hillS300PeriodTranslation c) := by
  intro k l h
  have he := hill_s299_period_vector_real_injective c h
  funext i
  have hi := congrFun he i
  exact_mod_cast hi

end S300AbelHomeomorphism
end SAP

#print axioms SAP.hill_s300_actual_discriminant
#print axioms SAP.hill_s300_B_derivative
#print axioms SAP.hill_s300_B_continuous
#print axioms SAP.hill_s300_simple_trace_edge
#print axioms SAP.hill_s300_simple_not_scalar
#print axioms SAP.hill_s300_simple_B_ne
#print axioms SAP.hill_s300_gap_B_ne
#print axioms SAP.hill_s300_gram_trace_sign
#print axioms SAP.hill_s300_edge_derivative_identity
#print axioms SAP.hill_s300_simple_edge_sign
#print axioms SAP.hill_s300_simple_edge_iff_root
#print axioms SAP.hill_s300_gap_trace_nonzero
#print axioms SAP.hill_s300_gap_entry_nonzero
#print axioms SAP.hill_s300_gap_has_root
#print axioms SAP.hill_s300_root_lift
#print axioms SAP.hill_s300_stationary_has_seed
#print axioms SAP.hill_s300_stationary_has_unique_seed
#print axioms SAP.hill_s300_stationary_reconstructed
#print axioms SAP.hill_s300_stationary_intrinsic_period
#print axioms SAP.hill_s300_sorted_bottom_mem
#print axioms SAP.hill_s300_sorted_left_mem
#print axioms SAP.hill_s300_sorted_right_mem
#print axioms SAP.hill_s300_sorted_bottom_lt
#print axioms SAP.hill_s300_sorted_width
#print axioms SAP.hill_s300_sorted_order
#print axioms SAP.hill_s300_sorted_separate
#print axioms SAP.hill_s300_sorted_exhaustive
#print axioms SAP.hill_s300_sorted_root_iff
#print axioms SAP.hill_s300_sorted_all_simple
#print axioms SAP.hill_s300_monic_dvd_same_degree
#print axioms SAP.hill_s300_sorted_polynomial
#print axioms SAP.hill_s300_sorted_nonpositive
#print axioms SAP.hill_s300_change_curve_q
#print axioms SAP.hill_s300_data_continuous
#print axioms SAP.hill_s300_data_periodic
#print axioms SAP.hill_s300_data_P_periodic
#print axioms SAP.hill_s300_data_admissible
#print axioms SAP.hill_s300_data_edges
#print axioms SAP.hill_s300_data_spectrum
#print axioms SAP.hill_s300_data_analytic
#print axioms SAP.hill_s300_admissible_actual_data
#print axioms SAP.hill_s300_edge_congr
#print axioms SAP.hill_s300_data_edge_set_unique
#print axioms SAP.hill_s300_data_injective
#print axioms SAP.hill_s300_full_classification
#print axioms SAP.hill_s300_actual_map_bijective
#print axioms SAP.hill_s300_data_all_periods
#print axioms SAP.hill_s300_unit_field
#print axioms SAP.hill_s300_field_linear
#print axioms SAP.hill_s300_uniform_velocity_bound
#print axioms SAP.hill_s300_abel_inverse_bound
#print axioms SAP.hill_s300_abel_inverse_lipschitz
#print axioms SAP.hill_s300_abel_inverse_continuous
#print axioms SAP.hill_s300_abel_lattice_iff
#print axioms SAP.hill_s300_abel_inverse_lattice
#print axioms SAP.hill_s300_torus_forward_continuous
#print axioms SAP.hill_s300_torus_inverse_continuous
#print axioms SAP.hill_s300_period_translation_injective

namespace SAP
open Polynomial
section S300ActualDivisorTopology
variable {m : ℕ} (c : HillS295Curve m)

theorem hill_s300_angular_cell_rep (x : Fin m → ℝ) :
    ∃ y ∈ Icc (fun _ => (0:ℝ)) (fun _ => 2*Real.pi),
      (hillS300LatticeSetoid (hillS300AngularTranslation m)).r x y := by
  let k : Fin m → ℤ := fun i => -Int.floor (x i / (2*Real.pi))
  let y := x + hillS300AngularTranslation m k
  have ht : 0 < 2*Real.pi := by positivity
  have hb (i : Fin m) : 0 ≤ y i ∧ y i ≤ 2*Real.pi := by
    have hl := (le_div_iff₀ ht).mp (Int.floor_le (x i / (2*Real.pi)))
    have hu := (div_lt_iff₀ ht).mp (Int.lt_floor_add_one (x i / (2*Real.pi)))
    change 0 ≤ x i + (k i:ℝ)*(2*Real.pi) ∧ x i + (k i:ℝ)*(2*Real.pi) ≤ 2*Real.pi
    simp only [k, Int.cast_neg]
    constructor <;> nlinarith
  exact ⟨y, ⟨fun i => (hb i).1, fun i => (hb i).2⟩, ⟨k,rfl⟩⟩

theorem hill_s300_angular_torus_compact (m : ℕ) : IsCompact (Set.univ : Set (HillS300AngularTorus m)) := by
  let K : Set (Fin m → ℝ) := Icc (fun _ => 0) (fun _ => 2*Real.pi)
  let f : (Fin m → ℝ) → HillS300AngularTorus m := Quotient.mk (hillS300LatticeSetoid (hillS300AngularTranslation m))
  have hK : IsCompact K := isCompact_Icc
  have hf : Continuous f := by
    let _ : Setoid (Fin m → ℝ) := hillS300LatticeSetoid (hillS300AngularTranslation m)
    exact continuous_quotient_mk'
  have hsur : f '' K = Set.univ := by
    ext z
    constructor
    · intro _; trivial
    · intro _
      refine Quotient.inductionOn z ?_
      intro x
      obtain ⟨y,hy,hxy⟩ := hill_s300_angular_cell_rep x
      refine ⟨y,hy,?_⟩
      change Quotient.mk (hillS300LatticeSetoid (hillS300AngularTranslation m)) y = Quotient.mk (hillS300LatticeSetoid (hillS300AngularTranslation m)) x
      exact (Quotient.sound hxy).symm
  rw [← hsur]
  exact hK.image hf

instance : CompactSpace (HillS300AngularTorus m) := ⟨hill_s300_angular_torus_compact m⟩

noncomputable def hillS300AngleDivisor (θ : Fin m → ℝ) : HillS299Divisor c :=
  ⟨(hillS295Mu c θ,hillS295Nu c θ),hill_s295_mu_box c θ,hill_s295_lift_curve c θ⟩

theorem hill_s300_angle_divisor_eq_iff (x y : Fin m → ℝ) :
    hillS300AngleDivisor c x = hillS300AngleDivisor c y ↔
      (hillS300LatticeSetoid (hillS300AngularTranslation m)).r x y := by
  constructor
  · intro h
    have hμ := congrArg (fun d : HillS299Divisor c => d.val.1) h
    have hν := congrArg (fun d : HillS299Divisor c => d.val.2) h
    obtain ⟨k,hk⟩ := hill_s299_divisor_winding c y x hμ.symm hν.symm
    exact ⟨k,funext hk⟩
  · rintro ⟨k,hk⟩
    have hi : y = (fun i => x i + (k i:ℝ)*(2*Real.pi)) := hk
    rw [hi]
    apply Subtype.ext
    exact Prod.ext (hill_s295_mu_winding c x k).symm (hill_s295_nu_winding c x k).symm

theorem hill_s300_angle_divisor_surjective : Function.Surjective (hillS300AngleDivisor c) := by
  intro d
  obtain ⟨θ,hμ,hν⟩ := hill_s295_seed_angles c d.val.1 d.val.2 d.property.1 d.property.2
  exact ⟨θ,Subtype.ext (Prod.ext hμ hν)⟩

noncomputable def hillS300TorusDivisorMap : HillS300AngularTorus m → HillS299Divisor c :=
  Quotient.lift (hillS300AngleDivisor c) (fun x y h => (hill_s300_angle_divisor_eq_iff c x y).mpr h)

theorem hill_s300_torus_divisor_bijective : Function.Bijective (hillS300TorusDivisorMap c) := by
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro θ η h
    exact Quotient.sound ((hill_s300_angle_divisor_eq_iff c θ η).mp h)
  · intro d
    obtain ⟨θ,hθ⟩ := hill_s300_angle_divisor_surjective c d
    exact ⟨Quotient.mk (hillS300LatticeSetoid (hillS300AngularTranslation m)) θ,hθ⟩

instance : TopologicalSpace (HillS299Divisor c) := inferInstanceAs (TopologicalSpace {d : (Fin m → ℝ) × (Fin m → ℝ) // d.1 ∈ hillS295Box c ∧ ∀ i, (d.2 i)^2 = -c.R.eval (d.1 i)})
instance : T2Space (HillS299Divisor c) := inferInstanceAs (T2Space {d : (Fin m → ℝ) × (Fin m → ℝ) // d.1 ∈ hillS295Box c ∧ ∀ i, (d.2 i)^2 = -c.R.eval (d.1 i)})

theorem hill_s300_nu_continuous : Continuous (hillS295Nu c) := by
  apply continuous_pi
  intro i
  change Continuous (fun θ : Fin m → ℝ => (c.b i-c.a i)/2*Real.sin (θ i)*Real.sqrt ((c.S i).eval (hillS295Mu c θ i)))
  have hm : Continuous (fun θ : Fin m → ℝ => hillS295Mu c θ i) := (continuous_apply i).comp (hill_s295_mu_smooth c (n:=1)).continuous
  exact (continuous_const.mul (Real.continuous_sin.comp (continuous_apply i))).mul (Real.continuous_sqrt.comp ((c.S i).continuous.comp hm))

theorem hill_s300_angle_divisor_continuous : Continuous (hillS300AngleDivisor c) := by
  exact ((hill_s295_mu_smooth c (n:=1)).continuous.prodMk (hill_s300_nu_continuous c)).subtype_mk _

theorem hill_s300_torus_divisor_continuous : Continuous (hillS300TorusDivisorMap c) :=
  (hill_s300_angle_divisor_continuous c).quotient_lift _

noncomputable def hillS300TorusDivisorEquiv : HillS300AngularTorus m ≃ HillS299Divisor c :=
  Equiv.ofBijective (hillS300TorusDivisorMap c) (hill_s300_torus_divisor_bijective c)

noncomputable def hillS300TorusDivisorHomeomorph : HillS300AngularTorus m ≃ₜ HillS299Divisor c :=
  (show Continuous (hillS300TorusDivisorEquiv c) from hill_s300_torus_divisor_continuous c).homeoOfEquivCompactToT2

noncomputable def hillS300DivisorAbelHomeomorph : HillS299Divisor c ≃ₜ HillS300AbelTorus c :=
  (hillS300TorusDivisorHomeomorph c).symm.trans (hillS300TorusHomeomorph c)

theorem hill_s300_divisor_torus_identification : Nonempty (HillS299Divisor c ≃ₜ HillS300AbelTorus c) :=
  ⟨hillS300DivisorAbelHomeomorph c⟩
end S300ActualDivisorTopology

theorem hill_s300_pointwise_full_classification {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hc : Continuous q) (hp : Function.Periodic q L) :
    (∀ E : ℝ, 0 < E → let F := hillEnergyFrame q L hL hc hp E
      ∃ U V W : ℝ, QuantumCovariance (F.y L) (F.z L) (F.p L) (F.r L) U V W) ↔
      ∃! d : HillS300AdmissibleData L, hillS300DataPotential d=q :=
  ((hill_sap_positive_covariance_iff hL hc hp).trans (hill_sap_canonical_iff hL hc hp).symm).trans (hill_s300_full_classification hL hc hp)

theorem hill_s300_spectral_full_classification {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hc : Continuous q) (hp : Function.Periodic q L) :
    Ici (0:ℝ) ⊆ hillRealSpectrum hc ↔ ∃! d : HillS300AdmissibleData L, hillS300DataPotential d=q :=
  (hill_sap_canonical_iff hL hc hp).symm.trans (hill_s300_full_classification hL hc hp)
end SAP

#print axioms SAP.hill_s300_angular_cell_rep
#print axioms SAP.hill_s300_angular_torus_compact
#print axioms SAP.hill_s300_angle_divisor_eq_iff
#print axioms SAP.hill_s300_angle_divisor_surjective
#print axioms SAP.hill_s300_torus_divisor_bijective
#print axioms SAP.hill_s300_nu_continuous
#print axioms SAP.hill_s300_angle_divisor_continuous
#print axioms SAP.hill_s300_torus_divisor_continuous
#print axioms SAP.hill_s300_divisor_torus_identification
#print axioms SAP.hill_s300_pointwise_full_classification
#print axioms SAP.hill_s300_spectral_full_classification
