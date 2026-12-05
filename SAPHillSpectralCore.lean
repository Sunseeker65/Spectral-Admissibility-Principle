module
public import SAPHillInverse
@[expose] public section
open Set Filter MeasureTheory
open scoped Topology MeasureTheory
namespace SAP

/-! S016: normalized Weyl test functions in the concrete C² core and
failure of any uniform lower residual bound on a Bloch band.
A closed self-adjoint realization and its spectrum are separate tasks. -/

theorem hill_core_cutoff_solution {q u v : ℝ → ℝ} {E R : ℝ}
    (hq : Continuous q) (h : HillSolution q E u v) (hR : 0<R) (c : ℝ) :
    HillCore (fun t => c*hillWeylCut R t*u t) := by
  let F := fun t => c*hillWeylCut R t
  let D := fun t => c*hillWeylD R t
  let B := fun t => c*hillWeylDD R t
  have hF (t : ℝ) : HasDerivAt F (D t) t := (hill_weyl_cut_deriv R t).const_mul c
  have hD (t : ℝ) : HasDerivAt D (B t) t := (hill_weyl_cut_second R t).const_mul c
  let p := fun t => D t*u t+F t*v t
  let w := fun t => B t*u t+2*D t*v t+F t*(-(E+q t)*u t)
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun t => (h.1 t).continuousAt
  have hv : Continuous v := continuous_iff_continuousAt.mpr fun t => (h.2 t).continuousAt
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun t => (hF t).continuousAt
  have hDc : Continuous D := continuous_iff_continuousAt.mpr fun t => (hD t).continuousAt
  have hBc : Continuous B := by
    have hb := (hill_weyl_bump_deriv_regular.deriv' : ContDiff ℝ 0 (deriv (deriv (hillWeylBump : ℝ → ℝ)))).continuous
    exact continuous_const.mul ((hb.comp (continuous_id.div_const R)).div_const (R^2))
  refine ⟨p,w,⟨?_,?_,?_⟩,3*R,by linarith,?_⟩
  · intro t
    exact (hF t).mul (h.1 t)
  · intro t
    exact (((hD t).mul (h.1 t)).add ((hF t).mul (h.2 t))).congr_deriv (by dsimp [w]; ring)
  · exact ((hBc.mul hc).add ((continuous_const.mul hDc).mul hv)).add
      (hFc.mul ((continuous_const.add hq).neg.mul hc))
  · intro t ht
    have ht' : 2*R < |t| := by linarith
    obtain ⟨hd,he⟩ := hill_weyl_cut_derivatives_zero hR ht'
    simp [p,w,F,D,B,hill_weyl_cut_zero hR ht'.le,hd,he]

theorem hill_core_normalized_pair {q : ℝ → ℝ} {E L : ℝ} (hL : 0<L)
    (hq : Continuous q) (h : HillBlochBand q L E) :
    ∃ K : ℝ, 0≤K ∧ ∀ n : ℕ, 1≤(n:ℝ)*L →
      ∃ φ ψ : ℝ → ℝ, HillCore φ ∧ HillCore ψ ∧ (∀ t, 2*((n:ℝ)*L) < |t| → φ t=0 ∧ ψ t=0) ∧
        (∫ t, (φ t)^2+(ψ t)^2)=1 ∧
        (∫ t, (hillDifferential q φ t-E*φ t)^2+(hillDifferential q ψ t-E*ψ t)^2)≤K/(n:ℝ)^2 := by
  obtain ⟨u,v,hs,K,hK,hb⟩ := hill_weyl_whole_ratio hL h
  refine ⟨K,hK,?_⟩
  intro n hn
  let R : ℝ := (n:ℝ)*L
  have hR : 0<R := by dsimp [R]; linarith
  obtain ⟨hpos,hbound⟩ := hb n hn
  let M : ℝ := ∫ t, hillWeylMass R u t
  have hM : 0<M := hpos
  let α : ℝ := 1/Real.sqrt M
  have ha : α^2=1/M := by
    unfold α
    rw [div_pow,Real.sq_sqrt hM.le,one_pow]
  let c := fun t => α*hillWeylCut R t
  let d := fun t => α*hillWeylD R t
  let e := fun t => α*hillWeylDD R t
  have hc (t : ℝ) : HasDerivAt c (d t) t := (hill_weyl_cut_deriv R t).const_mul α
  have hd (t : ℝ) : HasDerivAt d (e t) t := (hill_weyl_cut_second R t).const_mul α
  let φ := fun t => c t*(u t).re
  let ψ := fun t => c t*(u t).im
  refine ⟨φ,ψ,?_,?_,?_,?_,?_⟩
  · exact hill_core_cutoff_solution hq hs.1 hR α
  · exact hill_core_cutoff_solution hq hs.2 hR α
  · intro t ht
    simp [φ,ψ,c,hill_weyl_cut_zero hR ht.le]
  · have he : (fun t => (φ t)^2+(ψ t)^2)=fun t => α^2*hillWeylMass R u t := by
      funext t
      dsimp [φ,ψ,c,hillWeylMass,hillCellDensity]
      ring
    change (∫ t, (fun t => (φ t)^2+(ψ t)^2) t)=1
    rw [he,integral_const_mul,ha]
    change (1/M)*M=1
    field_simp [hM.ne']
  · have he : (fun t => (hillDifferential q φ t-E*φ t)^2+
          (hillDifferential q ψ t-E*ψ t)^2)=fun t => α^2*hillWeylResidual R u v t := by
      funext t
      change (hillDifferential q (fun s => c s*(u s).re) t-E*(c t*(u t).re))^2+
        (hillDifferential q (fun s => c s*(u s).im) t-E*(c t*(u t).im))^2=_
      rw [hill_cutoff_residual hs.1 hc hd t,hill_cutoff_residual hs.2 hc hd t]
      dsimp [d,e,hillWeylResidual]
      ring
    change (∫ t, (fun t => (hillDifferential q φ t-E*φ t)^2+
      (hillDifferential q ψ t-E*ψ t)^2) t)≤_
    rw [he,integral_const_mul,ha]
    change (1/M)*(∫ t, hillWeylResidual R u v t) ≤ _
    calc
      _ = (∫ t, hillWeylResidual R u v t)/M := by ring
      _ ≤ _ := hbound


/-- A uniform squared coercivity estimate on the real core is necessary
for a bounded inverse of a compatible L² realization. -/
def HillCoreCoercive (q : ℝ → ℝ) (E : ℝ) : Prop :=
  ∃ C : ℝ, 0≤C ∧ ∀ u : ℝ → ℝ, HillCore u →
    (∫ t, u t^2)≤C*(∫ t, (hillDifferential q u t-E*u t)^2)

theorem hill_core_band_not_coercive {q : ℝ → ℝ} {E L : ℝ} (hL : 0<L)
    (hq : Continuous q) (h : HillBlochBand q L E) : ¬ HillCoreCoercive q E := by
  rintro ⟨C,hC,hb⟩
  obtain ⟨K,hK,hpair⟩ := hill_core_normalized_pair hL hq h
  obtain ⟨n,hn⟩ := exists_nat_gt (max (1/L) (C*K+1))
  have hn1 : 1≤(n:ℝ)*L := ((div_lt_iff₀ hL).mp ((le_max_left _ _).trans_lt hn)).le
  have hlarge : C*K+1 < (n:ℝ) := (le_max_right _ _).trans_lt hn
  have hCK : 0≤C*K := mul_nonneg hC hK
  have hn0 : 0<(n:ℝ) := by linarith
  obtain ⟨φ,ψ,hφ,hψ,_,hm,hr⟩ := hpair n hn1
  obtain ⟨hφ2,_⟩ := hill_core_square_integrable hφ hq
  obtain ⟨hψ2,_⟩ := hill_core_square_integrable hψ hq
  have hres (u : ℝ → ℝ) (hu : HillCore u) : Integrable (fun t => (hillDifferential q u t-E*u t)^2) := by
    obtain ⟨v,w,hj,R,hR,hcut⟩ := hu
    have hc : Continuous u := continuous_iff_continuousAt.mpr fun t => (hj.1 t).continuousAt
    have he : hillDifferential q u = fun t => -w t-q t*u t := funext (hill_jet2_expression hj q)
    have hd : Continuous (hillDifferential q u) := by rw [he]; exact hj.2.2.neg.sub (hq.mul hc)
    apply hill_core_support_integrable ((hd.sub (continuous_const.mul hc)).pow 2)
    intro t ht
    obtain ⟨h1,_,h3⟩ := hcut t ht
    rw [he]
    simp [h1,h3]
  rw [integral_add hφ2 hψ2] at hm
  rw [integral_add (hres φ hφ) (hres ψ hψ)] at hr
  have hh := add_le_add (hb φ hφ) (hb ψ hψ)
  rw [hm,← mul_add] at hh
  have hfin : (1:ℝ)≤ C*(K/(n:ℝ)^2) := hh.trans (mul_le_mul_of_nonneg_left hr hC)
  have hsq : 0<(n:ℝ)^2 := by positivity
  have hbound : (n:ℝ)^2≤C*K := by
    have he : C*(K/(n:ℝ)^2)=C*K/(n:ℝ)^2 := by ring
    rw [he] at hfin
    simpa only [one_mul] using (le_div_iff₀ hsq).mp hfin
  nlinarith [sq_nonneg ((n:ℝ)-1)]

/-- Conditional transfer to a genuine operator spectrum. Both directions
of the remaining analytic bridge are explicit hypotheses, not axioms. -/
theorem hill_core_spectral_transfer {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (S : Set ℝ)
    (hres : ∀ E, E ∉ S → HillCoreCoercive q E)
    (hgap : ∀ E, 4<((hillPeriodicFrame q E L hL.ne' hq hp).y L+
      (hillPeriodicFrame q E L hL.ne' hq hp).r L)^2 → E ∉ S) :
    S={E | ((hillPeriodicFrame q E L hL.ne' hq hp).y L+
      (hillPeriodicFrame q E L hL.ne' hq hp).r L)^2≤4} := by
  ext E
  change E ∈ S ↔ _ ≤ 4
  constructor
  · intro h
    by_contra! hh
    exact hgap E hh h
  · intro h
    by_contra hn
    have hb := (hill_bloch_band_iff (hillPeriodicFrame q E L hL.ne' hq hp) hp).mpr h
    exact hill_core_band_not_coercive hL hq hb (hres E hn)

end SAP
#print axioms SAP.hill_core_cutoff_solution
#print axioms SAP.hill_core_normalized_pair
#print axioms SAP.hill_core_band_not_coercive
#print axioms SAP.hill_core_spectral_transfer
