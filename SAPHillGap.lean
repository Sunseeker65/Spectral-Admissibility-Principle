module
public import SAPHillSchur
@[expose] public section
open Set Filter MeasureTheory
open scoped Topology MeasureTheory
namespace SAP

/-! S018: actual uniform inverse estimate on the concrete core in every
hyperbolic gap. No assumption of a closed operator spectrum is used. -/

theorem hill_core_shifted_source {q y : ℝ → ℝ} {E : ℝ}
    (hq : Continuous q) (hy : HillCore y) :
    Continuous (fun s => hillDifferential q y s-E*y s) ∧
      ∃ R : ℝ, 0<R ∧ ∀ s, R ≤ |s| → hillDifferential q y s-E*y s=0 := by
  obtain ⟨hc,S,hS,hcut⟩ := hill_core_image hy hq
  obtain ⟨p,j,h,R,hR,hy0⟩ := hy
  have hyc : Continuous y := continuous_iff_continuousAt.mpr fun t => (h.1 t).continuousAt
  refine ⟨hc.sub (continuous_const.mul hyc),max S R,hS.trans_le (le_max_left _ _),?_⟩
  intro s hs
  rw [hcut s ((le_max_left S R).trans hs), (hy0 s ((le_max_right S R).trans hs)).1]
  ring

theorem hill_gap_core_coercive {q : ℝ → ℝ} {E L : ℝ}
    (F : HillFrame q E) (hq : Continuous q) (hp : Function.Periodic q L)
    (hL : 0<L) (hgap : 4<(F.y L+F.r L)^2) : HillCoreCoercive q E := by
  obtain ⟨u,v,z,r,W,a,C,hu,hz,hW,ha,hC,hw,hr,hc⟩ :=
    hill_hyperbolic_integrable_kernel F hp hL hgap
  let M : ℝ := 2*C/a+1
  have hM : 0<M := by dsimp [M]; positivity
  have hle : 2*C/a≤M := by dsimp [M]; linarith
  have huc : Continuous u := continuous_iff_continuousAt.mpr fun t => (hu.1 t).continuousAt
  have hzc : Continuous z := continuous_iff_continuousAt.mpr fun t => (hz.1 t).continuousAt
  have hj := hill_green_joint_continuous huc hzc W
  refine ⟨M^2,sq_nonneg M,?_⟩
  intro y hy
  obtain ⟨hf,R,_,hf0⟩ := hill_core_shifted_source (E := E) hq hy
  have hh := hill_schur_compact_source hM hj hf hf0
    (fun t => ⟨(hr t).1,(hr t).2.trans hle⟩)
    (fun s => ⟨(hc s).1,(hc s).2.trans hle⟩)
  have he := hill_green_action_core_left_inverse hq hu hz hW hw hy
  have hh' := hh.2
  rw [he] at hh'
  exact hh'

end SAP
#print axioms SAP.hill_core_shifted_source
#print axioms SAP.hill_gap_core_coercive
