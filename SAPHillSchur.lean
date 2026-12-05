module
public import SAPHillSpectralCore
@[expose] public section
open Set Filter MeasureTheory
open scoped Topology MeasureTheory
namespace SAP

/-! S017: discharge the Schur product-integrability and measurability
conditions for the concrete Green kernel and continuous compact sources. -/

theorem hill_green_joint_continuous {u z : ℝ → ℝ} (hu : Continuous u)
    (hz : Continuous z) (W : ℝ) :
    Continuous (Function.uncurry (hillGreenKernel u z W)) := by
  have he : Function.uncurry (hillGreenKernel u z W) =
      fun p : ℝ × ℝ => u (max p.1 p.2)*z (min p.1 p.2)/W := by
    funext p
    change hillGreenKernel u z W p.1 p.2 = _
    by_cases h : p.2 ≤ p.1
    · rw [hillGreenKernel,ite_eq_left h,max_eq_left h,min_eq_right h]
    · have hh : p.1 ≤ p.2 := le_of_lt (lt_of_not_ge h)
      rw [hillGreenKernel,ite_eq_right h,max_eq_right hh,min_eq_left hh,mul_comm (z p.1) (u p.2)]
  rw [he]
  exact ((hu.comp (continuous_fst.max continuous_snd)).mul
    (hz.comp (continuous_fst.min continuous_snd))).div_const W

theorem hill_schur_product_integrable {K : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {M : ℝ}
    (hK : Continuous (Function.uncurry K)) (hf : Continuous f)
    (hfs : Integrable (fun s => f s^2))
    (hc : ∀ s, Integrable (fun t => K t s))
    (hb : ∀ s, (∫ t, |K t s|) ≤ M) :
    Integrable (Function.uncurry (fun t s => |K t s| * f s^2)) (volume.prod volume) := by
  let g : ℝ × ℝ → ℝ := fun p => |K p.1 p.2| * f p.2^2
  have hg : Continuous g := hK.abs.mul ((hf.comp continuous_snd).pow 2)
  have hm : AEStronglyMeasurable g ((volume : Measure ℝ).prod volume) := hg.measurable.aestronglyMeasurable
  change Integrable g (volume.prod volume)
  apply (integrable_prod_iff' hm).2
  refine ⟨Eventually.of_forall fun s => (hc s).abs.mul_const (f s^2), ?_⟩
  have hnorm : (fun s : ℝ => ∫ t : ℝ, ‖g (t,s)‖) =
      fun s => (∫ t, |K t s|)*f s^2 := by
    funext s
    calc
      _ = ∫ t, |K t s| * f s^2 := by
        apply integral_congr_ae
        exact Eventually.of_forall fun t => by
          dsimp [g]
          rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
      _ = _ := by rw [integral_mul_const]
  have hmeas : AEStronglyMeasurable (fun s : ℝ => ∫ t : ℝ, ‖g (t,s)‖) volume := by
    have hh : AEStronglyMeasurable (fun p : ℝ × ℝ => ‖g (p.2,p.1)‖)
        ((volume : Measure ℝ).prod volume) :=
      ((hg.comp (continuous_snd.prodMk continuous_fst)).norm).measurable.aestronglyMeasurable
    exact hh.integral_prod_right'
  apply (hfs.const_mul M).mono' hmeas
  exact Eventually.of_forall fun s => by
    change ‖(fun x : ℝ => ∫ t : ℝ, ‖g (t,x)‖) s‖ ≤ M * f s^2
    rw [hnorm]
    have hn : 0 ≤ (∫ t, |K t s|) := integral_nonneg fun t => abs_nonneg (K t s)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hn (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hb s) (sq_nonneg _)

theorem hill_schur_compact_source {K : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {M R : ℝ}
    (hM : 0<M) (hK : Continuous (Function.uncurry K)) (hf : Continuous f)
    (hcut : ∀ s, R ≤ |s| → f s=0)
    (hr : ∀ t, Integrable (K t) ∧ (∫ s, |K t s|)≤M)
    (hc : ∀ s, Integrable (fun t => K t s) ∧ (∫ t, |K t s|)≤M) :
    Integrable (fun t => (hillGreenAction K f t)^2) ∧
      (∫ t, (hillGreenAction K f t)^2) ≤ M^2*(∫ s, f s^2) := by
  have hfs : Integrable (fun s => f s^2) :=
    hill_core_support_integrable (hf.pow 2) (R := R) (fun s hs => by simp [hcut s hs])
  have hrow (t : ℝ) : Continuous (K t) := hK.comp (continuous_const.prodMk continuous_id)
  have h1 (t : ℝ) : Integrable (fun s => K t s*f s) :=
    hill_core_support_integrable ((hrow t).mul hf) (R := R) (fun s hs => by simp [hcut s hs])
  have h2 (t : ℝ) : Integrable (fun s => |K t s| * f s^2) :=
    hill_core_support_integrable ((hrow t).abs.mul (hf.pow 2)) (R := R) (fun s hs => by simp [hcut s hs])
  have hprod := hill_schur_product_integrable hK hf hfs (fun s => (hc s).1) (fun s => (hc s).2)
  have hj : AEStronglyMeasurable (Function.uncurry (fun t s => K t s*f s))
      ((volume : Measure ℝ).prod volume) :=
    (hK.mul (hf.comp continuous_snd)).measurable.aestronglyMeasurable
  have hy : AEStronglyMeasurable (hillGreenAction K f) volume := hj.integral_prod_right'
  exact hill_schur_full_line hM hfs (fun t => (hr t).1) h1 h2
    (fun t => (hr t).2) (fun s => (hc s).2) hprod (hy.pow 2)

end SAP
#print axioms SAP.hill_green_joint_continuous
#print axioms SAP.hill_schur_product_integrable
#print axioms SAP.hill_schur_compact_source
