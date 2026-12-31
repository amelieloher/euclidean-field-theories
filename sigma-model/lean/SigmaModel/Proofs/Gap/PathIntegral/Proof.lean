module

public import SigmaModel.Statements.Gap.PathParts
public import SigmaModel.Proofs.Del.StepIncrements.Path
public import SigmaModel.Proofs.Gap.Annulus.Mass
public import SigmaModel.Proofs.Gap.GoodRing.Disintegrate
public import SigmaModel.Proofs.Gap.PathIntegral.Marginals

/-!
# GapPathIntegral, P2:L6225–6228
Integrate the derivative along each Lipschitz path and use domination of the time marginals.
-/

public section

open MeasureTheory Set
open scoped ENNReal ENat

namespace SigmaModel.GapPathIntegral

open Compact Grad

private theorem sq_endpoint_change_le {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    {I : Finset X} {U : Set (Config X n)} (hU : IsOpen U) {g : Config X n → ℂ}
    (hg : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (normalizedExtension g) (ambientChart U))
    (γ : ℝ → Config X n) {C : ℝ} (hC : 0 ≤ C)
    (hin : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U)
    (hlip : ∀ x, LipschitzOnWith C.toNNReal (fun t => γ t x) (Icc 0 1))
    (hfixed : ∀ x ∉ I, ∀ t ∈ Icc (0 : ℝ) 1, γ t x = γ 0 x) :
    ENNReal.ofReal (‖g (γ 1) - g (γ 0)‖ ^ 2) ≤
      ∫⁻ t in Ioc (0 : ℝ) 1,
        ENNReal.ofReal ((I.card : ℝ) * C ^ 2 * ∑ x ∈ I, complexSiteSq g (γ t) x) := by
  have hspeed (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (x : X) :
      ‖(γ t x : Amb n) - (γ s x : Amb n)‖ ≤ C * |t - s| := by
    simpa only [Subtype.dist_eq, dist_eq_norm, Real.norm_eq_abs, Real.coe_toNNReal _ hC]
      using (hlip x).dist_le_mul t ht s hs
  have h := DelStepIncrements.sq_norm_sub_lip_path_le g U hU hg γ hin I hfixed C hC hspeed 0
  rw [norm_sub_rev]
  simpa [intervalIntegral.integral_const] using h

/-- Integration of the derivative along random Lipschitz paths, P2:L6225–6228. -/
theorem proof : GapPathIntegral.Stmt := by
  intro n R _ _ I U hU g _ hg S _ P _ y hy C hC hpaths M ν hM hdom
  let φ : Config (Site R R) n → ℝ≥0∞ :=
    fun q => ENNReal.ofReal ((I.card : ℝ) * C ^ 2 * ∑ x ∈ I, complexSiteSq g q x)
  have hφ : Measurable φ := by
    exact (measurable_const.mul (Finset.measurable_sum _ fun x _ =>
      GradPrefixPathCost.measurable_complexSiteSq g x)).ennreal_ofReal
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  have hμ : μ univ = 1 := by
    norm_num [μ, Measure.restrict_apply_univ, Real.volume_Ioc]
  have hmaps : ∀ᵐ t ∂μ, P.map (fun p => y (p, t)) ≤ ENNReal.ofReal M • ν :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht => hdom t (Ioc_subset_Icc_self ht)
  have hsite (x : Site R R) : Measurable fun q => ENNReal.ofReal (complexSiteSq g q x) :=
    (GradPrefixPathCost.measurable_complexSiteSq g x).ennreal_ofReal
  calc
    _ ≤ ∫⁻ p, ∫⁻ t, φ (y (p, t)) ∂μ ∂P :=
      lintegral_mono_ae (hpaths.mono fun p hp =>
        sq_endpoint_change_le hU hg (fun t => y (p, t)) hC hp.1 hp.2.1 hp.2.2)
    _ ≤ ENNReal.ofReal M * (∫⁻ q, φ q ∂ν) * μ univ :=
      lintegral_comp_sections_le hy hφ hmaps
    _ = _ := by
      have hφeq (q : Config (Site R R) n) :
          φ q = ENNReal.ofReal ((I.card : ℝ) * C ^ 2) *
            ∑ x ∈ I, ENNReal.ofReal (complexSiteSq g q x) := by
        dsimp only [φ]
        rw [ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_sum_of_nonneg (fun x _ => GradPrefixPathCost.complexSiteSq_nonneg g q x)]
      simp_rw [hφeq]
      rw [hμ, mul_one, lintegral_const_mul _ (Finset.measurable_sum _ fun x _ => hsite x),
        lintegral_finsetSum I (fun x _ => hsite x), ← mul_assoc, ← ENNReal.ofReal_mul hM]
      rw [show M * ((I.card : ℝ) * C ^ 2) = C ^ 2 * I.card * M by ring]

end SigmaModel.GapPathIntegral
