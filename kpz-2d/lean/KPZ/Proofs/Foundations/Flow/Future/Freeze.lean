module

public import KPZ.Statements.Foundations.FlowLaw
public import KPZ.Statements.Foundations.Kernel
import KPZ.Proofs.Foundations.Flow.Tools.HeightLaw
import KPZ.Proofs.Foundations.Locality.Series
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Freezing the initial height

Use the adapted versions from FlowBasic on the join of the future noise
sigma-algebras. Independence gives the product law of the start and the
sample read through that join. The versions agree for all periodic starts
on one full-measure event, which allows substitution on both sides.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace KPZ.Foundations

public theorem futureLaw_of (h : FlowBasic.Stmt) : FutureLaw.Stmt := by
  intro η d v l hd hv hdl hl Ω mΩ P _ m ξ hξ s H hH hper hind k t ht Φ hΦ
  let M := ⨆ i, noiseSigma (ξ i) (Set.Ici s ×ˢ Set.univ)
  let : MeasurableSpace Ω := mΩ
  have hM : M ≤ mΩ := iSup_le fun i => Regional.noiseSigma_le (hξ i).toIsWhiteNoise
  have hb (i : Fin m) (j : Fin k) := h η d v l hd hv hdl hl Ω P (ξ i) (hξ i) s (t i j) (ht i j)
  choose ψ hψ hψeq using fun i j => (hb i j).2.1
  let F : Height × Ω → ℝ≥0∞ := fun p => Φ (p.1, fun i j => ψ i j ((t i j, p.1), p.2))
  have hF : Measurable[(inferInstance : MeasurableSpace Height).prod M] F := by
    let : MeasurableSpace Ω := M
    apply hΦ.comp (measurable_fst.prodMk (measurable_pi_iff.2 fun i =>
      measurable_pi_iff.2 fun j => ?_))
    have hle : noiseSigma (ξ i) (Set.Icc s (t i j) ×ˢ Set.univ) ≤ M :=
      (Regional.noiseSigma_mono (Set.prod_mono Set.Icc_subset_Ici_self Set.Subset.rfl)).trans
        (le_iSup (fun i => noiseSigma (ξ i) (Set.Ici s ×ˢ Set.univ)) i)
    exact (hψ i j).comp ((measurable_const.prodMk measurable_fst).prodMk
      (measurable_snd.mono le_rfl hle))
  have he : ∀ᵐ ω ∂P, ∀ h₀ : Height, IsPeriodic l h₀ →
      Φ (h₀, fun i j => flow η d v (ξ i) s (t i j) h₀ ω) = F (h₀, ω) := by
    filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
      hψeq i j (t i j) ⟨ht i j, le_rfl⟩] with ω hω h₀ hh₀
    exact congrArg (fun z => Φ (h₀, z)) (funext fun i => funext fun j => hω i j h₀ hh₀)
  have hid : @Measurable Ω Ω mΩ M id := measurable_id'' hM
  have hi : @IndepFun Ω Height Ω mΩ inferInstance M H id P := by
    rw [@IndepFun_iff_Indep Ω Height Ω mΩ inferInstance M H id P, MeasurableSpace.comap_id]
    exact hind
  have hmap : @Measure.map Ω (Height × Ω) mΩ ((inferInstance : MeasurableSpace Height).prod M)
      (fun ω => (H ω, ω)) P = @Measure.prod Height Ω inferInstance M (P.map H)
        (@Measure.map Ω Ω mΩ M id P) :=
    (indepFun_iff_map_prod_eq_prod_map_map hH.aemeasurable
      (@Measurable.aemeasurable Ω Ω mΩ M id P hid)).1 hi
  have hp : ∀ᵐ h₀ : Height ∂P.map H, IsPeriodic l h₀ :=
    (ae_map_iff hH.aemeasurable (Tools.measurableSet_isPeriodic l)).2 hper
  calc
    _ = ∫⁻ ω, F (H ω, ω) ∂P := lintegral_congr_ae (by
      filter_upwards [he, hper] with ω hω hP using hω _ hP)
    _ = @lintegral (Height × Ω) ((inferInstance : MeasurableSpace Height).prod M)
        (@Measure.prod Height Ω inferInstance M (P.map H) (@Measure.map Ω Ω mΩ M id P)) F := by
      rw [← hmap]
      exact (@lintegral_map Ω (Height × Ω) mΩ ((inferInstance : MeasurableSpace Height).prod M)
        P F (fun ω => (H ω, ω)) hF (hH.prodMk hid)).symm
    _ = _ := by
      let : MeasurableSpace Ω := M
      have : IsProbabilityMeasure (@Measure.map Ω Ω mΩ M id P) :=
        (Measure.isProbabilityMeasure_map_iff hid.aemeasurable).2 inferInstance
      rw [lintegral_prod _ hF.aemeasurable]
      apply lintegral_congr_ae
      filter_upwards [hp] with h₀ hh₀
      exact (@lintegral_map Ω Ω mΩ M P (fun ω => F (h₀, ω)) id
        (hF.comp measurable_prodMk_left) hid).trans
        (@lintegral_congr_ae Ω mΩ P _ _ (he.mono fun ω hω => (hω _ hh₀).symm))

end KPZ.Foundations
