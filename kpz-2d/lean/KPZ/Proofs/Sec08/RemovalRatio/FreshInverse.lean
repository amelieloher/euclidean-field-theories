module

public import KPZ.Statements.Sec08.Moments
import KPZ.Proofs.Sec08.RemovalRatio.FrozenMoments

/-!
# Applying inverse moments after freezing

Transfer the inverse moment inequality to a regional weight version under a
deterministic prior, as used in Steps 3 and 4 of the proof of Lemma 8.5.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Removal

/-- The inverse moment bound of Lemma 8.4 also applies to the regional version
of a mass with a deterministic prior. -/
public theorem ratio_fresh_inverse (hInv : Moments.partInverse.Stmt)
    {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞},
      0 < d → 0 < v → ENNReal.ofReal d ≤ l →
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {ξ : NoiseSpace l → Ω → ℝ}, IsRegularWhiteNoise l ξ P →
      ∀ {I : Set ℝ} {s t : ℝ}, s < t → MeasurableSet I →
      ∀ (μ : Measure Path) [IsProbabilityMeasure μ],
      ∀ {W : Path × Ω → ℝ≥0∞}, Measurable W →
      (∀ X, (fun ω => W (X, ω)) =ᵐ[P]
        fun ω => ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) X ω)) →
      (∫⁻ ω, (∫⁻ X, W (X, ω) ∂μ) ^ (-p) ∂P) ≤
        ENNReal.ofReal C * (∫⁻ ω, (∫⁻ X, W (X, ω) ∂μ) ^ 2 ∂P) ^ C := by
  obtain ⟨C, hC, hi⟩ := hInv p hp
  refine ⟨C, hC, ?_⟩
  intro η d v l hd hv hdl Ω _ P _ ξ hξ I s t hst hI μ _ W hW hWfix
  have he := ratio_freshMass_ae_lawMass hξ.toIsWhiteNoise η hd hv.le
    ((ENNReal.ofReal_pos.2 hd).trans_le hdl) μ hI hW hWfix
  rw [lintegral_congr_ae (he.mono fun ω hω => congrArg (· ^ (-p)) hω),
    lintegral_congr_ae (he.mono fun ω hω => congrArg (· ^ (2 : ℕ)) hω)]
  simpa only [ENNReal.rpow_ofNat] using hi η d v l hd hv hdl Ω P ξ hξ I s t hst hI μ inferInstance

end KPZ.Removal
