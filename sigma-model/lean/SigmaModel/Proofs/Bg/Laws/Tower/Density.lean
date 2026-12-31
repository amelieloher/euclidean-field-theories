module

public import SigmaModel.Statements.Bg.Laws.CondTower

/-!
# Density identities for CondLawExteriorField, CondLawRotation and CondSeparated
Normalization commutes with pushforward and cancels a positive finite constant
(L203–L209, L239–L241, L4836, L5729–L5735).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.Bg.LawTower

theorem normalize_map {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (ν : Measure α) {T : α → γ} (hT : Measurable T) :
    (normalize ν).map T = normalize (ν.map T) := by
  rw [normalize, normalize, Measure.map_smul _ hT.aemeasurable,
    Measure.map_apply hT MeasurableSet.univ, Set.preimage_univ]

theorem map_withDensity_comp {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    {P : Measure α} {P' : Measure γ} {T : α → γ} (hT : MeasurePreserving T P P')
    {F : γ → ℝ≥0∞} (hF : Measurable F) :
    (P.withDensity (F ∘ T)).map T = P'.withDensity F := by
  ext s hs
  rw [Measure.map_apply hT.measurable hs, withDensity_apply _ (hT.measurable hs),
    withDensity_apply _ hs]
  exact hT.setLIntegral_comp_preimage hs hF

theorem normalize_smul {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {c : ℝ≥0∞} (h0 : c ≠ 0) (ht : c ≠ ∞) :
    normalize (c • ν) = normalize ν := by
  unfold normalize
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.mul_inv, smul_smul]
  · congr 1
    rw [mul_comm c⁻¹, mul_assoc, ENNReal.inv_mul_cancel h0 ht, mul_one]
  · exact Or.inl h0
  · exact Or.inl ht

end SigmaModel.Bg.LawTower
