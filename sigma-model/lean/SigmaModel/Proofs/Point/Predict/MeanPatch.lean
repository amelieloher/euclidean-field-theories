module

public import SigmaModel.Proofs.Point.Predict.DualPatch
public import SigmaModel.Proofs.Point.Predict.Transfer
public import SigmaModel.Proofs.Point.Predict.MeanMoment

/-! Local scalar norm test for PointPredictionMean, L7689–L7694. -/

public section

namespace SigmaModel.PointPredictAux

open MeasureTheory
open scoped ENNReal

noncomputable section

@[expose] def meanPatch {n l m : ℕ} {cell : Finset (Site 0 0)}
    (hc : cell ⊆ square (0 : Site 0 0) m) (Z : ℝ)
    (P : Config (square (0 : Site 0 0) m) n → Tensor n l)
    (q : Config (square (0 : Site 0 0) m) n) : Tensor n l :=
  ((cell.card : ℝ) * Z)⁻¹ •
      ∑ v : cell, harmonic l (q ⟨v, hc v.2⟩ : Amb n) - P q

theorem meanPatch_measurable {n l m : ℕ} (hn : 2 ≤ n)
    {cell : Finset (Site 0 0)} (hc : cell ⊆ square (0 : Site 0 0) m) (Z : ℝ)
    {P : Config (square (0 : Site 0 0) m) n → Tensor n l} (hP : Measurable P) :
    Measurable (meanPatch hc Z P) := by
  apply Measurable.sub _ hP
  have hs : Measurable (fun q : Config (square (0 : Site 0 0) m) n =>
      ∑ v : cell, harmonic l (q ⟨v, hc v.2⟩ : Amb n)) :=
    Finset.measurable_sum _ fun v _ =>
      (SpinGrouped.harmonic_continuous_sphere (n := n) (l := l) hn).measurable.comp
        (measurable_pi_apply (⟨v, hc v.2⟩ : square (0 : Site 0 0) m))
  exact hs.const_smul (((cell.card : ℝ) * Z)⁻¹)

theorem meanPatch_bounded {n l m : ℕ} {cell : Finset (Site 0 0)}
    (hc : cell ⊆ square (0 : Site 0 0) m) (Z : ℝ)
    {P : Config (square (0 : Site 0 0) m) n → Tensor n l}
    (hP : ∃ C : ℝ, ∀ q, ‖P q‖ ≤ C) :
    ∃ C : ℝ, ∀ q, ‖meanPatch hc Z P q‖ ≤ C := by
  obtain ⟨C, hC⟩ := hP
  refine ⟨|((cell.card : ℝ) * Z)⁻¹| * cell.card + C, fun q => ?_⟩
  unfold meanPatch
  refine (norm_sub_le _ _).trans (add_le_add ?_ (hC q))
  rw [norm_smul, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (norm_sum_le _ _).trans (by
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset cell))
      (fun v _ => norm_harmonic_le l (q ⟨v, hc v.2⟩ : Amb n)))

theorem meanPatch_read {n l m R : ℕ} {cell : Finset (Site 0 0)}
    (hc : cell ⊆ square (0 : Site 0 0) m) (Z : ℝ)
    (P : Config (square (0 : Site 0 0) m) n → Tensor n l) (o : Site R R)
    (q : Config (Site R R) n) :
    meanPatch hc Z P (fun y => q (o + toTorus R y)) =
      ((cell.card : ℝ) * Z)⁻¹ • ∑ v ∈ cell, harmonic l (q (o + toTorus R v) : Amb n) -
        P (fun y => q (o + toTorus R y)) := by
  unfold meanPatch
  congr 2
  exact Finset.sum_attach cell (fun v => harmonic l (q (o + toTorus R v) : Amb n))

end

end SigmaModel.PointPredictAux
