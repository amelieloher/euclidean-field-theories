module

public import SigmaModel.Proofs.Mob.Radial.Cells
public import SigmaModel.Proofs.Spin.Grouped.Lp

/-!
# Lp estimates under a lifted cell average
L5235–L5240 and L5263. Uniform moment bounds pass to a cell average
with no growth in the number of children.
-/

public section

namespace SigmaModel.MobRadialBounds

open MeasureTheory SpinGrouped SpinPredictionBounds
open scoped ENNReal NNReal

/-- A uniform moment bound is preserved by averaging a nonempty finite cell. -/
theorem cellMean_lp {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} {p : ℝ≥0} (hp : 1 ≤ p) {d : ℕ} (hd : 0 < d)
    (o : Lattice) (f : Lattice → Ω → E) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ x ∈ spinDescendants d o none, SpinLpLe μ p (f x) A) :
    SpinLpLe μ p (fun q => spinCellMean d o none (fun x => f x q)) A := by
  classical
  let S := spinDescendants d o none
  have hS : 0 < (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (SpinMeanProof.descendants_nonempty hd o none)
  have hs := lp_finsetSum hp (s := S) (fun _ _ => hA) h
  have hscale := lp_scale (inv_nonneg.mpr hS.le) hs
  have hEq : ((S.card : ℝ)⁻¹) * (∑ _x ∈ S, A) = A := by
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hS.ne', one_mul]
  rw [hEq] at hscale
  exact hscale

/-- A uniform bound on the lifted values gives the same bound for their average. -/
theorem cellMean_norm_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (hd : 0 < d) (o : Lattice) (f : Lattice → E) {A : ℝ}
    (_hA : 0 ≤ A) (h : ∀ x ∈ spinDescendants d o none, ‖f x‖ ≤ A) :
    ‖spinCellMean d o none f‖ ≤ A := by
  let S := spinDescendants d o none
  have hS : 0 < (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (SpinMeanProof.descendants_nonempty hd o none)
  change ‖(S.card : ℝ)⁻¹ • ∑ x ∈ S, f x‖ ≤ A
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (S.card : ℝ)⁻¹ * ∑ x ∈ S, A :=
      mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum h)) (by positivity)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hS.ne', one_mul]

theorem cellMean_measurable {Ω E : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (d : ℕ) (o : Lattice)
    (F : Lattice → Ω → E) (hF : ∀ x ∈ spinDescendants d o none, StronglyMeasurable (F x)) :
    StronglyMeasurable (fun q => spinCellMean d o none (fun x => F x q)) := by
  unfold spinCellMean
  dsimp only
  have h := Finset.stronglyMeasurable_sum (spinDescendants d o none) hF
  convert h.const_smul (((spinDescendants d o none).card : ℝ)⁻¹) using 1
  funext q
  simp

end SigmaModel.MobRadialBounds
