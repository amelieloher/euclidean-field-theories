module

public import SigmaModel.Proofs.Drift.FiniteSide.PolyGram

/-!
# Absolute polynomial coefficient budgets for `DriftFiniteSide`

L2664–L2666. The summability proof is adapted from the same
repository, `SigmaModel/Proofs/Drift/TorusIntegrals/Energy.lean`.

-/

public section

namespace SigmaModel.DriftFiniteSide

private theorem weight_one_le {σ : ℝ} (hσ : 0 ≤ σ) (x : Site 0 0) :
    1 ≤ polyWeight σ x := by
  unfold polyWeight
  have hs := Real.sqrt_nonneg (sqNorm x)
  have ha : 1 ≤ (1 + √(sqNorm x)) ^ 3 := one_le_pow₀ (by linarith)
  have hb := Real.one_le_exp (mul_nonneg hσ hs)
  exact one_le_mul_of_one_le_of_one_le ha hb

theorem poly_coef_summable {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ}
    (ha : CoefBound a σ C) (p : ℕ × ℕ) (hp : p ∈ polyOrders) :
    Summable (fun r => |a p.1 p.2 r|) ∧
      Summable (fun r => |a p.1 p.2 r * affineSubtraction r|) := by
  obtain ⟨hσ, hb⟩ := ha p hp
  have hw (r : Fin p.2 → Site 0 0 × Site 0 0) :
      1 ≤ ∏ i, polyWeight (σ p.1 p.2) (r i).1 * polyWeight (σ p.1 p.2) (r i).2 := by
    exact Finset.one_le_prod₀ fun i _ =>
      one_le_mul_of_one_le_of_one_le (weight_one_le hσ.le _) (weight_one_le hσ.le _)
  let W (r : Fin p.2 → Site 0 0 × Site 0 0) :=
    if p.2 = 1 then
      (∑ i, |dispInner (r i).1 (r i).2|) * polyWeight (σ p.1 p.2) (1, 0) ^ 2 else 0
  have haff (r : Fin p.2 → Site 0 0 × Site 0 0) : |affineSubtraction r| ≤ W r := by
    by_cases h : p.2 = 1
    · simp only [affineSubtraction, W, h, ite_true]
      have hb' : 1 ≤ polyWeight (σ p.1 p.2) (1, 0) ^ 2 :=
        one_le_pow₀ (weight_one_le hσ.le _)
      refine (show |∑ i, dispInner (r i).1 (r i).2| ≤ ∑ i, |dispInner (r i).1 (r i).2|
        by simpa only [Real.norm_eq_abs] using
          (norm_sum_le (s := Finset.univ) (fun i => dispInner (r i).1 (r i).2))).trans ?_
      exact le_mul_of_one_le_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (by simpa only [h] using hb')
    · simp [affineSubtraction, W, h]
  have hfirst (r : Fin p.2 → Site 0 0 × Site 0 0) :
      1 ≤ (∏ i, polyWeight (σ p.1 p.2) (r i).1 * polyWeight (σ p.1 p.2) (r i).2) + W r :=
    (hw r).trans (le_add_of_nonneg_right ((abs_nonneg _).trans (haff r)))
  have hsecond (r : Fin p.2 → Site 0 0 × Site 0 0) :
      |affineSubtraction r| ≤
        (∏ i, polyWeight (σ p.1 p.2) (r i).1 * polyWeight (σ p.1 p.2) (r i).2) + W r :=
    (haff r).trans (le_add_of_nonneg_left (zero_le_one.trans (hw r)))
  constructor
  · refine summable_of_sum_le (c := C) (fun _ => abs_nonneg _) fun S => ?_
    refine (Finset.sum_le_sum fun r _ => ?_).trans (hb S)
    exact le_mul_of_one_le_right (abs_nonneg _) (hfirst r)
  · refine summable_of_sum_le (c := C) (fun _ => abs_nonneg _) fun S => ?_
    refine (Finset.sum_le_sum fun r _ => ?_).trans (hb S)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hsecond r) (abs_nonneg _)

end SigmaModel.DriftFiniteSide
