module

public import SigmaModel.Proofs.Exp.FarPrediction.Moments

/-! Absolute row errors caused by truncation in `FarPrediction` (L1378–L1384). -/

public section

namespace SigmaModel.FarPrediction

/-- The discarded part of an exponentially weighted row has a small absolute sum. -/
theorem discard_row {I : Type} (a s : ℝ) (ha : 0 < a) (f t : I → ℝ)
    (hs : Summable (fun i => Real.exp (a * t i) * |f i|))
    {B : ℝ} (hB : (∑' i, Real.exp (a * t i) * |f i|) ≤ B)
    (keep : I → Prop) [DecidablePred keep] (ht : ∀ i, ¬ keep i → s ≤ t i) :
    Summable (fun i => |f i - (if keep i then f i else 0)|) ∧
      (∑' i, |f i - (if keep i then f i else 0)|) ≤ B * Real.exp (-a * s) := by
  have hle (i : I) : |f i - (if keep i then f i else 0)| ≤
      Real.exp (-a * s) * (Real.exp (a * t i) * |f i|) := by
    split_ifs with h
    · simp
      positivity
    · rw [sub_zero, ← mul_assoc, ← Real.exp_add]
      exact le_mul_of_one_le_left (abs_nonneg _)
        (Real.one_le_exp (by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr (ht i h))]))
  have hmajor := hs.mul_left (Real.exp (-a * s))
  have hsum := hmajor.of_nonneg_of_le (fun _ => abs_nonneg _) hle
  refine ⟨hsum, (hsum.tsum_le_tsum hle hmajor).trans ?_⟩
  rw [tsum_mul_left, mul_comm B]
  exact mul_le_mul_of_nonneg_left hB (Real.exp_nonneg _)

/-- The same estimate applies to the folded difference of the full and cut rows. -/
theorem fold_discard {I J : Type} (p : I → J) (a s : ℝ) (ha : 0 < a) (f t : I → ℝ)
    (hs : Summable (fun i => Real.exp (a * t i) * |f i|))
    (hf : Summable (fun i => |f i|))
    {B : ℝ} (hB : (∑' i, Real.exp (a * t i) * |f i|) ≤ B)
    (keep : I → Prop) [DecidablePred keep] (ht : ∀ i, ¬ keep i → s ≤ t i) :
    Summable (fun y => |(∑' i : {i // p i = y}, f i) -
      ∑' i : {i // p i = y}, if keep i then f i else 0|) ∧
    (∑' y, |(∑' i : {i // p i = y}, f i) -
      ∑' i : {i // p i = y}, if keep i then f i else 0|) ≤ B * Real.exp (-a * s) := by
  let g (i : I) := if keep i then f i else 0
  have hg : Summable (fun i => |g i|) :=
    hf.of_nonneg_of_le (fun _ => abs_nonneg _) fun i => by
      unfold g
      split_ifs <;> simp
  obtain ⟨h, h'⟩ := discard_row a s ha f t hs hB keep ht
  have hfold := fold_moments p (v := fun _ => 1) (fun _ => zero_le_one) h
    (by simpa only [mul_one] using h)
  have he (y : J) : (∑' i : {i // p i = y}, f i) - (∑' i : {i // p i = y}, g i) =
      (∑' i : {i // p i = y}, (f i - g i)) := by
    have hfs : Summable (fun i : {i // p i = y} => ‖f i‖) := by
      simp only [Real.norm_eq_abs]
      exact hf.subtype _
    have hgs : Summable (fun i : {i // p i = y} => ‖g i‖) := by
      simp only [Real.norm_eq_abs]
      exact hg.subtype _
    exact (hfs.of_norm.tsum_sub hgs.of_norm).symm
  change Summable (fun y => |(∑' i : {i // p i = y}, f i) -
    (∑' i : {i // p i = y}, g i)|) ∧
    (∑' y, |(∑' i : {i // p i = y}, f i) - (∑' i : {i // p i = y}, g i)|) ≤ _
  simp_rw [he]
  simp only [mul_one] at hfold
  exact ⟨hfold.1, hfold.2.trans h'⟩

end SigmaModel.FarPrediction
