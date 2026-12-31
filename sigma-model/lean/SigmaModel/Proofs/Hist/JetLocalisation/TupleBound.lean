module

public import SigmaModel.Proofs.Hist.JetLocalisation.PartitionBound
import SigmaModel.Proofs.JoinCont.CompressCollar.Field

/-!
# Comparison of insertion factors

P2:L2262–2268. Bounding the exponential at both endpoints keeps the inverse drop
in the difference estimate.
-/

public section

namespace SigmaModel.HistoryJetLocalisation

open HistoryInsertionSmallness

theorem insertion_factor_sub_le {a a' c U V W D δ L p : ℝ}
    (ha : a ≤ c) (ha' : a' ≤ c) (hδ : 0 ≤ δ) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hUV : |U - V| ≤ D * (9 * δ)) (hV : |V| ≤ D)
    (haδ : |a - a'| ≤ L * δ) (hp : Real.exp c * |W| ≤ p) :
    |Real.exp a * U * W - Real.exp a' * V * W| ≤ D * (9 + L) * δ * p := by
  have hexp := JoinContCompressCollar.abs_exp_sub_exp_le ha ha'
  have hmul : |Real.exp a * (U - V)| ≤ Real.exp c * (D * (9 * δ)) := by
    rw [abs_mul, Real.abs_exp]
    exact mul_le_mul (Real.exp_le_exp.mpr ha) hUV (abs_nonneg _) (Real.exp_nonneg _)
  have hmul' : |(Real.exp a - Real.exp a') * V| ≤ Real.exp c * (L * δ) * D := by
    rw [abs_mul]
    exact mul_le_mul (hexp.trans (mul_le_mul_of_nonneg_left haδ (Real.exp_nonneg _)))
      hV (abs_nonneg _) (by positivity)
  have he : Real.exp a * U * W - Real.exp a' * V * W =
      (Real.exp a * (U - V) + (Real.exp a - Real.exp a') * V) * W := by ring
  rw [he, abs_mul]
  calc
    _ ≤ (Real.exp c * (D * (9 * δ)) + Real.exp c * (L * δ) * D) * |W| :=
      mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add hmul hmul'))
        (abs_nonneg _)
    _ = D * (9 + L) * δ * (Real.exp c * |W|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

end SigmaModel.HistoryJetLocalisation
