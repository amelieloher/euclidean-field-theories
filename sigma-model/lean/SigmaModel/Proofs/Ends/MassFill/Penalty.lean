module

public import SigmaModel.Proofs.Compact.Profiles.PenaltyBounds

/-! # Penalty bound with an additive error for CompactMassFill (P2:L1661–1664). -/

public section

namespace SigmaModel.CompactMassFill

open Compact

/-- A lower bound above a square-root threshold extends down to zero at a cost linear in
the penalty scale. -/
theorem penalty_lower_with_error (π : PassProfile 1 2) {c H δ t : ℝ}
    (hc : 0 ≤ c) (hH : 0 ≤ H) (hδ : 0 < δ) (ht : 0 ≤ t)
    (hlarge : H * Real.sqrt δ ≤ t →
      c * δ^(-1/4:ℝ) * t^p ≤ penalty (fun v => 1 - π.f v) δ t) :
    c * δ^(-1/4:ℝ) * t^p - c*H^p*δ ≤ penalty (fun v => 1 - π.f v) δ t := by
  by_cases h : H * Real.sqrt δ ≤ t
  · exact (sub_le_self _ (by positivity)).trans (hlarge h)
  · apply le_trans _ (CompactProfiles.penalty_nonneg π hδ)
    have hp := Real.rpow_le_rpow ht (le_of_not_ge h) (by norm_num [p] : 0 ≤ p)
    rw [Real.mul_rpow hH (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hδ.le] at hp
    have hh := mul_le_mul_of_nonneg_left hp (show 0 ≤ c*δ^(-1/4:ℝ) by positivity)
    have he : δ^(-1/4:ℝ) * δ^((1/2)*p) = δ := by
      rw [← Real.rpow_add hδ, show (-1/4:ℝ) + (1/2)*p = 1 by norm_num [p],
        Real.rpow_one]
    calc
      _ ≤ c * δ^(-1/4:ℝ) * (H^p * δ^((1/2)*p)) - c*H^p*δ :=
        sub_le_sub_right hh _
      _ = 0 := by linear_combination c*H^p*he

end SigmaModel.CompactMassFill
