module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Error in the rescaled drift multiplier

On the annulus in paper line 4950, the inverse wave variance is of order
`|p|²`. Dividing by the response coefficient and multiplying by `R²`
therefore gives the weighted multiplier estimate used in line 4958.
-/

namespace Phi44.Proofs

/-- Turn the two relative symbol estimates into the variance-weighted
squared multiplier error for one mode of the slow sum. -/
public theorem ou_scaled_drift_multiplier_le {η ν α nInv p R a κ ε : ℝ}
    (hη : 0 < η) (hν : 0 < ν) (hα : 1 ≤ α) (hκ : 0 < κ)
    (hp : 0 < p) (hR : 0 < R) (hε : 0 ≤ ε)
    (hband : R * p ≤ a⁻¹) (hLower : κ * p ^ 2 ≤ nInv)
    (hSym : |nInv - ν * p ^ 2| ≤ ε * p ^ 2)
    (hMob : |α - η⁻¹| ≤ ε) :
    (η * ν * (R * p) ^ 2 - R ^ 2 * nInv / α) ^ 2 * nInv⁻¹ ≤
      (ε * (1 + η * ν) / a) ^ 2 / κ * R ^ 2 := by
  have hαp : 0 < α := zero_lt_one.trans_le hα
  have hInv : 0 < nInv := (by positivity : 0 < κ * p ^ 2).trans_le hLower
  have hMob' : |η - α⁻¹| ≤ η * ε := by
    have he : η - α⁻¹ = η * (α - η⁻¹) / α := by field_simp [hη.ne', hαp.ne']
    rw [he, abs_div, abs_mul, abs_of_pos hη, abs_of_pos hαp]
    exact (div_le_self (mul_nonneg hη.le (abs_nonneg _)) hα).trans
      (mul_le_mul_of_nonneg_left hMob hη.le)
  have he : η * ν * (R * p) ^ 2 - R ^ 2 * nInv / α =
      R ^ 2 * ((η - α⁻¹) * (ν * p ^ 2) + (ν * p ^ 2 - nInv) / α) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  have hErr : |η * ν * (R * p) ^ 2 - R ^ 2 * nInv / α| ≤ (R * p) ^ 2 * (ε * (1 + η * ν)) := by
    rw [he, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hh : |(η - α⁻¹) * (ν * p ^ 2) + (ν * p ^ 2 - nInv) / α| ≤
        p ^ 2 * (ε * (1 + η * ν)) := by
      refine (abs_add_le ..).trans ?_
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ν * p ^ 2), abs_div, abs_of_pos hαp,
        abs_sub_comm (ν * p ^ 2)]
      have hfirst := mul_le_mul_of_nonneg_right hMob' (by positivity : 0 ≤ ν * p ^ 2)
      have hsecond := (div_le_self (abs_nonneg (nInv - ν * p ^ 2)) hα).trans hSym
      exact (add_le_add hfirst hsecond).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left hh (sq_nonneg R)).trans_eq (by ring)
  have hBandSq : (R * p) ^ 2 ≤ (a⁻¹) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hR.le hp.le) hband 2
  calc
    _ ≤ ((R * p) ^ 2 * (ε * (1 + η * ν))) ^ 2 * (κ * p ^ 2)⁻¹ := by
      exact mul_le_mul (sq_le_sq.mpr (hErr.trans_eq (abs_of_nonneg (by positivity)).symm))
        (inv_anti₀ (by positivity) hLower) (inv_nonneg.mpr hInv.le) (sq_nonneg _)
    _ = (R * p) ^ 2 * ((ε * (1 + η * ν)) ^ 2 / κ * R ^ 2) := by field_simp [hκ.ne', hp.ne']
    _ ≤ (a⁻¹) ^ 2 * ((ε * (1 + η * ν)) ^ 2 / κ * R ^ 2) :=
      mul_le_mul_of_nonneg_right hBandSq (by positivity)
    _ = _ := by ring

end Phi44.Proofs
