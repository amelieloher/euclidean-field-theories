module

public import SigmaModel.Defs.Scales
import SigmaModel.Proofs.Bg.Lattice.GreenBounds.DyadicSums

/-! Dyadic comparison sides for `MassLocalPeriod`, L6209–L6212 and L6257. -/

public section

namespace SigmaModel.MassLocalPeriod

open Real

/-- A legal power-of-two side within a factor of square root two. -/
theorem nearby_dyadic {R : ℕ} (hR : 3 ≤ R) :
    ∃ P : ℕ, 3 ≤ P ∧ IsDyadic P ∧ (R : ℝ) / sqrt 2 ≤ P ∧
      (P : ℝ) ≤ sqrt 2 * R := by
  have hs : 0 < sqrt (2 : ℝ) := by positivity
  have hsq := sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs2 : sqrt (2 : ℝ) < 3 / 2 := by nlinarith
  have hr : (3 : ℝ) ≤ R := by exact_mod_cast hR
  have hr3 : 2 < (R : ℝ) / sqrt 2 := (lt_div_iff₀ hs).2 (by linarith)
  obtain ⟨d, hlo, hup, _⟩ :=
    Bg.GreenBounds.exists_dyadic_upper ((R : ℝ) / sqrt 2) (by linarith)
  have he : 2 * ((R : ℝ) / sqrt 2) = sqrt 2 * R := by
    rw [← mul_div_assoc, div_eq_iff hs.ne']
    nlinarith only [congrArg (fun x : ℝ => x * (R : ℝ)) hsq]
  refine ⟨2 ^ d, ?_, ⟨d, rfl⟩, ?_, ?_⟩
  · have h : 2 < (2 ^ d : ℕ) := by exact_mod_cast hr3.trans_le hlo
    omega
  · exact_mod_cast hlo
  · exact_mod_cast hup.trans_eq he

/-- The smaller of two powers of two divides the larger. -/
theorem dyadic_dvd {s t : ℕ} (hs : IsDyadic s) (ht : IsDyadic t) (hle : s ≤ t) :
    s ∣ t := by
  obtain ⟨i, rfl⟩ := hs
  obtain ⟨j, rfl⟩ := ht
  exact pow_dvd_pow 2 ((pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp hle)

end SigmaModel.MassLocalPeriod
