module

public import SigmaModel.Proofs.Cost.PathLength.Energy

/-!
# Homogeneous angular power bound for CostPathMoments (L5055–L5059)
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace SigmaModel.CostPathMoments

open FormCalc CostPathLength

/-- The upper directional speed estimate for an arbitrary horizontal matrix. -/
theorem power_projection (n : ℕ) (hn : 3 ≤ n) (p : ℝ) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ι : Type) [Fintype ι] [Nonempty ι],
      ∀ (e : Sph n) (v : ι → Sph n) (α : ℝ), 1 / 2 ≤ α → α ≤ 1 →
      ∀ A : Matrix (Fin n) (Fin n) ℝ, A.transpose = -A → horizontalPart e A = A →
      (Fintype.card ι : ℝ)⁻¹ *
        (∑ x, (Real.sqrt (soNormSq (horizontalPart (v x) A)) / Real.sqrt α) ^ p)
        ≤ (Real.sqrt (soNormSq A)) ^ p * (1 + C * directionError e v α) := by
  obtain ⟨C, hC, hs⟩ := CostAngleSpeed.proof n hn p hp
  refine ⟨C, hC, ?_⟩
  intro ι _ _ e v α ha ha' A hA hh
  by_cases hz : soNormSq A = 0
  · simp [soNormSq_eq_zero A hz, horizontalPart, soNormSq, Real.zero_rpow (by linarith :
      p ≠ 0)]
  have hN : 0 < soNormSq A := lt_of_le_of_ne (soNormSq_nonneg A) (Ne.symm hz)
  let r := Real.sqrt (soNormSq A)
  have hr : 0 < r := Real.sqrt_pos.mpr hN
  obtain ⟨hsk, hhor, hunit⟩ := normalize_rotation e A hA hh hN
  have h := hs ι e v α ha ha' (r⁻¹ • A) hsk hhor hunit
  have he (x : ι) : Real.sqrt (soNormSq (horizontalPart (v x) A)) =
      r * ‖Matrix.toEuclideanLin (r⁻¹ • A) (v x : Amb n)‖ := by
    have hsq := (PinProjections.proof n (v x) (r⁻¹ • A) hsk).2.2.2.2.2.1
    rw [horizontal_smul, soNormSq_smul] at hsq
    have hroot := congrArg Real.sqrt hsq
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_inv,
      abs_of_pos hr, Real.sqrt_sq (norm_nonneg _)] at hroot
    rw [← hroot, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  simp only [he, mul_div_assoc, Real.mul_rpow hr.le (div_nonneg (norm_nonneg _)
    (Real.sqrt_nonneg _)), ← Finset.mul_sum]
  rw [← mul_assoc, mul_comm (Fintype.card ι : ℝ)⁻¹, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hr.le _)
  exact sub_le_iff_le_add.mp ((le_abs_self _).trans h) |>.trans_eq (add_comm ..)

end SigmaModel.CostPathMoments
