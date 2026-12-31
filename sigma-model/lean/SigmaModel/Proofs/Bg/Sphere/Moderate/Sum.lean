module

public import SigmaModel.Statements.Bg.Sphere.DerivativeBounds

/-!
# ModerateSum

Summation over the support controlled at L4016–L4020.


-/

public section

namespace SigmaModel.Bg

theorem ModerateSum.proof : ModerateSum.Stmt := by
  intro T O V W _ _ _ _ b U A k hb hU s F hs hF
  refine ⟨fun o t => ContDiffOn.sum fun a _ => hF.1 o ⟨t, a⟩, fun r => ?_⟩
  obtain ⟨e, he⟩ := hF.2 r
  refine ⟨k + e, fun o => ?_⟩
  obtain ⟨C, hC, hCb⟩ := he o
  obtain ⟨K, hK⟩ := hs o
  refine ⟨max 1 K * C, mul_pos (zero_lt_one.trans_le (le_max_left _ _)) hC, fun t v hv => ?_⟩
  have hb0 : 0 ≤ b t := zero_le_one.trans (hb t)
  rw [iteratedFDerivWithin_fun_sum_apply (hU t).uniqueDiffOn hv
    fun a _ => ((hF.1 o ⟨t, a⟩).contDiffWithinAt hv).of_le (by simp)]
  calc
    _ ≤ ∑ a ∈ s o t, C * b t ^ e := norm_sum_le_of_le _ fun a _ => hCb ⟨t, a⟩ v hv
    _ = (s o t).card * (C * b t ^ e) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (max 1 K * b t ^ k) * (C * b t ^ e) :=
      mul_le_mul_of_nonneg_right
        ((hK t).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hb0 _)))
        (mul_nonneg hC.le (pow_nonneg hb0 _))
    _ = _ := by rw [pow_add]; ring

end SigmaModel.Bg
