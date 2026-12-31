module

public import SigmaModel.Defs.Step.Restore

/-! The part of the mask-change difference from gathering at an anchor (L7023–L7028). -/

public section

namespace SigmaModel

variable {G 𝕜 : Type} [AddCommGroup G] [RCLike 𝕜] {n : ℕ}

/-- Gathering uses only values on the short graphs. This estimate controls the
change of the gather mask on one support by the difference of those values. -/
theorem TermFamily.gatherChange_sub_le (T : Periods G) (M : ℕ) (u : ℝ)
    (F H : TermFamily 𝕜 n G) (Y : G) (P : Finset G) (V : Config G n)
    (η : ℝ) (hη : 0 ≤ η)
    (h : ∀ Q ⊆ T.ball M Y, ∀ Z ⊆ T.bondsIn (T.ball M Y),
      T.Short u Z V → ‖F Y Q Z V - H Y Q Z V‖ ≤ η) :
    ‖F.gatherChange T M u Y P V - H.gatherChange T M u Y P V‖ ≤
      ((T.ball M Y).powerset.card : ℝ) * (T.bondsIn (T.ball M Y)).powerset.card * η := by
  classical
  unfold TermFamily.gatherChange
  by_cases hP : P = T.ball M Y
  · simp only [hP, ite_true, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ Q ∈ (T.ball M Y).powerset,
          ∑ Z ∈ (T.bondsIn (T.ball M Y)).powerset, η := by
        apply Finset.sum_le_sum
        intro Q hQ
        refine (norm_sum_le _ _).trans ?_
        apply Finset.sum_le_sum
        intro Z hZ
        have hZ' := Finset.mem_powerset.mp hZ
        rw [← mul_sub]
        by_cases hs : T.Short u Z V
        · have hh := h Q (Finset.mem_powerset.mp hQ) Z hZ' hs
          by_cases hb : T.Short u (T.bondsIn (T.ball M Y)) V
          · simpa [Periods.short, hs, hb] using hη
          · simpa [Periods.short, hs, hb, norm_sub_rev (H Y Q Z V) (F Y Q Z V)] using hh
        · have hb : ¬ T.Short u (T.bondsIn (T.ball M Y)) V :=
            fun hb => hs (fun e he => hb e (hZ' he))
          simpa [Periods.short, hs, hb] using hη
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  · simp only [hP, ite_false, sub_self, norm_zero]
    positivity

end SigmaModel
