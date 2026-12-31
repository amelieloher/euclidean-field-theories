module

public import SigmaModel.Statements.Join.Variation
public import SigmaModel.Proofs.Join.StepTaylor.SymmetricTaylor

/-!
# Six-direction mean bound for JoinStepTaylor
Lemma B, replacing P2:L4162–4171.
-/

public section

namespace SigmaModel.JoinTaylor

open Set

theorem mean_bound {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (F : Fin 3 → P × ℝ → ℝ) (hF : ∀ a, ContDiff ℝ 3 (F a))
    {S : Set P} (hS : IsCompact S) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ S, ∀ b : ℝ, (∀ a, F a (p,0) = b) →
      ∀ ε ∈ Icc (0 : ℝ) 1,
        let f := fun a t => F a (p,t)
        |joinMean f ε - b - ε ^ 2 / 6 * joinSecond f| ≤ C * ε ^ 3 := by
  choose A hA ha using fun a : Fin 3 => Tools.symmetric_remainder (hF a) hS zero_lt_one
  let C := ∑ a, A a
  have hC : 0 ≤ C := Finset.sum_nonneg (fun a _ => hA a)
  refine ⟨1 + C, by linarith, fun p hp b hb ε hε => ?_⟩
  dsimp only
  let f := fun a t => F a (p,t)
  let r := fun a => f a ε + f a (-ε) - 2 * b -
    ε ^ 2 * deriv (deriv (f a)) 0
  have hr (a : Fin 3) : |r a| ≤ A a * ε ^ 3 := by
    have h := ha a p hp ε hε
    rw [hb a] at h
    exact h
  have hs : |∑ a, r a| ≤ C * ε ^ 3 := calc
    _ ≤ ∑ a, |r a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, A a * ε ^ 3 := Finset.sum_le_sum fun a _ => hr a
    _ = _ := by rw [Finset.sum_mul]
  have he : joinMean f ε - b - ε ^ 2 / 6 * joinSecond f = (∑ a, r a) / 6 := by
    simp only [joinMean, joinSecond, r, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    ring
  change |joinMean f ε - b - ε ^ 2 / 6 * joinSecond f| ≤ _
  rw [he, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  calc
    _ ≤ C * ε ^ 3 / 6 := div_le_div_of_nonneg_right hs (by norm_num)
    _ ≤ C * ε ^ 3 := div_le_self (mul_nonneg hC (pow_nonneg hε.1 _)) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hε.1 _)

end SigmaModel.JoinTaylor
