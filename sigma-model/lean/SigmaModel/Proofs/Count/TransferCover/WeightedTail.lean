module

public import SigmaModel.Defs.Count.Remainder

/-! Uniform tails of a signed cover when lowering the load exponent (L7062, L7071). -/

public section

open scoped ENNReal

namespace SigmaModel

/-- Lowering the exponential load weight bounds the discarded large supports
by the stronger cover norm times an exponentially small factor. -/
theorem CountRemainder.coverNorm_tail_le {G : Type} [AddCommGroup G] {n M : ℕ}
    (T : Periods G) (K : WeightFamily ℂ n G) {p p' : ℝ} (hp : p ≤ p') (A : ℕ) :
    CountRemainder.coverNorm T M p
      (fun P J q => if A < T.load M P then K P J q else 0) ≤
        ENNReal.ofReal (Real.exp ((p - p') * A)) * CountRemainder.coverNorm T M p' K := by
  classical
  let c := ENNReal.ofReal (Real.exp ((p - p') * A))
  unfold CountRemainder.coverNorm
  apply iSup_le
  intro x
  let f : Finset G × Finset (EdgeOf G) → ℝ≥0∞ := fun k =>
    if x ∈ k.1 then
      ENNReal.ofReal (Real.exp (p' * T.load M k.1)) * (⨆ q, ‖K k.1 k.2 q‖ₑ)
    else 0
  calc
    _ ≤ ∑' k, c * f k := by
      apply ENNReal.tsum_le_tsum
      intro k
      by_cases hx : x ∈ k.1
      · by_cases hA : A < T.load M k.1
        · simp only [hx, hA, ite_true, f, c, ← mul_assoc]
          apply mul_le_mul' _ le_rfl
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
          apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          have h := mul_le_mul_of_nonpos_left
            (show (A : ℝ) ≤ T.load M k.1 by exact_mod_cast hA.le) (sub_nonpos.mpr hp)
          linarith
        · simp [hx, hA, f]
      · simp [hx, f]
    _ = c * ∑' k, f k := ENNReal.tsum_mul_left
    _ ≤ _ := by
      apply mul_le_mul' le_rfl
      exact le_iSup (fun x : G => ∑' k : Finset G × Finset (EdgeOf G),
        if x ∈ k.1 then ENNReal.ofReal (Real.exp (p' * T.load M k.1)) *
          (⨆ q, ‖K k.1 k.2 q‖ₑ) else 0) x

end SigmaModel
