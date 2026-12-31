module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# The scalars and the induction in the proof of Proposition 17.5

Paper `paper/phi44eps.tex`, lines 7130–7168. With `t = ρ/ℓ` and `θ = R/ℓ` the step from `ρ` to `R` costs `Λ^{14} t^{-α/20}` if `t^{14} ≤ θ ≤ t^{196}` (`step_scalar_le`). The steps `t ↦ t^{14}` and a last step to `T/ℓ`
give the bound with twice this constant (`chain_le`).
-/

public section

namespace Phi44Eps.Proofs.GoodRate

/-- `t^{6α} (ρ/R)^{(3-α)/2} ≤ 1` for `R/ρ ≥ t^{13}` and `α ≤ 31/20`; here `ρ/R = t/θ`. -/
theorem weight_le_one {α t θ : ℝ} (hα : α ≤ 31 / 20) (ht : 1 ≤ t) (hθ : t ^ 14 ≤ θ) : t ^ (6 * α) * (t / θ) ^ ((3 - α) / 2) ≤ 1 := by
  have ht0 : 0 < t := by linarith
  have hθ0 : 0 < θ := (pow_pos ht0 14).trans_le hθ
  have h1 : t / θ ≤ t ^ (-13 : ℝ) := by
    have e : t ^ (-13 : ℝ) = t / t ^ 14 := by
      rw [show (-13 : ℝ) = 1 - (14 : ℕ) by norm_num, Real.rpow_sub ht0, Real.rpow_one, Real.rpow_natCast]
    rw [e]
    exact div_le_div_of_nonneg_left ht0.le (pow_pos ht0 14) hθ
  calc t ^ (6 * α) * (t / θ) ^ ((3 - α) / 2) ≤ t ^ (6 * α) * (t ^ (-13 : ℝ)) ^ ((3 - α) / 2) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_pos ht0 hθ0).le h1 (by linarith)) (Real.rpow_nonneg ht0.le _)
    _ = t ^ (6 * α + -13 * ((3 - α) / 2)) := by rw [← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]
    _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht (by linarith)

/-- Powers of the logarithm are absorbed: `(1 + W)⁹ ≤ C t^{α/20}` if `W ≤ 196 log t`. -/
private theorem log_pow_le {α t W : ℝ} (hα : 3 / 2 ≤ α) (ht : 1 ≤ t) (hW0 : 0 ≤ W) (hW : W ≤ 196 * Real.log t) : (1 + W) ^ 9 ≤ 23521 ^ 9 * t ^ (α / 20) := by
  have ht0 : 0 < t := by linarith
  have h1 : Real.log t ≤ t ^ (1 / 120 : ℝ) / (1 / 120) := Real.log_le_rpow_div ht0.le (by norm_num)
  have h2 : 1 ≤ t ^ (1 / 120 : ℝ) := Real.one_le_rpow ht (by norm_num)
  have h3 : 1 + W ≤ 23521 * t ^ (1 / 120 : ℝ) := by linarith
  calc (1 + W) ^ 9 ≤ (23521 * t ^ (1 / 120 : ℝ)) ^ 9 := pow_le_pow_left₀ (by linarith) h3 9
    _ = 23521 ^ 9 * t ^ (3 / 40 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (t ^ (1 / 120 : ℝ)), ← Real.rpow_mul ht0.le]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht (by linarith)) (by positivity)

/-- The cost of one step, in units of `ℓ^α`: the near part and the far part, with the radius `λ R` for `λ = 1 + c⁻¹ log θ`. -/
theorem step_scalar_le {α t θ Λ c C₁ C₃ Q : ℝ} (hα : 3 / 2 ≤ α) (hα2 : α ≤ 31 / 20) (ht : 1 ≤ t) (h1 : t ^ 14 ≤ θ) (h2 : θ ≤ t ^ 196) (hΛ : 1 ≤ Λ) (hc : 0 < c) (hC₁ : 0 ≤ C₁) (hC₃ : 0 ≤ C₃)
    (hQ : 0 ≤ Q) :
    C₁ * (Λ ^ 2 + Real.log θ) ^ 7 * t ^ (-(α / 10)) * √(Q * (1 + Real.log θ / c) ^ 3) + C₃ * (θ ^ α * Real.exp (-(3 * c * (1 + Real.log θ / c)))) ≤
      23521 ^ 9 * (C₁ * √Q * (1 + 1 / c) ^ 2 + C₃) * Λ ^ 14 * t ^ (-(α / 20)) := by
  have ht0 : 0 < t := by linarith
  have htθ : t ≤ θ := (le_self_pow₀ ht (by norm_num)).trans h1
  have hθ1 : 1 ≤ θ := ht.trans htθ
  have hθ0 : 0 < θ := by linarith
  set W := Real.log θ with hWd
  have hW0 : 0 ≤ W := Real.log_nonneg hθ1
  have hW : W ≤ 196 * Real.log t := by
    have h3 := Real.log_le_log hθ0 h2
    rw [Real.log_pow] at h3
    exact_mod_cast h3
  have hci : 0 < 1 / c := by positivity
  have hΛ2 : 1 ≤ Λ ^ 2 := one_le_pow₀ hΛ
  have hΛ14 : 1 ≤ Λ ^ 14 := one_le_pow₀ hΛ
  -- the logarithms
  have a1 : (Λ ^ 2 + W) ^ 7 ≤ Λ ^ 14 * (1 + W) ^ 7 := by
    calc (Λ ^ 2 + W) ^ 7 ≤ (Λ ^ 2 * (1 + W)) ^ 7 := pow_le_pow_left₀ (by positivity) (by nlinarith) 7
      _ = _ := by ring
  have hl1 : 1 ≤ 1 + W / c := by
    have : 0 ≤ W / c := by positivity
    linarith
  have hl2 : 1 + W / c ≤ (1 + 1 / c) * (1 + W) := by
    have : W / c = 1 / c * W := by ring
    rw [this]
    nlinarith
  have a2 : √(Q * (1 + W / c) ^ 3) ≤ √Q * ((1 + 1 / c) ^ 2 * (1 + W) ^ 2) := by
    rw [Real.sqrt_mul hQ]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    rw [← mul_pow]
    refine (Real.sqrt_le_left (by positivity)).2 ?_
    calc (1 + W / c) ^ 3 ≤ (1 + W / c) ^ 4 := pow_le_pow_right₀ hl1 (by norm_num)
      _ ≤ ((1 + 1 / c) * (1 + W)) ^ 4 := pow_le_pow_left₀ (by linarith) hl2 4
      _ = _ := by ring
  -- the far part
  have a3 : θ ^ α * Real.exp (-(3 * c * (1 + W / c))) ≤ t ^ (-(α / 10)) := by
    have h3 : Real.exp (-(3 * c * (1 + W / c))) ≤ θ ^ (-3 : ℝ) := by
      rw [Real.rpow_def_of_pos hθ0, Real.exp_le_exp, ← hWd]
      have : 3 * c * (1 + W / c) = 3 * c + 3 * W := by field_simp
      rw [this]
      linarith
    calc θ ^ α * Real.exp (-(3 * c * (1 + W / c))) ≤ θ ^ α * θ ^ (-3 : ℝ) := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hθ0.le _)
      _ = θ ^ (α + -3) := (Real.rpow_add hθ0 _ _).symm
      _ ≤ θ ^ (-(α / 10)) := Real.rpow_le_rpow_of_exponent_le hθ1 (by linarith)
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos ht0 htθ (by linarith)
  have hT : 0 < t ^ (-(α / 10)) := Real.rpow_pos_of_pos ht0 _
  have hW9 : 1 ≤ (1 + W) ^ 9 := one_le_pow₀ (by linarith)
  have hE : 0 ≤ C₁ * √Q * (1 + 1 / c) ^ 2 := by positivity
  calc C₁ * (Λ ^ 2 + W) ^ 7 * t ^ (-(α / 10)) * √(Q * (1 + W / c) ^ 3) + C₃ * (θ ^ α * Real.exp (-(3 * c * (1 + W / c))))
      ≤ C₁ * (Λ ^ 14 * (1 + W) ^ 7) * t ^ (-(α / 10)) * (√Q * ((1 + 1 / c) ^ 2 * (1 + W) ^ 2)) + C₃ * (Λ ^ 14 * (1 + W) ^ 9 * t ^ (-(α / 10))) := by
        refine add_le_add (by gcongr) (mul_le_mul_of_nonneg_left (a3.trans ?_) hC₃)
        exact le_mul_of_one_le_left hT.le (one_le_mul_of_one_le_of_one_le hΛ14 hW9)
    _ = (C₁ * √Q * (1 + 1 / c) ^ 2 + C₃) * Λ ^ 14 * t ^ (-(α / 10)) * (1 + W) ^ 9 := by ring
    _ ≤ (C₁ * √Q * (1 + 1 / c) ^ 2 + C₃) * Λ ^ 14 * t ^ (-(α / 10)) * (23521 ^ 9 * t ^ (α / 20)) :=
        mul_le_mul_of_nonneg_left (log_pow_le hα ht hW0 hW) (by positivity)
    _ = 23521 ^ 9 * (C₁ * √Q * (1 + 1 / c) ^ 2 + C₃) * Λ ^ 14 * (t ^ (-(α / 10)) * t ^ (α / 20)) := by ring
    _ = _ := by
        rw [← Real.rpow_add ht0]
        congr 2
        ring

/-- **The induction**: steps `t ↦ t^{14}` as long as `t^{196} < τ`, and a last step to `τ`. -/
theorem chain_le {U : ℝ → ℝ} {p A τ : ℝ} (hp : 3 / 40 ≤ p) (hA : 0 ≤ A) (hend : U τ ≤ 0)
    (hstep : ∀ t θ : ℝ, Real.exp 1 ≤ t → t ^ 14 ≤ θ → θ ≤ t ^ 196 → θ ≤ τ → U t ≤ U θ + A * t ^ (-p)) {t : ℝ} (ht : Real.exp 1 ≤ t) (htτ : t ^ 14 ≤ τ) :
    U t ≤ 2 * A * t ^ (-p) := by
  have he : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
  have H (n : ℕ) : ∀ t : ℝ, Real.exp 1 ≤ t → t ^ 14 ≤ τ → τ ≤ t ^ (196 * 14 ^ n) → U t ≤ 2 * A * t ^ (-p) := by
    induction n with
    | zero =>
      intro t ht h1 h2
      have h3 := hstep t τ ht h1 (by simpa using h2) le_rfl
      have h4 : 0 ≤ A * t ^ (-p) := mul_nonneg hA (Real.rpow_nonneg (by linarith) _)
      linarith
    | succ n ih =>
      intro t ht h1 h2
      have ht0 : 0 < t := by linarith
      have h4 : 0 ≤ A * t ^ (-p) := mul_nonneg hA (Real.rpow_nonneg ht0.le _)
      rcases le_total τ (t ^ 196) with h | h
      · have h3 := hstep t τ ht h1 h le_rfl
        linarith
      · have ht1 : 1 ≤ t := by linarith
        have h5 := ih (t ^ 14) (ht.trans (le_self_pow₀ ht1 (by norm_num))) (by rwa [← pow_mul]) (by
          rw [← pow_mul]
          refine h2.trans_eq ?_
          congr 1
          ring)
        have h6 := hstep t (t ^ 14) ht le_rfl (pow_le_pow_right₀ ht1 (by norm_num)) h1
        have h7 : 2 * (t ^ 14) ^ (-p) ≤ t ^ (-p) := by
          have e : (t ^ 14) ^ (-p) = t ^ (-(13 * p)) * t ^ (-p) := by
            rw [← Real.rpow_natCast t 14, ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]
            congr 1
            push_cast
            ring
          have h8 : t ^ (-(13 * p)) ≤ 1 / 2 := by
            calc t ^ (-(13 * p)) ≤ Real.exp 1 ^ (-(13 * p)) := Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) ht (by linarith)
              _ = Real.exp (-(13 * p)) := Real.exp_one_rpow _
              _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.2 (by linarith [Real.log_two_lt_d9])
              _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log two_pos, one_div]
          rw [e]
          nlinarith [Real.rpow_nonneg ht0.le (-p)]
        nlinarith [mul_le_mul_of_nonneg_left h7 hA]
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt τ (he.trans_le ht)
  refine H n t ht htτ (hn.le.trans (pow_le_pow_right₀ (by linarith) ?_))
  exact (Nat.lt_pow_self (by norm_num : 1 < 14)).le.trans (Nat.le_mul_of_pos_left _ (by norm_num))

end Phi44Eps.Proofs.GoodRate
