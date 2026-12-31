module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.Basic

/-! A common polynomial bound for the scalar, operator and error estimates
in Lemma 6.7. -/

namespace KPZ.Futures

public theorem future_growth_constant (K n : ℕ) {L W H : ℝ}
    (hL : 1 ≤ L) (hW : 1 ≤ W) (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      let P := L * x^K
      let S := W * x^(K+1)
      let F := (n.factorial : ℝ)^2
      let Q := 1+(K:ℝ)
      S ≤ C * x^C ∧
        F * (Q^2 * (S * (P*P))) ≤ C * x^C ∧
        ∀ e u : ℝ, 0 ≤ e → 0 ≤ u → u ≤ e →
          F * ((2*H+Q*P)*(2*(L*x^L*e)) + ((K:ℝ)+1)^2 * S * (P*P) * u) ≤ C*x^C*e := by
  let F : ℝ := (n.factorial : ℝ)^2
  let Q : ℝ := 1+(K:ℝ)
  let C₁ := F * Q^2 * W * L^2
  let C₂ := F * (2*H+Q*L) * (2*L)
  let D : ℝ := (K:ℝ)+L + (3*(K:ℝ)+1)
  let C := 1 + W + C₁ + C₂ + D
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁,F,Q]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂,F,Q]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hWC : W ≤ C := by dsimp [C]; linarith
  have hC : 0 < C := by linarith
  refine ⟨C,hC,fun x hx => ?_⟩
  let P := L*x^K
  let S := W*x^(K+1)
  have hx₀ : 0 ≤ x := zero_le_one.trans hx
  have hpow (d : ℝ) (hd : d ≤ D) : x^d ≤ x^C :=
    Real.rpow_le_rpow_of_exponent_le hx (hd.trans (by dsimp [C]; linarith))
  have hs : S ≤ C*x^C := by
    dsimp only [S]
    rw [← Real.rpow_natCast]
    have hb : ((K+1 : ℕ) : ℝ) ≤ D := by
      dsimp [D]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) K]
    exact mul_le_mul hWC (hpow _ hb) (Real.rpow_nonneg hx₀ _) hC.le
  have hop : F*(Q^2*(S*(P*P))) = C₁*x^(3*(K:ℝ)+1) := by
    dsimp only [C₁, S, P]
    rw [show 3*(K:ℝ)+1 = ((K+1 : ℕ) : ℝ) + (K:ℝ) + (K:ℝ) by push_cast; ring]
    rw [Real.rpow_add (zero_lt_one.trans_le hx), Real.rpow_add (zero_lt_one.trans_le hx)]
    simp only [Real.rpow_natCast]
    ring
  have hD₁ : 3*(K:ℝ)+1 ≤ D := by dsimp [D]; linarith [Nat.cast_nonneg (α := ℝ) K]
  have hD₂ : (K:ℝ)+L ≤ D := by dsimp [D]; linarith [Nat.cast_nonneg (α := ℝ) K]
  have hop' : F*(Q^2*(S*(P*P))) ≤ C*x^C := by
    rw [hop]
    exact mul_le_mul (by dsimp [C]; linarith) (hpow _ hD₁) (Real.rpow_nonneg hx₀ _) hC.le
  refine ⟨hs, hop', fun e u he hu hue => ?_⟩
  change F * ((2*H+Q*P)*(2*(L*x^L*e)) + ((K:ℝ)+1)^2*S*(P*P)*u) ≤ _
  have hxK : 1 ≤ x^K := one_le_pow₀ hx
  have hp : 2*H+Q*P ≤ (2*H+Q*L)*x^K := by
    calc
      _ ≤ (2*H)*x^K + Q*P :=
        add_le_add (le_mul_of_one_le_right (by positivity) hxK) le_rfl
      _ = _ := by dsimp only [P]; ring
  have ht : F*((2*H+Q*P)*(2*(L*x^L*e))) ≤ C₂*x^((K:ℝ)+L)*e := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (by positivity))
      (show 0 ≤ F by dsimp [F]; positivity)).trans_eq ?_
    dsimp only [C₂]
    rw [Real.rpow_add (zero_lt_one.trans_le hx), Real.rpow_natCast]
    ring
  have hq : F*(((K:ℝ)+1)^2*S*(P*P)*u) = C₁*x^(3*(K:ℝ)+1)*u := by
    rw [← hop]
    dsimp [Q]
    ring
  rw [mul_add, hq]
  calc
    _ ≤ C₂*x^((K:ℝ)+L)*e + C₁*x^(3*(K:ℝ)+1)*u := add_le_add ht le_rfl
    _ ≤ (C₂*x^C)*e + (C₁*x^C)*e := by
      have hq' := Real.rpow_nonneg hx₀ (3*(K:ℝ)+1)
      exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow _ hD₂) hC₂) he)
        (mul_le_mul (mul_le_mul_of_nonneg_left (hpow _ hD₁) hC₁) hue hu
          (mul_nonneg hC₁ (Real.rpow_nonneg hx₀ _)))
    _ = (C₂+C₁)*x^C*e := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (Real.rpow_nonneg hx₀ _)) he

end KPZ.Futures
