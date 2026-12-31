module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Polynomial losses in the finite-interval and output bounds, Step 2 of the proof of Theorem 6.4.
-/

namespace KPZ.Expansion

/-- Absorb the finite degree-dependent factors into a single polynomial in the
recursion length, uniformly for the coupling in the weak window. -/
public theorem approximation_polynomial_growth (K : ℕ) {A C H c : ℝ}
    (hA : 1 ≤ A) (hC : 0 ≤ C) (hH : 0 ≤ H) (_hc : 0 < c) (hc₁ : c ≤ 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ (N : ℕ) (u M : ℝ), 0 ≤ u → u ≤ 1 → 0 ≤ M →
      M ≤ A * (1 + (N : ℝ)) ^ A →
      let E := M * (u ^ (K + 1) + u * Real.exp (-(N : ℝ)))
      let X : ℝ := 1 + N * (1 + K * M)
      let Y : ℝ := (1 + N) * (1 + K * (C * M * Real.exp c))
      E + (K + 1) * M * (X ^ (K + 1) * E + (K + 1) * Y ^ K * C * H * Real.exp (-c * N)) ≤
        D * (1 + (N : ℝ)) ^ D * (u ^ (K + 1) + Real.exp (-c * N)) := by
  let B : ℝ := 2 + K * A + K * (C * A * Real.exp c)
  let d : ℝ := A + (A+1) * (K+1) + A
  let M₀ : ℝ := A + (K + 1) * A * (B ^ (K + 1) * A + (K + 1) * B ^ K * C * H)
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hB : 0 ≤ B := by positivity
  have hd : 0 ≤ d := by positivity
  have hM₀ : 0 ≤ M₀ := by positivity
  let D := 1 + d + M₀
  refine ⟨D, by positivity, ?_⟩
  intro N u M hu hu₁ hM hM'
  dsimp only
  let x : ℝ := 1 + N
  let E₁ : ℝ := u ^ (K + 1) + Real.exp (-c * N)
  have hx : 1 ≤ x := le_add_of_nonneg_right (by positivity)
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hE : 0 ≤ E₁ := by positivity
  have hpow : 1 ≤ x ^ A := Real.one_le_rpow hx hA₀
  have he : u * Real.exp (-(N : ℝ)) ≤ Real.exp (-c * N) :=
    (mul_le_of_le_one_left (Real.exp_pos _).le hu₁).trans
      (Real.exp_le_exp.mpr (by
        rw [neg_mul]
        exact neg_le_neg (mul_le_of_le_one_left (Nat.cast_nonneg N) hc₁)))
  have hXE : 1 + (N : ℝ) * (1 + K * M) ≤ B * x ^ (A + 1) := by
    rw [Real.rpow_add hx₀, Real.rpow_one]
    calc
      _ ≤ x * ((2 + K * A) * x ^ A) := by
        have hN : (N : ℝ) ≤ x := le_add_of_nonneg_left zero_le_one
        have hkM : (K : ℝ) * M ≤ K * A * x ^ A := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hM' (by positivity)
        have hbase : 1 + (K : ℝ) * M ≤ (1 + K * A) * x ^ A := by
          rw [add_mul, one_mul]
          exact add_le_add hpow hkM
        linarith only [mul_le_mul hN hbase (by positivity : 0 ≤ 1 + (K : ℝ) * M) hx₀.le,
          one_le_mul_of_one_le_of_one_le hx hpow]
      _ ≤ _ := by
        rw [mul_comm x, ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ hx₀.le
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hYE : (1 + N) * (1 + K * (C * M * Real.exp c)) ≤ B * x ^ (A + 1) := by
    rw [Real.rpow_add hx₀, Real.rpow_one]
    have hbase : (K : ℝ) * (C * M * Real.exp c) ≤ (K * (C * A * Real.exp c)) * x ^ A := by
      calc
        _ ≤ (K : ℝ) * (C * (A * x ^ A) * Real.exp c) := by gcongr
        _ = _ := by ring
    change x * _ ≤ _
    rw [mul_comm x, ← mul_assoc B]
    apply mul_le_mul_of_nonneg_right _ hx₀.le
    calc
      _ ≤ x ^ A + (K * (C * A * Real.exp c)) * x ^ A := add_le_add hpow hbase
      _ = (1 + K * (C * A * Real.exp c)) * x ^ A := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp only [B]
        have hKA : 0 ≤ (K : ℝ) * A := by positivity
        linarith only [hKA]
  have hxp (j : ℕ) : (B * x ^ (A + 1)) ^ j = B ^ j * x ^ ((A+1) * j) := by
    rw [mul_pow, Real.rpow_mul hx₀.le, Real.rpow_natCast]
  have hBounds : M * (u ^ (K + 1) + u * Real.exp (-(N : ℝ))) ≤ A * x ^ A * E₁ :=
    mul_le_mul hM' (add_le_add_right he _) (by positivity) (by positivity)
  have hA_pow : x ^ A ≤ x ^ d :=
    Real.rpow_le_rpow_of_exponent_le hx (by
      dsimp only [d]
      have h : 0 ≤ (A + 1) * ((K : ℝ) + 1) := by positivity
      linarith only [h, hA₀])
  have hDₘ : M₀ ≤ D := by dsimp only [D]; linarith
  have hD_d : d ≤ D := by dsimp only [D]; linarith
  let R : ℝ := (1 + (N : ℝ) * (1 + K * M))
  let Q : ℝ := ((1 + N) * (1 + K * (C * M * Real.exp c)))
  have hR : 0 ≤ R := by positivity
  have hQ : 0 ≤ Q := by positivity
  change M * (u ^ (K + 1) + u * Real.exp (-(N : ℝ))) +
    (K + 1) * M * (R ^ (K + 1) * (M * (u ^ (K + 1) + u * Real.exp (-(N : ℝ)))) +
      (K + 1) * Q ^ K * C * H * Real.exp (-c * N)) ≤ D * x ^ D * E₁
  calc
    _ ≤ A * x ^ A * E₁ + ((K : ℝ) + 1) * (A * x ^ A) *
        ((B * x ^ (A+1)) ^ (K+1) * (A * x ^ A * E₁) +
          ((K : ℝ) + 1) * (B * x ^ (A+1)) ^ K * C * H * E₁) := by
        gcongr
        exact le_add_of_nonneg_left (pow_nonneg hu _)
    _ = A * x ^ A * E₁ +
        ((K : ℝ) + 1) * A * (B ^ (K + 1) * A * x ^ d +
          ((K : ℝ) + 1) * B ^ K * C * H * x ^ (A + (A+1) * K)) * E₁ := by
        rw [hxp, hxp]
        push_cast
        dsimp only [d]
        rw [Real.rpow_add hx₀ A ((A+1) * K), Real.rpow_add hx₀ (A + (A+1) * (K+1)) A,
          Real.rpow_add hx₀ A ((A+1) * (K+1))]
        ring
    _ ≤ M₀ * x ^ d * E₁ := by
      have hh : x ^ (A + (A + 1) * K) ≤ x ^ d := by
        apply Real.rpow_le_rpow_of_exponent_le hx
        dsimp only [d]
        linarith only [hA]
      calc
        _ ≤ A * x ^ d * E₁ + ((K : ℝ) + 1) * A *
            (B ^ (K + 1) * A * x ^ d + ((K : ℝ) + 1) * B ^ K * C * H * x ^ d) * E₁ := by gcongr
        _ = _ := by dsimp only [M₀]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul hDₘ (Real.rpow_le_rpow_of_exponent_le hx hD_d) (by positivity) (by positivity)) hE

end KPZ.Expansion
