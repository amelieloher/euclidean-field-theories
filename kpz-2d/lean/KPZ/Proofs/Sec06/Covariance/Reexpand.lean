module

public import KPZ.Defs.WeakExpansion
import KPZ.Proofs.Foundations.WeakCoordinate.RescaledPower

/-! The finite triangular re-expansion from (u_{lambda R}) to (u_R),
Section 6.5 and Step 2 of the proof of Lemma 6.10. -/

open Finset
open scoped BigOperators

namespace KPZ.CovarianceExpansion

/-- The order-j coefficient after substituting (u/(1-bu)). -/
@[expose] public noncomputable def reexpand (b : ℝ) (A : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Icc 1 j, ((j - 1).choose (i - 1) : ℝ) * b ^ (j - i) * A i

public theorem reexpand_zero (b : ℝ) (A : ℕ → ℝ) : reexpand b A 0 = 0 := by
  simp [reexpand]

public theorem reexpand_sub (b : ℝ) (A B : ℕ → ℝ) (j : ℕ) :
    reexpand b (fun i => A i - B i) j = reexpand b A j - reexpand b B j := by
  simp only [reexpand, mul_sub, sum_sub_distrib]

public theorem expansionPolynomial_eq_positive {k : ℕ} (u : ℝ) {A : ℕ → ℝ} (hA : A 0 = 0) :
    expansionPolynomial k u A = ∑ j ∈ Icc 1 k, u ^ j * A j := by
  have he : range (k + 1) = insert 0 (Icc 1 k) := by
    ext j
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [expansionPolynomial, he, sum_insert (by simp), hA]
  simp only [smul_eq_mul, mul_zero, zero_add]

private theorem triangular_eval (k : ℕ) (u b : ℝ) (A : ℕ → ℝ) :
    (∑ i ∈ Icc 1 k, (∑ j ∈ Icc i k, ((j - 1).choose (i - 1) : ℝ) *
      b ^ (j - i) * u ^ j) * A i) =
    ∑ j ∈ Icc 1 k, u ^ j * reexpand b A j := by
  have he₁ (i : ℕ) (hi : i ∈ Icc 1 k) : Icc i k = (Icc 1 k).filter (i ≤ ·) := by
    ext j
    simp only [mem_Icc, mem_filter] at hi ⊢
    omega
  have he₂ (j : ℕ) (hj : j ∈ Icc 1 k) : Icc 1 j = (Icc 1 k).filter (· ≤ j) := by
    ext i
    simp only [mem_Icc, mem_filter] at hj ⊢
    omega
  let f (i j : ℕ) : ℝ := ((j - 1).choose (i - 1) : ℝ) * b ^ (j - i) * u ^ j * A i
  calc
    _ = ∑ i ∈ Icc 1 k, ∑ j ∈ Icc 1 k, if i ≤ j then f i j else 0 := by
      refine sum_congr rfl fun i hi => ?_
      rw [he₁ i hi, sum_mul, sum_filter]
    _ = ∑ j ∈ Icc 1 k, ∑ i ∈ Icc 1 j, f i j := by
      rw [sum_comm]
      refine sum_congr rfl fun j hj => ?_
      rw [he₂ j hj, sum_filter]
    _ = _ := by
      refine sum_congr rfl fun j _ => ?_
      rw [reexpand, mul_sum]
      exact sum_congr rfl fun i _ => by dsimp only [f]; ring

public theorem reexpand_norm (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b M : ℝ), 0 ≤ b → 0 ≤ M → ∀ A : ℕ → ℝ,
      (∀ i, 1 ≤ i → i ≤ k → |A i| ≤ M) →
      ∀ j ≤ k, |reexpand b A j| ≤ C * (1 + b) ^ k * M := by
  let w (j i : ℕ) : ℝ := (Nat.choose (j - 1) (i - 1) : ℝ)
  let C := 1 + ∑ j ∈ range (k + 1), ∑ i ∈ Icc 1 j, w j i
  have hn : ∀ j i, 0 ≤ w j i := fun _ _ => Nat.cast_nonneg _
  have hC : 0 < C := add_pos_of_pos_of_nonneg one_pos
    (sum_nonneg fun j _ => sum_nonneg fun i _ => hn j i)
  refine ⟨C, hC, ?_⟩
  intro b M hb hM A hA j hj
  have hrow : (∑ i ∈ Icc 1 j, w j i) ≤ C := by
    have hh := single_le_sum (f := fun j => ∑ i ∈ Icc 1 j, w j i)
      (fun j _ => sum_nonneg fun i _ => hn j i) (mem_range.mpr (Nat.lt_succ_of_le hj))
    exact hh.trans (le_add_of_nonneg_left zero_le_one)
  unfold reexpand
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Icc 1 j, w j i * (1 + b) ^ k * M := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_Icc.mp hi
      have he : b ^ (j - i) ≤ (1 + b) ^ k :=
        (pow_le_pow_left₀ hb (le_add_of_nonneg_left zero_le_one) _).trans
          (pow_le_pow_right₀ (le_add_of_nonneg_right hb) ((Nat.sub_le ..).trans hj))
      simp only [abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), abs_of_nonneg hb]
      exact mul_le_mul (mul_le_mul_of_nonneg_left he (hn j i)) (hA i hi'.1 (hi'.2.trans hj))
        (abs_nonneg _) (by positivity)
    _ = (∑ i ∈ Icc 1 j, w j i) * (1 + b) ^ k * M := by rw [sum_mul, sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrow (by positivity)) hM

public theorem reexpand_error (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ b u M : ℝ, 0 ≤ b → 0 < u → u * b ≤ 1 / 2 → 0 ≤ M →
    ∀ A : ℕ → ℝ, A 0 = 0 → (∀ i, 1 ≤ i → i ≤ k → |A i| ≤ M) →
      |expansionPolynomial k (u / (1 - u * b)) A -
        expansionPolynomial k u (reexpand b A)| ≤ C * M * (1 + b) ^ k * u ^ (k + 1) := by
  obtain ⟨C, hC, h⟩ := Foundations.rescaledCouplingPowerTaylor k
  refine ⟨((k : ℝ) + 1) * C, by positivity, ?_⟩
  intro b u M hb hu hub hM A h₀ hA
  rw [expansionPolynomial_eq_positive _ h₀,
    expansionPolynomial_eq_positive _ (reexpand_zero b A), ← triangular_eval, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Icc 1 k, (C * (1 + b) ^ k * u ^ (k + 1)) * M := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hi₀, hi₁⟩ := mem_Icc.mp hi
      rw [← sub_mul, abs_mul]
      exact mul_le_mul (h i hi₀ hi₁ u b hu hb hub) (hA i hi₀ hi₁)
        (abs_nonneg _) (by positivity)
    _ ≤ ((k : ℝ) + 1) * ((C * (1 + b) ^ k * u ^ (k + 1)) * M) := by
      rw [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (card_le_card (show Icc 1 k ⊆ range (k + 1) from
        fun i hi => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2))).trans_eq (card_range _)
    _ = _ := by ring

end KPZ.CovarianceExpansion
