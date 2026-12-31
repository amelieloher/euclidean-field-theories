module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The finite Hölder bounds for the three cases at paper line 1221. -/

open Finset Real

namespace Phi44.Proofs

variable {X : Type*} [Fintype X]

private theorem weighted_sqrt_sum (w f : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    {B E : ℝ} (hB : 0 ≤ B) (h : ∑ x, w x * f x ^ 2 ≤ B ^ 2 * E) :
    √(∑ x, (√(w x) * f x) ^ 2) ≤ B * √E := by
  simp only [mul_pow, sq_sqrt (hw _)]
  rw [← sqrt_sq hB, ← sqrt_mul (sq_nonneg B)]
  exact sqrt_le_sqrt h

private theorem weighted_pair_le (w f g : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    {B E₀ E₁ : ℝ} (hB : 0 ≤ B) (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁)
    (hf : ∑ x, w x * f x ^ 2 ≤ B ^ 2 * E₀)
    (hg : ∑ x, w x * g x ^ 2 ≤ B ^ 2 * E₁) :
    ∑ x, w x * f x * g x ≤ B ^ 2 * ((E₀ + E₁) / 2) := by
  calc
    _ = ∑ x, (√(w x) * f x) * (√(w x) * g x) := sum_congr rfl fun x _ => by
      calc
        _ = (√(w x)) ^ 2 * f x * g x := by rw [sq_sqrt (hw x)]
        _ = _ := by ring
    _ ≤ (B * √E₀) * (B * √E₁) :=
      (sum_mul_le_sqrt_mul_sqrt univ _ _).trans
        (mul_le_mul (weighted_sqrt_sum w f hw hB hf) (weighted_sqrt_sum w g hw hB hg)
          (sqrt_nonneg _) (by positivity))
    _ = B ^ 2 * (√E₀ * √E₁) := by ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      nlinarith only [sq_nonneg (√E₀ - √E₁), sq_sqrt hE₀, sq_sqrt hE₁]

private theorem bound_tail (f g : X → ℝ) {T R : ℝ} (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ x, g x ≤ T) (hT : 0 ≤ T) (hs : ∑ x, f x ≤ R) :
    (∑ x, f x * g x) ≤ T * R := by
  calc
    _ ≤ ∑ x, f x * T := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hg x) (hf x)
    _ ≤ _ := by rw [← sum_mul, mul_comm T R]; exact mul_le_mul_of_nonneg_right hs hT

public theorem contract_holder_full {k : ℕ} (hk : k = 4 ∨ k = 5)
    (A : Fin k → X → ℝ) (w : X → ℝ) (B s : ℝ) (E : Fin k → ℝ)
    (hB : 1 ≤ B) (hs : 0 ≤ s) (hs' : s ≤ 1) (hE : ∀ i, 0 ≤ E i)
    (hw : ∀ x, 0 ≤ w x) (hA : ∀ i x, 0 ≤ A i x) (hinfty : ∀ i x, A i x ≤ B * s)
    (hweight : ∀ i, ∑ x, w x * A i x ^ 2 ≤ B ^ 2 * E i) :
    (∑ x, w x * ∏ i, A i x) ≤ B ^ 5 * s ^ 2 *
      ((E ⟨0, by omega⟩ + E ⟨1, by omega⟩) / 2) := by
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  rcases hk with rfl | rfl
  · have hpair := weighted_pair_le w (A 0) (A 1) hw hB₀ (hE 0) (hE 1) (hweight 0) (hweight 1)
    calc
      _ = ∑ x, (w x * A 0 x * A 1 x) * (A 2 x * A 3 x) := by
        simp only [Fin.prod_univ_four]
        exact sum_congr rfl fun x _ => by ring
      _ ≤ (B * s) ^ 2 * (B ^ 2 * ((E 0 + E 1) / 2)) := by
        refine bound_tail _ _ (fun x => mul_nonneg (mul_nonneg (hw x) (hA 0 x)) (hA 1 x)) (fun x => ?_) (sq_nonneg _) hpair
        simpa only [pow_two] using
          mul_le_mul (hinfty 2 x) (hinfty 3 x) (hA 3 x) (mul_nonneg hB₀ hs)
      _ = B ^ 4 * s ^ 2 * ((E 0 + E 1) / 2) := by ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB (by decide)) (sq_nonneg _))
          (div_nonneg (add_nonneg (hE 0) (hE 1)) (by norm_num))
  · have hpair := weighted_pair_le w (A 0) (A 1) hw hB₀ (hE 0) (hE 1) (hweight 0) (hweight 1)
    calc
      _ = ∑ x, (w x * A 0 x * A 1 x) * (A 2 x * A 3 x * A 4 x) := by
        simp only [Fin.prod_univ_five]
        exact sum_congr rfl fun x _ => by ring
      _ ≤ (B * s) ^ 3 * (B ^ 2 * ((E 0 + E 1) / 2)) := by
        refine bound_tail _ _ (fun x => mul_nonneg (mul_nonneg (hw x) (hA 0 x)) (hA 1 x)) (fun x => ?_) (by positivity) hpair
        simp only [pow_succ, pow_zero, one_mul]
        exact mul_le_mul
          (mul_le_mul (hinfty 2 x) (hinfty 3 x) (hA 3 x) (mul_nonneg hB₀ hs))
          (hinfty 4 x) (hA 4 x) (by positivity)
      _ = B ^ 5 * s ^ 3 * ((E 0 + E 1) / 2) := by ring
      _ ≤ _ := by
        have hsp : s ^ 3 ≤ s ^ 2 := by rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg _) hs'
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsp (by positivity))
          (div_nonneg (add_nonneg (hE 0) (hE 1)) (by norm_num))

public theorem contract_holder_two (A : Fin 2 → X → ℝ) (w : X → ℝ) {B b E : ℝ}
    (hB : 0 ≤ B) (hb : 0 ≤ b) (hw : ∀ x, 0 ≤ w x)
    (h₂ : ∑ x, A 1 x ^ 2 ≤ B ^ 2 * b ^ 2)
    (hweight : ∑ x, w x * A 0 x ^ 2 ≤ B ^ 2 * E) :
    (∑ x, √(w x) * ∏ i, A i x) ≤ B ^ 2 * b * √E := by
  simp only [Fin.prod_univ_two, ← mul_assoc]
  have hroot : √(∑ x, A 1 x ^ 2) ≤ B * b := by
    refine (sqrt_le_sqrt h₂).trans_eq ?_
    rw [← mul_pow, sqrt_sq (mul_nonneg hB hb)]
  calc
    _ ≤ (B * √E) * (B * b) :=
      (sum_mul_le_sqrt_mul_sqrt univ _ _).trans
        (mul_le_mul (weighted_sqrt_sum w (A 0) hw hB hweight) hroot
          (sqrt_nonneg _) (mul_nonneg hB (sqrt_nonneg _)))
    _ = _ := by ring

public theorem contract_holder_five (A : Fin 5 → X → ℝ) (w : X → ℝ) {B s E : ℝ}
    (hB : 0 ≤ B) (hs : 0 ≤ s) (hw : ∀ x, 0 ≤ w x) (hA : ∀ i x, 0 ≤ A i x)
    (hinfty : ∀ i x, A i x ≤ B * s)
    (h₄ : ∀ i, ∑ x, A i x ^ 4 ≤ B ^ 4)
    (hweight : ∑ x, w x * A 0 x ^ 2 ≤ B ^ 2 * E) :
    (∑ x, √(w x) * ∏ i, A i x) ≤ B ^ 5 * s ^ 2 * √E := by
  have hroot (i) : √(∑ x, A i x ^ 4) ≤ B ^ 2 := by
    refine (sqrt_le_sqrt (h₄ i)).trans_eq ?_
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sqrt_sq (sq_nonneg _)]
  have hpair : ∑ x, (A 1 x * A 2 x) ^ 2 ≤ B ^ 4 := by
    have hh := sum_mul_le_sqrt_mul_sqrt univ (fun x => A 1 x ^ 2) (fun x => A 2 x ^ 2)
    simp only [← pow_mul] at hh
    calc
      _ ≤ √(∑ x, A 1 x ^ 4) * √(∑ x, A 2 x ^ 4) := by simpa only [mul_pow] using hh
      _ ≤ B ^ 2 * B ^ 2 := mul_le_mul (hroot 1) (hroot 2) (sqrt_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  have hpairroot : √(∑ x, (A 1 x * A 2 x) ^ 2) ≤ B ^ 2 := by
    refine (sqrt_le_sqrt hpair).trans_eq ?_
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sqrt_sq (sq_nonneg _)]
  have htriple : ∑ x, (√(w x) * A 0 x) * (A 1 x * A 2 x) ≤ (B * √E) * B ^ 2 :=
    (sum_mul_le_sqrt_mul_sqrt univ _ _).trans
      (mul_le_mul (weighted_sqrt_sum w (A 0) hw hB hweight) hpairroot
        (sqrt_nonneg _) (mul_nonneg hB (sqrt_nonneg _)))
  calc
    _ = ∑ x, ((√(w x) * A 0 x) * (A 1 x * A 2 x)) * (A 3 x * A 4 x) := by
      simp only [Fin.prod_univ_five]
      exact sum_congr rfl fun x _ => by ring
    _ ≤ (B * s) ^ 2 * ((B * √E) * B ^ 2) := by
      refine bound_tail _ _ (fun x => mul_nonneg (mul_nonneg (sqrt_nonneg _) (hA 0 x))
          (mul_nonneg (hA 1 x) (hA 2 x))) (fun x => ?_) (sq_nonneg _) htriple
      simpa only [pow_two] using
        mul_le_mul (hinfty 3 x) (hinfty 4 x) (hA 4 x) (mul_nonneg hB hs)
    _ = _ := by ring

end Phi44.Proofs
