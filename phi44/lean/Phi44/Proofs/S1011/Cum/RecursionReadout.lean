module

public import Phi44.Proofs.S1011.Cum.TransportedRecursion
import Phi44.Proofs.S1011.Cum.RecursionBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantitative readout of the Wick recursion

The exponentially decreasing row factors and the consecutive
coupling increments control the sum in Lemma 11.7, paper lines 3740–3748.
-/

public section

open scoped Matrix BigOperators

namespace Phi44.Proofs.Cum

theorem wick_recursion_readout
    {S : ℕ → ℕ} [∀ i, NeZero (S i)] {L : ℕ} [NeZero L]
    (J : (i : ℕ) → Matrix (TorusSite (S i)) (TorusSite (S (i + 1))) ℝ)
    (K : (i : ℕ) → Matrix (TorusSite (S 0)) (TorusSite (S i)) ℝ)
    (C : (i : ℕ) → Matrix (TorusSite (S i)) (TorusSite (S i)) ℝ)
    (B : Matrix (TorusSite L) (TorusSite (S 0)) ℝ)
    (d R : (i : ℕ) → (Fin 4 → TorusSite (S i)) → ℝ)
    (q : ℕ → ℝ) (x : TorusSite (S 0)) (n : ℕ) (hn : 0 < n)
    (hK₀ : K 0 = 1) (hK : ∀ i < n, K (i + 1) = K i * J i)
    (hC : ∀ i, (C i)ᵀ = C i)
    (hd : ∀ i < n, ∀ y, d i y = contract (fun _ => (J i)ᵀ) (d (i + 1)) y + R i y)
    {A D E G Imax Q δ : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (hE : 0 ≤ E) (hG : 0 ≤ G)
    (hImax : 0 ≤ Imax) (hδ : 0 ≤ δ)
    (hrow : ∀ i ≤ n, (∑ z, |K i x z|) ^ 4 ≤ A * (1 / 4 : ℝ) ^ i)
    (hterminal : ∀ y, |d n y| ≤ D)
    (hq : ∀ i < n, |q (i + 1) - q i| ≤ δ) (hqn : |q n| ≤ Q)
    (hI : ∀ i < n, |∑ u, ((((K (i + 1) * C (i + 1) * (K (i + 1))ᵀ) * Bᵀ) x u) ^ 4)| ≤
      Imax * (1 / 2 : ℝ) ^ i) :
    let P i (y : Fin 4 → TorusSite (S i)) := ∑ u, ∏ j, (B * K i) u (y j)
    let Θ i y := contract (fun _ => C i) (P i) y -
      contract (fun _ => J i * C (i + 1) * (J i)ᵀ) (P i) y
    (∀ i < n, ∀ y, |R i y + 6 * q i * Θ i y| ≤ E + G * (1 / 2 : ℝ) ^ (n - i)) →
    |d 0 (fun _ => x) + 6 * q 0 * ∑ u, ((((C 0) * Bᵀ) x u) ^ 4)| ≤
      (A * D + 12 * Q * Imax) * (1 / 2 : ℝ) ^ n +
      2 * (A * (E + G * (1 / 2 : ℝ) ^ n) + 6 * δ * Imax) := by
  intro P Θ hR
  let I i := ∑ u, ((((K i * C i * (K i)ᵀ) * Bᵀ) x u) ^ 4)
  let d₀ i := contract (fun _ => (K i)ᵀ) (d i) (fun _ => x)
  let E₀ i := contract (fun _ => (K i)ᵀ) (fun y => R i y + 6 * q i * Θ i y) (fun _ => x)
  have heq : ∀ i < n, d₀ i - d₀ (i + 1) = -6 * q i * (I i - I (i + 1)) + E₀ i :=
    transported_wick_recursion J K C B d R q x n hK hC hd
  have hproj (i : ℕ) (hi : i ≤ n) (T : (Fin 4 → TorusSite (S i)) → ℝ) {a : ℝ} (ha : 0 ≤ a)
      (hT : ∀ y, |T y| ≤ a) :
      |contract (fun _ => (K i)ᵀ) T (fun _ => x)| ≤ a * (A * (1 / 4 : ℝ) ^ i) := by
    refine (contract_row_bound (fun _ => (K i)ᵀ) T (fun _ => x) a hT).trans ?_
    simp only [Matrix.transpose_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left (hrow i hi) ha
  have hE₀ (i : ℕ) (hi : i < n) :
      |E₀ i| ≤ (A * (E + G * (1 / 2 : ℝ) ^ n)) * (1 / 2 : ℝ) ^ i := by
    have hdyad : (1 / 4 : ℝ) ^ i * (1 / 2 : ℝ) ^ (n - i) =
        (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ i := by
      rw [show (1 / 4 : ℝ) = (1 / 2) * (1 / 2) by norm_num, mul_pow, mul_assoc,
        ← pow_add, Nat.add_sub_of_le hi.le, mul_comm]
    have hdec : (1 / 4 : ℝ) ^ i ≤ (1 / 2 : ℝ) ^ i := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    refine (hproj i hi.le _ (by positivity) (hR i hi)).trans ?_
    calc
      _ = A * E * (1 / 4 : ℝ) ^ i + A * G * ((1 / 4 : ℝ) ^ i * (1 / 2 : ℝ) ^ (n - i)) := by ring
      _ ≤ A * E * (1 / 2 : ℝ) ^ i + A * G * ((1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ i) := by
        rw [hdyad]
        exact add_le_add (mul_le_mul_of_nonneg_left hdec (mul_nonneg hA hE)) le_rfl
      _ = _ := by ring
  have hdn : |d₀ n| ≤ A * D * (1 / 2 : ℝ) ^ n := calc
    _ ≤ D * (A * (1 / 4 : ℝ) ^ n) := hproj n le_rfl _ hD hterminal
    _ = A * D * (1 / 4 : ℝ) ^ n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)
  have hIn : |I n| ≤ 2 * Imax * (1 / 2 : ℝ) ^ n := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    refine (hI j (Nat.lt_succ_self _)).trans_eq ?_
    rw [pow_succ]
    ring
  have hd₀ : d₀ 0 = d 0 (fun _ => x) := by
    dsimp only [d₀]
    rw [hK₀, Matrix.transpose_one, contract]
    simp only [Matrix.one_apply]
    have h (u : Fin 4 → TorusSite (S 0)) :
        (∏ j, if u j = x then (1 : ℝ) else 0) = if u = (fun _ => x) then 1 else 0 := by
      by_cases he : u = fun _ => x
      · simp [he]
      · rw [ite_eq_right he]
        obtain ⟨j, hj⟩ := Function.ne_iff.mp he
        exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
    simp only [h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hI₀ : I 0 = ∑ u, ((((C 0) * Bᵀ) x u) ^ 4) := by
    simp only [I, hK₀, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  rw [← hd₀, ← hI₀]
  apply (transported_recursion_bound d₀ q I E₀ n heq (by positivity) hδ hImax hE₀ hq hI).trans
  have hterm : 6 * |q n| * |I n| ≤ 12 * Q * Imax * (1 / 2 : ℝ) ^ n := calc
    _ ≤ 6 * Q * (2 * Imax * (1 / 2 : ℝ) ^ n) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hqn (by norm_num)) hIn (abs_nonneg _)
        (mul_nonneg (by norm_num) ((abs_nonneg _).trans hqn))
    _ = _ := by ring
  calc
    _ ≤ A * D * (1 / 2 : ℝ) ^ n + 12 * Q * Imax * (1 / 2 : ℝ) ^ n + _ :=
      add_le_add (add_le_add hdn hterm) le_rfl
    _ = _ := by ring

end Phi44.Proofs.Cum
