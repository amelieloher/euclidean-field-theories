module

public import Phi44.Proofs.S1011.Cum.Transport
import Phi44.Proofs.S1011.Cum.RecursionBound
import Mathlib.Tactic.Ring

/-!
# Transporting the Wick recursion to a fixed starting site

The algebra that turns the multilevel tensor recursion into the
scalar telescoping sum at paper lines 3740–3748.
-/

public section

open scoped Matrix BigOperators

namespace Phi44.Proofs.Cum

variable {N P : ℕ} [NeZero N]

private theorem contract_add_scaled
    (J : Matrix (TorusSite N) (TorusSite P) ℝ) (F G : (Fin 4 → TorusSite N) → ℝ)
    (a : ℝ) (y : Fin 4 → TorusSite P) :
    contract (fun _ => J) (fun u => F u + a * G u) y =
      contract (fun _ => J) F y + a * contract (fun _ => J) G y := by
  simp only [contract, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

/-- At each step, the transported quartic forcing is the difference of
the two fourth-power column masses. This identity allows varying level
sides without identifying fields at different scales. -/
theorem transported_wick_recursion
    {S : ℕ → ℕ} [∀ i, NeZero (S i)] {L : ℕ} [NeZero L]
    (J : (i : ℕ) → Matrix (TorusSite (S i)) (TorusSite (S (i + 1))) ℝ)
    (K : (i : ℕ) → Matrix (TorusSite (S 0)) (TorusSite (S i)) ℝ)
    (C : (i : ℕ) → Matrix (TorusSite (S i)) (TorusSite (S i)) ℝ)
    (B : Matrix (TorusSite L) (TorusSite (S 0)) ℝ)
    (d R : (i : ℕ) → (Fin 4 → TorusSite (S i)) → ℝ)
    (q : ℕ → ℝ) (x : TorusSite (S 0)) (n : ℕ)
    (hK : ∀ i < n, K (i + 1) = K i * J i)
    (hC : ∀ i, (C i)ᵀ = C i)
    (hd : ∀ i < n, ∀ y, d i y = contract (fun _ => (J i)ᵀ) (d (i + 1)) y + R i y) :
    let P i (y : Fin 4 → TorusSite (S i)) := ∑ u, ∏ j, (B * K i) u (y j)
    let Θ i y := contract (fun _ => C i) (P i) y -
      contract (fun _ => J i * C (i + 1) * (J i)ᵀ) (P i) y
    let I i := ∑ u, ((((K i * C i * (K i)ᵀ) * Bᵀ) x u) ^ 4)
    let d₀ i := contract (fun _ => (K i)ᵀ) (d i) (fun _ => x)
    let E i := contract (fun _ => (K i)ᵀ) (fun y => R i y + 6 * q i * Θ i y) (fun _ => x)
    ∀ i < n, d₀ i - d₀ (i + 1) = -6 * q i * (I i - I (i + 1)) + E i := by
  intro P Θ I d₀ E i hi
  let D := J i * C (i + 1) * (J i)ᵀ
  have hD : Dᵀ = D := by simp only [D, Matrix.transpose_mul, Matrix.transpose_transpose, hC, Matrix.mul_assoc]
  have hcol : contract (fun _ => (K i)ᵀ) (Θ i) (fun _ => x) = I i - I (i + 1) := by
    have hh := contract_profile_diagonal (K i) (C i) D B x (hC i) hD
    dsimp only [Θ, P, I]
    have he (F G : (Fin 4 → TorusSite (S i)) → ℝ) :
        contract (fun _ => (K i)ᵀ) (fun y => F y - G y) (fun _ => x) =
          contract (fun _ => (K i)ᵀ) F (fun _ => x) -
          contract (fun _ => (K i)ᵀ) G (fun _ => x) := by
      simp only [contract, sub_mul, Finset.sum_sub_distrib]
    rw [he, contract_compose, contract_compose, hh, ← Finset.sum_sub_distrib, hK i hi]
    simp only [D, Matrix.transpose_mul, Matrix.mul_assoc]
  have hrec : d₀ i = d₀ (i + 1) + contract (fun _ => (K i)ᵀ) (R i) (fun _ => x) := by
    dsimp only [d₀]
    conv_lhs => rw [funext (hd i hi)]
    have he : contract (fun _ => (K i)ᵀ)
        (fun y => contract (fun _ => (J i)ᵀ) (d (i + 1)) y + R i y) (fun _ => x) =
        contract (fun _ => (K i)ᵀ) (contract (fun _ => (J i)ᵀ) (d (i + 1))) (fun _ => x) +
        contract (fun _ => (K i)ᵀ) (R i) (fun _ => x) := by
      simp only [contract, add_mul, Finset.sum_add_distrib]
    -- Only the fine-level moment on the left uses the one-step recursion.
    rw [he, contract_compose, hK i hi, Matrix.transpose_mul]
  have hE : E i = contract (fun _ => (K i)ᵀ) (R i) (fun _ => x) + 6 * q i * (I i - I (i + 1)) :=
    (contract_add_scaled (K i)ᵀ (R i) (Θ i) (6 * q i) (fun _ => x)).trans (by rw [hcol])
  rw [hrec, hE]
  ring

end Phi44.Proofs.Cum
