module

public import Phi44.Proofs.S1011.Qdiff.Algebra
public import Phi44.Defs.S8b.Flow
import Mathlib.Tactic.Ring

/-! The two quartic-step errors and their difference
(paper lines 3660–3666). -/

open Finset

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N] {ρ : ℝ}

/-- The norm error in Proposition 8.11, with the input and output energies
expressed on the fine and coarse sides of the step. -/
@[expose] public noncomputable def qdiffStepError (b : ℕ) [NeZero b] (j N : ℕ) [NeZero N]
    (ρ t t' ν g ν' g' : ℝ)
    (H : TorusField (b * N) → ℝ) (H' : TorusField N → ℝ) : ℝ :=
  norm4 ρ (fun xs => coordF4 b (j + 1) N t' H' ν' g' xs -
    contractJ b j N ν t (coordF4 b j (b * N) t H ν g) xs -
    ν ^ 4 * g ^ 2 * qdiffNormalize (stepN b j N ν t)
      (quarticProfile b (j + 1) N ν ((b : ℝ) ^ 2 * t)) xs)

public theorem qdiff_transport_step_error {N' : ℕ} [NeZero N'] (e : N = N')
    (j : ℕ) (ρ t t' ν g ν' g' : ℝ) (H : TorusField (b * N) → ℝ) (H' : TorusField N → ℝ) :
    qdiffStepError b j N' ρ t t' ν g ν' g'
      (transportEnergy (congrArg (b * ·) e) H) (transportEnergy e H') =
      qdiffStepError b j N ρ t t' ν g ν' g' H H' := by
  subst N'
  have he {L : ℕ} (f : TorusField L → ℝ) : transportEnergy rfl f = f := by
    funext φ
    congr 1
  rw [he H, he H']

private theorem qdiff_contract_sub {k L S : ℕ} [NeZero L]
    (A : Fin k → Matrix (TorusSite L) (TorusSite S) ℝ)
    (F G : (Fin k → TorusSite L) → ℝ) (ys : Fin k → TorusSite S) :
    contract A (fun xs => F xs - G xs) ys = contract A F ys - contract A G ys := by
  simp only [contract, sub_mul, sum_sub_distrib]

/-- Subtracting the quartic step recursions leaves the contraction of the
difference, a contraction increment and a normalized source increment. -/
public theorem qdiff_steps_subtract {A B : Matrix (TorusSite (b * N)) (TorusSite N) ℝ}
    {F G : (Fin 4 → TorusSite (b * N)) → ℝ}
    {F' G' P Q : (Fin 4 → TorusSite N) → ℝ}
    {u v E₁ E₂ E₃ E₄ E₅ E₆ : ℝ}
    (h₁ : norm4 ρ (fun xs => F' xs - contract (fun _ => A) F xs - u * P xs) ≤ E₁)
    (h₂ : norm4 ρ (fun xs => G' xs - contract (fun _ => B) G xs - v * Q xs) ≤ E₂)
    (h₃ : norm4 ρ (fun xs => contract (fun _ => A) G xs - contract (fun _ => B) G xs) ≤ E₃)
    (h₄ : norm4 ρ (fun xs => P xs - Q xs) ≤ E₄) (h₅ : norm4 ρ Q ≤ E₅)
    (h₆ : |u - v| ≤ E₆) :
    norm4 ρ (fun xs => F' xs - G' xs) ≤
      norm4 ρ (contract (fun _ => A) (fun xs => F xs - G xs)) +
        (E₁ + E₂ + E₃ + (|u| * E₄ + E₆ * E₅)) := by
  let R (xs : Fin 4 → TorusSite N) := F' xs - contract (fun _ => A) F xs - u * P xs
  let S (xs : Fin 4 → TorusSite N) := G' xs - contract (fun _ => B) G xs - v * Q xs
  let T (xs : Fin 4 → TorusSite N) := contract (fun _ => A) G xs - contract (fun _ => B) G xs
  have he : (fun xs => F' xs - G' xs) =
      fun xs => contract (fun _ => A) (fun ys => F ys - G ys) xs +
        (((R xs - S xs) + T xs) + (u * (P xs - Q xs) + (u - v) * Q xs)) := by
    funext xs
    rw [qdiff_contract_sub]
    dsimp only [R, S, T]
    ring
  rw [he]
  refine qdiff_norm_triangle.trans (add_le_add le_rfl ?_)
  refine qdiff_norm_triangle.trans (add_le_add
    (qdiff_norm_triangle.trans (add_le_add (qdiff_norm_sub_bound h₁ h₂) h₃)) ?_)
  exact qdiff_norm_triangle.trans (add_le_add
    (qdiff_norm_mul_bound le_rfl (qdiff_norm_nonneg.trans h₄) h₄)
    (qdiff_norm_mul_bound h₆ (qdiff_norm_nonneg.trans h₅) h₅))

end Phi44.Proofs
