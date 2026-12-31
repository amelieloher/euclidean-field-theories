module

public import Phi44.Defs.S8a.Tensor
public import Phi44.Defs.S8a.Symbols
import Phi44.Proofs.S8b.Coef.TorusMomentAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Averaging the projected cubic moment

The constant row sum gives the total of the cubic sandwich. Combining the
two finite moment identities cancels the reference mass total and leaves
the difference of the transported second moment and the reference second
moment (paper lines 2158–2160).
-/

open Matrix Finset

namespace Phi44.Proofs

private theorem coef_torus_rowWeight_reindex {α : Type*} [Fintype α] [AddGroup α]
    (F : α → α → ℝ) :
    (∑ x : α, ∑ y : α, F x y) = ∑ x : α, ∑ z : α, F x (x + z) := by
  apply sum_congr rfl
  intro x _
  exact (Fintype.sum_equiv (Equiv.addLeft x) (fun z : α => F x (x + z))
    (fun z : α => F x z) (fun _ => rfl)).symm

/-- A projected second moment is the normalized weighted average of the
fine kernel against the projected two-row weight. -/
public theorem coef_torus_projected_moment
    {N S : ℕ} [NeZero N] [NeZero S] (H : Matrix (TorusSite S) (TorusSite N) ℝ)
    (D : Matrix (TorusSite S) (TorusSite S) ℝ)
    (hS : MatrixTranslationInvariant (Hᵀ * D * H)) (M c d : ℝ)
    (hd : d ≠ 0) (hH : ∀ x, ∑ u, H x u = c * d) :
    let W (x y : TorusSite S) := ∑ u, ∑ v, H x u * H y v * firstCoordSq (v - u)
    secondMoment (Hᵀ * D * H) - matrixTotal (Hᵀ * D * H) * M / d ^ 2 =
      (N : ℝ)⁻¹ ^ 4 * ∑ x, ∑ z, D x (x + z) * (W x (x + z) - c ^ 2 * M) := by
  intro W
  have h₂ : secondMoment (Hᵀ * D * H) = (N : ℝ)⁻¹ ^ 4 * ∑ x, ∑ y, D x y * W x y :=
    coef_torus_sandwich_moment_average H D hS firstCoordSq
  have h₀ : matrixTotal (Hᵀ * D * H) = (N : ℝ)⁻¹ ^ 4 * ∑ x, ∑ y, D x y * (c * d) ^ 2 := by
    have hu (x y : TorusSite S) : (∑ u, ∑ v, H x u * H y v) = (c * d) ^ 2 := by
      simp only [← mul_sum, hH, ← sum_mul, pow_two]
    simpa only [one_mul, mul_one, hu, matrixTotal] using
      coef_torus_sandwich_moment_average H D hS (fun _ => 1)
  have he : matrixTotal (Hᵀ * D * H) * M / d ^ 2 =
      (N : ℝ)⁻¹ ^ 4 * ∑ x, ∑ y, D x y * (c ^ 2 * M) := by
    rw [h₀, mul_assoc, mul_div_assoc, mul_div_assoc]
    simp only [sum_mul, mul_assoc]
    congr 1
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    field_simp
  rw [h₂, he, ← mul_sub, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib, ← mul_sub]
  exact congrArg ((N : ℝ)⁻¹ ^ 4 * ·)
    (coef_torus_rowWeight_reindex (fun x y => D x y * (W x y - c ^ 2 * M)))

end Phi44.Proofs
