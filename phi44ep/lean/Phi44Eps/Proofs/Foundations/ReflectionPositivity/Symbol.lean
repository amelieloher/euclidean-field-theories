module

public import Phi44Eps.Defs.Core.Kernels
public import Phi44Eps.Proofs.Foundations.ReflectionPositivity.Markov
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The symbol of the resolvent

`symbol_identity`: multiplication by `ω₀(p) + s` is the operator `-Δ + s` on the characters. `sum_steps_of_perm`: a map which permutes the six steps `± eᵢ`, up to signs, commutes with the sum over the
neighbours. Both are used on `ℤ³` and on the torus.
-/

public section

open Finset

namespace Phi44Eps.Proofs.ResolventReflection

theorem lapSymbol_nonneg (p : Space) : 0 ≤ lapSymbol p :=
  mul_nonneg zero_le_two (sum_nonneg fun _ _ => sub_nonneg.mpr (Real.cos_le_one _))

/-- `(-Δ+s)` applied to `(ω₀(p)+s)⁻¹ cos(p·x)` gives `cos(p·x)`; `t = p·x`. -/
theorem symbol_identity {s : ℝ} (hs : 0 < s) (p : Space) (t : ℝ) :
    s * ((lapSymbol p + s)⁻¹ * Real.cos t) + ∑ i, (2 * ((lapSymbol p + s)⁻¹ * Real.cos t) - (lapSymbol p + s)⁻¹ * Real.cos (t + p i) -
      (lapSymbol p + s)⁻¹ * Real.cos (t - p i)) = Real.cos t := by
  have h0 : lapSymbol p + s ≠ 0 := (add_pos_of_nonneg_of_pos (lapSymbol_nonneg p) hs).ne'
  have h1 (i : Fin 3) : 2 * ((lapSymbol p + s)⁻¹ * Real.cos t) - (lapSymbol p + s)⁻¹ * Real.cos (t + p i) -
      (lapSymbol p + s)⁻¹ * Real.cos (t - p i) = (lapSymbol p + s)⁻¹ * Real.cos t * 2 * (1 - Real.cos (p i)) := by
    rw [Real.cos_add, Real.cos_sub]; ring
  simp only [h1]
  rw [← mul_sum]
  calc _ = (lapSymbol p + s)⁻¹ * (lapSymbol p + s) * Real.cos t := by rw [lapSymbol]; ring
    _ = _ := by rw [inv_mul_cancel₀ h0, one_mul]

/-- A map which permutes the steps up to signs commutes with the sum over the neighbours. -/
theorem sum_steps_of_perm {X ι : Type*} [AddCommGroup X] [Fintype ι] {e : ι → X} {ϑ : X → X} (σ : Equiv.Perm ι)
    (h : ∀ i x, (ϑ (x + e i) = ϑ x + e (σ i) ∧ ϑ (x - e i) = ϑ x - e (σ i)) ∨ (ϑ (x + e i) = ϑ x - e (σ i) ∧ ϑ (x - e i) = ϑ x + e (σ i)))
    (u : X → ℝ) (x : X) : ∑ i, (u (ϑ (x + e i)) + u (ϑ (x - e i))) = ∑ i, (u (ϑ x + e i) + u (ϑ x - e i)) := by
  rw [← Equiv.sum_comp σ fun i => u (ϑ x + e i) + u (ϑ x - e i)]
  refine sum_congr rfl fun i _ => ?_
  rcases h i x with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, add_comm]

end Phi44Eps.Proofs.ResolventReflection
