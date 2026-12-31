module

public import Phi44.Defs.S1011.Chains
public import Phi44.Defs.S7b.ConditionalLaw
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring

/-!
# The indexed Wick recursion on a common link

The tower identities and the Gaussian Wick conditional expectation
give (e.recursion), paper lines 3710–3715.
-/

public section

open MeasureTheory
open scoped Matrix

namespace Phi44.Proofs.Cum

variable {b N : ℕ} [NeZero N]

/-- Subtract the two tower identities and resolve the reference conditional
mean using its fourth tensor contraction. -/
theorem wick_recursion_link (μA μB : Measure (TorusField (b * N)))
    (μA' μB' : Measure (TorusField N))
    (PA PB P : TorusField N → ℝ)
    (F : TorusField (b * N) → ℝ) (F' : (Fin 4 → TorusSite N) → TorusField N → ℝ)
    (J : Matrix (TorusSite (b * N)) (TorusSite N) ℝ) (y : Fin 4 → TorusSite (b * N))
    (hA : (∫ x, F x ∂μA) = ∫ z, PA z ∂μA')
    (hB : (∫ x, F x ∂μB) = ∫ z, PB z ∂μB')
    (hP : ∀ z, P z = contract (fun _ => Jᵀ) (fun u => F' u z) y)
    (hFA : ∀ u, Integrable (F' u) μA') (hFB : ∀ u, Integrable (F' u) μB')
    (hPA : Integrable PA μA') (hPB : Integrable PB μA') (hPB' : Integrable PB μB') :
    let d := fun u => (∫ z, F' u z ∂μA') - ∫ z, F' u z ∂μB'
    let R := (∫ z, PA z - PB z ∂μA') +
      ((∫ z, PB z - P z ∂μA') - ∫ z, PB z - P z ∂μB')
    (∫ x, F x ∂μA) - (∫ x, F x ∂μB) = contract (fun _ => Jᵀ) d y + R := by
  let k (u : Fin 4 → TorusSite N) := ∏ j, Jᵀ (u j) (y j)
  have he (z : TorusField N) : P z = ∑ u, F' u z * k u := hP z
  have ht (τ : Measure (TorusField N)) (h : ∀ u, Integrable (F' u) τ) :
      Integrable P τ ∧ (∫ z, P z ∂τ) = ∑ u, (∫ z, F' u z ∂τ) * k u := by
    rw [funext he]
    exact ⟨integrable_finsetSum _ (fun u _ => (h u).mul_const _),
      by rw [integral_finsetSum _ (fun u _ => (h u).mul_const _)]; simp only [integral_mul_const]⟩
  obtain ⟨hiA, heA⟩ := ht μA' hFA
  obtain ⟨hiB, heB⟩ := ht μB' hFB
  dsimp only
  rw [hA, hB, integral_sub hPA hPB, integral_sub hPB hiA, integral_sub hPB' hiB, heA, heB]
  change _ = (∑ u, ((∫ z, F' u z ∂μA') - ∫ z, F' u z ∂μB') * k u) + _
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

end Phi44.Proofs.Cum
