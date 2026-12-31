module

public import Phi44Eps.Defs.Core.Cumulant
import Phi44Eps.Proofs.Foundations.CumulantDerivative.Insert
import Mathlib.Tactic.Ring

/-!
# The fourth cumulant of a centred field

If the first moments vanish, then `cum(f₀,f₁,f₂,f₃) = E[f₀f₁f₂f₃] - E[f₀f₁]E[f₂f₃] - E[f₀f₂]E[f₁f₃] - E[f₀f₃]E[f₁f₂]`.
-/

public section

open MeasureTheory Finset

namespace Phi44Eps.Proofs.TwoCurrents

private def partsThree : Finset (Finset (Finset (Fin 4))) :=
  {{{1, 2, 3}}, {{1}, {2, 3}}, {{2}, {1, 3}}, {{3}, {1, 2}}, {{1}, {2}, {3}}}

private theorem image_parts :
    (univ : Finset (Finpartition ({1, 2, 3} : Finset (Fin 4)))).image (fun P => P.parts) = partsThree := by
  decide +kernel

private theorem sum_partitions (f : Finset (Finset (Fin 4)) → ℝ) :
    ∑ P : Finpartition ({1, 2, 3} : Finset (Fin 4)), f P.parts =
      f {{1, 2, 3}} + f {{1}, {2, 3}} + f {{2}, {1, 3}} + f {{3}, {1, 2}} + f {{1}, {2}, {3}} := by
  have hi : Set.InjOn (fun P : Finpartition ({1, 2, 3} : Finset (Fin 4)) => P.parts) ↑(univ : Finset (Finpartition ({1, 2, 3} : Finset (Fin 4)))) :=
    fun P _ Q _ h => Finpartition.ext h
  rw [← sum_image (f := f) hi, image_parts, partsThree, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton]
  ring

private theorem partitionSum_four (M : Finset (Fin 4) → ℝ) (h₀ : M {0} = 0) (h₁ : M {1} = 0) (h₂ : M {2} = 0) (h₃ : M {3} = 0) :
    (∑ P : Finpartition (univ : Finset (Fin 4)), (-1 : ℝ) ^ (#P.parts - 1) * (#P.parts - 1).factorial * ∏ B ∈ P.parts, M B) =
      M {0, 1, 2, 3} - M {0, 1} * M {2, 3} - M {0, 2} * M {1, 3} - M {0, 3} * M {1, 2} := by
  have hu : (univ : Finset (Fin 4)) = insert 0 {1, 2, 3} := by decide
  rw [hu, CumulantDerivative.partitionSum_insert (by decide) (by decide) M,
    sum_partitions fun p => (-1 : ℝ) ^ (#p - 1) * (#p - 1).factorial * ∑ B ∈ p, (M (insert 0 B) - M {0} * M B) * ∏ C ∈ p.erase B, M C]
  have e₁ : ({{1}, {2, 3}} : Finset (Finset (Fin 4))).erase {1} = {{2, 3}} := by decide
  have e₂ : ({{1}, {2, 3}} : Finset (Finset (Fin 4))).erase {2, 3} = {{1}} := by decide
  have e₃ : ({{2}, {1, 3}} : Finset (Finset (Fin 4))).erase {2} = {{1, 3}} := by decide
  have e₄ : ({{2}, {1, 3}} : Finset (Finset (Fin 4))).erase {1, 3} = {{2}} := by decide
  have e₅ : ({{3}, {1, 2}} : Finset (Finset (Fin 4))).erase {3} = {{1, 2}} := by decide
  have e₆ : ({{3}, {1, 2}} : Finset (Finset (Fin 4))).erase {1, 2} = {{3}} := by decide
  have e₇ : ({{1}, {2}, {3}} : Finset (Finset (Fin 4))).erase {1} = {{2}, {3}} := by decide
  have e₈ : ({{1}, {2}, {3}} : Finset (Finset (Fin 4))).erase {2} = {{1}, {3}} := by decide
  have e₉ : ({{1}, {2}, {3}} : Finset (Finset (Fin 4))).erase {3} = {{1}, {2}} := by decide
  have c₁ : #({{1, 2, 3}} : Finset (Finset (Fin 4))) = 1 := by decide
  have c₂ : #({{1}, {2, 3}} : Finset (Finset (Fin 4))) = 2 := by decide
  have c₃ : #({{2}, {1, 3}} : Finset (Finset (Fin 4))) = 2 := by decide
  have c₄ : #({{3}, {1, 2}} : Finset (Finset (Fin 4))) = 2 := by decide
  have c₅ : #({{1}, {2}, {3}} : Finset (Finset (Fin 4))) = 3 := by decide
  rw [c₁, c₂, c₃, c₄, c₅, sum_singleton, sum_pair (by decide), sum_pair (by decide), sum_pair (by decide), sum_insert (by decide),
    sum_pair (by decide), e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, erase_singleton, prod_empty, prod_singleton, prod_singleton, prod_singleton,
    prod_singleton, prod_singleton, prod_singleton, prod_pair (by decide), prod_pair (by decide), prod_pair (by decide), h₀, h₁, h₂, h₃]
  simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one]
  norm_num
  ring

/-- The signed fourth cumulant `V₂` of four sites, if the first moments vanish. -/
theorem signedCumulant_four {X : Type*} (μ : Measure (X → ℝ)) (x : Fin 4 → X) (h : ∀ i, ∫ φ, φ (x i) ∂μ = 0) :
    signedCumulant μ x =
      (∫ φ, φ (x 0) * φ (x 1) ∂μ) * (∫ φ, φ (x 2) * φ (x 3) ∂μ) + (∫ φ, φ (x 0) * φ (x 2) ∂μ) * (∫ φ, φ (x 1) * φ (x 3) ∂μ) +
        (∫ φ, φ (x 0) * φ (x 3) ∂μ) * (∫ φ, φ (x 1) * φ (x 2) ∂μ) - ∫ φ, ∏ i, φ (x i) ∂μ := by
  have hs (i : Fin 4) : ∫ φ, ∏ j ∈ {i}, φ (x j) ∂μ = 0 := by simpa only [prod_singleton] using h i
  have hp (i j : Fin 4) (hij : i ≠ j) : ∫ φ, ∏ l ∈ {i, j}, φ (x l) ∂μ = ∫ φ, φ (x i) * φ (x j) ∂μ := by simp only [prod_pair hij]
  have hu : ({0, 1, 2, 3} : Finset (Fin 4)) = univ := by decide
  rw [signedCumulant, jointCumulant, partitionSum_four (fun Q => ∫ φ, ∏ i ∈ Q, φ (x i) ∂μ) (hs 0) (hs 1) (hs 2) (hs 3), hu,
    hp 0 1 (by decide), hp 2 3 (by decide), hp 0 2 (by decide), hp 1 3 (by decide), hp 0 3 (by decide), hp 1 2 (by decide), Fintype.card_fin]
  norm_num
  ring

end Phi44Eps.Proofs.TwoCurrents
