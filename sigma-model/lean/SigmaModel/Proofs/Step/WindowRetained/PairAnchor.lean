module

public import SigmaModel.Statements.Step.LowMomentsAssembly

/-! Ordered-pair anchors in the retained comparison, L1924 and L2012. -/

public section

namespace SigmaModel.WindowRetained

open Finset

/-- A symmetric ordered-pair sum can move its mean anchor to the first factor. -/
theorem sum_pair_anchor {Λ R : Type*} [Field R] [CharZero R] (L : Finset Λ)
    (a : Λ → R) (c : Λ → Λ → R) (hc : ∀ i j, c i j = c j i) :
    (∑ p ∈ L ×ˢ L, ((a p.1 + a p.2) / 2) * c p.1 p.2) =
      ∑ p ∈ L ×ˢ L, a p.1 * c p.1 p.2 := by
  rw [Finset.sum_product, Finset.sum_product]
  have he : (∑ i ∈ L, ∑ j ∈ L, a j * c i j) =
      ∑ i ∈ L, ∑ j ∈ L, a i * c i j := by
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [hc j i]
  calc
    _ = (∑ i ∈ L, ∑ j ∈ L, a i * c i j) / 2 +
        (∑ i ∈ L, ∑ j ∈ L, a j * c i j) / 2 := by
      simp_rw [add_div, add_mul, div_mul_eq_mul_div, sum_add_distrib, sum_div]
    _ = _ := by
      rw [he]
      ring

end SigmaModel.WindowRetained
