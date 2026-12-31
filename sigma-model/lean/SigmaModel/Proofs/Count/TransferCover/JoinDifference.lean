module

public import SigmaModel.Proofs.Count.TransferCover.FiniteJoin
public import SigmaModel.Proofs.Count.TransferCover.ProductDifference

/-! Continuity of a fixed coefficient of the restoration join (L7023–L7028). -/

public section

namespace SigmaModel

open Classical Bg.Polymer Finset

variable {G I : Type} {n : ℕ} {𝕜 : Type} [RCLike 𝕜]

/-- A common bound of the factors and of their differences gives a finite
Lipschitz constant for a single coefficient of the joined cover. The hypotheses
need only hold for factors in the finite fiber of that coefficient. -/
theorem joinCover_difference_le (supp : I → Finset G)
    (hf : ∀ P : Finset G, {l | supp l ⊆ P}.Finite)
    (K L : WeightFamily 𝕜 n G) (D D' : I → Config G n → 𝕜)
    (P : Finset G) (J : Finset (EdgeOf G)) (V : Config G n)
    (B η : ℝ) (hB : 1 ≤ B) (hη : 0 ≤ η) :
    let S := (joinCover_finite_fiber supp hf P J).toFinset
    let f := Sum.elim (fun l => NormedSpace.exp (D l V) - 1) (fun a => K a.1 a.2 V)
    let g := Sum.elim (fun l => NormedSpace.exp (D' l V) - 1) (fun a => L a.1 a.2 V)
    (∀ E ∈ S, ∀ x ∈ E, ‖f x‖ ≤ B ∧ ‖g x‖ ≤ B ∧ ‖f x - g x‖ ≤ η) →
      ‖joinCover K supp D P J V - joinCover L supp D' P J V‖ ≤
        (∑ E ∈ S, (E.card : ℝ) * B ^ E.card) * η := by
  classical
  intro S f g h
  rw [joinCover_eq_finite_sum supp hf K D, joinCover_eq_finite_sum supp hf L D',
    ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ E ∈ S, ‖joinCoverSummand K supp D P J E V -
        joinCoverSummand L supp D' P J E V‖ := norm_sum_le _ _
    _ ≤ ∑ E ∈ S, (E.card : ℝ) * B ^ E.card * η := by
      apply Finset.sum_le_sum
      intro E hE
      unfold joinCoverSummand
      split_ifs
      · exact norm_prod_sub_le_card E f g B η hB hη
          (fun x hx => (h E hE x hx).1) (fun x hx => (h E hE x hx).2.1)
          (fun x hx => (h E hE x hx).2.2)
      · simp only [sub_self, norm_zero]
        positivity
    _ = _ := by rw [Finset.sum_mul]

end SigmaModel
