module

public import SigmaModel.Proofs.Moves.ObservationSelectors.WindowBond
public import SigmaModel.Proofs.Moves.ObservationSelectors.ReadWeight

/-!
# Match invariance of local power tests
P2:L1686–1706, L1726–1738, L1769.

The square power and the truncated weighted energy are sums over the internal
bonds of a read window, with coefficients determined by its distance function.
-/

public section

open SigmaModel.Compact SigmaModel.MovesMixture SigmaModel.CompactPenaltyRegularity

namespace SigmaModel.CompactObservationSelectors

noncomputable section

variable {R R' n : ℕ} [NeZero R] [NeZero R']
variable {A : Finset (Site R R)} {A' : Finset (Site R' R')} {σ : A ≃ A'}
variable {q : Config (Site R R) n} {q' : Config (Site R' R') n}
variable (E : InnerBond A ≃ InnerBond A')
  (hE : ∀ e, Joins (E e).val (σ ⟨e.val.1, e.2.1⟩).val (σ ⟨e.val.tip, e.2.2⟩).val)

include hE

theorem squarePower_match {y : Site R R} {y' : Site R' R'} {l : ℕ}
    (hl : ball y l ⊆ A) (hl' : ball y' l ⊆ A')
    (hball : ∀ x : A, x.val ∈ ball y l ↔ (σ x).val ∈ ball y' l)
    (hq : ∀ x : A, q x.val = q' (σ x).val) :
    squarePower q y l = squarePower q' y' l := by
  classical
  unfold squarePower
  rw [sum_innerBond A _ (fun e h => ite_eq_right (fun he => h ⟨hl he.1, hl he.2⟩)),
    sum_innerBond A' _ (fun e h => ite_eq_right (fun he => h ⟨hl' he.1, hl' he.2⟩))]
  refine Fintype.sum_equiv E _ _ fun e => ?_
  have hch := chord_innerBond hq e (hE e)
  simp only [hch]
  have hm : e.val.1 ∈ ball y l ∧ e.val.tip ∈ ball y l ↔
      (E e).val.1 ∈ ball y' l ∧ (E e).val.tip ∈ ball y' l := by
    rcases hE e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁, h₂]
      exact and_congr (hball ⟨e.val.1, e.2.1⟩) (hball ⟨e.val.tip, e.2.2⟩)
    · rw [h₁, h₂, and_comm]
      exact and_congr (hball ⟨e.val.tip, e.2.2⟩) (hball ⟨e.val.1, e.2.1⟩)
  simp only [hm]

theorem Ezero_match (d : Tests) (x : A)
    (hd : ∀ a b : A, siteDist (σ a).val (σ b).val = siteDist a.val b.val)
    (hL : ∀ e, bondDistance x.val e ≤ d.rcut → e.1 ∈ A ∧ e.tip ∈ A)
    (hL' : ∀ e, bondDistance (σ x).val e ≤ d.rcut → e.1 ∈ A' ∧ e.tip ∈ A')
    (hq : ∀ a : A, q a.val = q' (σ a).val) :
    d.Ezero q x.val = d.Ezero q' (σ x).val := by
  classical
  unfold Tests.Ezero
  rw [sum_innerBond A _ (fun e h => ite_eq_right (fun he => h (hL e he))),
    sum_innerBond A' _ (fun e h => ite_eq_right (fun he => h (hL' e he)))]
  refine Fintype.sum_equiv E _ _ fun e => ?_
  have hB : bondDistance (σ x).val (E e).val = bondDistance x.val e.val := by
    unfold bondDistance
    rcases hE e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁, h₂, hd x ⟨e.val.1, e.2.1⟩, hd x ⟨e.val.tip, e.2.2⟩]
    · rw [h₁, h₂, hd x ⟨e.val.1, e.2.1⟩, hd x ⟨e.val.tip, e.2.2⟩, min_comm]
  simp only [hB, chord_innerBond hq e (hE e)]

end
end SigmaModel.CompactObservationSelectors
