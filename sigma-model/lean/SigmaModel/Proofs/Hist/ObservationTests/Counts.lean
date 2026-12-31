module

public import SigmaModel.Statements.Hist.DataFacts
public import SigmaModel.Proofs.Compact.PassExtension.Counts

/-!
# The labels and blocks of the literal tests (P2:L1878)

Target: the fields `labelsAt`, `blockSize` and `cutoffCount` of
`HistoryObservationTests`. The bounds depend on the block side and the radii only.
-/

public section

open SigmaModel.Compact SigmaModel.CompactPass

namespace SigmaModel.HistObsTests

variable (g : Grid)

theorem card_block (hg : g.Legal) (x : g.Y) :
    (Finset.univ.filter fun y : g.X => g.index y = x).card ≤ (g.L + 1) ^ 2 :=
  CompactMargins.block_card g hg x

private theorem card_bonds {R : ℕ} [NeZero R] (P : Finset (Site R R)) :
    (Finset.univ.filter fun e : Bond R => e.1 ∈ P).card ≤ 2 * P.card :=
  bond_count _ P fun _ he => (Finset.mem_filter.mp he).2

theorem card_labels (hg : g.Legal) (x : g.Y) :
    (Finset.univ.filter fun j : g.TestLabel => g.testCentre j = x).card ≤
      4 * (g.L + 1) ^ 2 + 6 := by
  classical
  let B : Finset g.X := Finset.univ.filter fun y => g.index y = x
  let F : Finset (Bond g.fine) := Finset.univ.filter fun e => e.1 ∈ B
  let C : Finset (Bond g.coarse) := Finset.univ.filter fun e => e.1 ∈ ({x} : Finset g.Y)
  have hB : B.card ≤ (g.L + 1) ^ 2 := card_block g hg x
  have hF : F.card ≤ 2 * (g.L + 1) ^ 2 :=
    (card_bonds B).trans (Nat.mul_le_mul_left 2 hB)
  have hC : C.card ≤ 2 := (card_bonds {x}).trans (by simp)
  let i₁ : Bond g.fine → g.TestLabel := fun e => .inl (.inl e)
  let i₂ : g.Y → g.TestLabel := fun y => .inl (.inr y)
  let i₃ : Bond g.coarse → g.TestLabel := fun e => .inr (.inl (.inl e))
  let i₄ : Bond g.coarse → g.TestLabel := fun e => .inr (.inl (.inr (.inl e)))
  let i₅ : g.X → g.TestLabel := fun y => .inr (.inl (.inr (.inr y)))
  let i₆ : g.Y → g.TestLabel := fun y => .inr (.inr (.inl y))
  let i₇ : g.X → g.TestLabel := fun y => .inr (.inr (.inr y))
  let S := F.image i₁ ∪ ({x} : Finset g.Y).image i₂ ∪ C.image i₃ ∪ C.image i₄ ∪
    B.image i₅ ∪ ({x} : Finset g.Y).image i₆ ∪ B.image i₇
  have hsub : (Finset.univ.filter fun j : g.TestLabel => g.testCentre j = x) ⊆ S := by
    intro j hj
    have h := (Finset.mem_filter.mp hj).2
    simp only [S, Finset.mem_union]
    match j, h with
    | .inl (.inl e), h =>
      exact .inl (.inl (.inl (.inl (.inl (.inl (Finset.mem_image_of_mem i₁
        (by simpa [F, B, Grid.testCentre] using h)))))))
    | .inl (.inr y), h =>
      exact .inl (.inl (.inl (.inl (.inl (.inr (Finset.mem_image_of_mem i₂
        (Finset.mem_singleton.mpr h)))))))
    | .inr (.inl (.inl e)), h =>
      exact .inl (.inl (.inl (.inl (.inr (Finset.mem_image_of_mem i₃
        (by simpa [C, Grid.testCentre] using h))))))
    | .inr (.inl (.inr (.inl e))), h =>
      exact .inl (.inl (.inl (.inr (Finset.mem_image_of_mem i₄
        (by simpa [C, Grid.testCentre] using h)))))
    | .inr (.inl (.inr (.inr y))), h =>
      exact .inl (.inl (.inr (Finset.mem_image_of_mem i₅
        (by simpa [B, Grid.testCentre] using h))))
    | .inr (.inr (.inl y)), h =>
      exact .inl (.inr (Finset.mem_image_of_mem i₆ (Finset.mem_singleton.mpr h)))
    | .inr (.inr (.inr y)), h =>
      exact .inr (Finset.mem_image_of_mem i₇ (by simpa [B, Grid.testCentre] using h))
  refine (Finset.card_le_card hsub).trans ?_
  have hu : ∀ a b : Finset g.TestLabel, ∀ m k, a.card ≤ m → b.card ≤ k →
      (a ∪ b).card ≤ m + k := fun a b m k ha hb =>
    (Finset.card_union_le a b).trans (Nat.add_le_add ha hb)
  have h := hu _ _ _ _ (hu _ _ _ _ (hu _ _ _ _ (hu _ _ _ _ (hu _ _ _ _ (hu _ _ _ _
    ((Finset.card_image_le (f := i₁)).trans hF)
    ((Finset.card_image_le (f := i₂) (s := {x})).trans (Finset.card_singleton x).le))
    ((Finset.card_image_le (f := i₃)).trans hC))
    ((Finset.card_image_le (f := i₄)).trans hC))
    ((Finset.card_image_le (f := i₅)).trans hB))
    ((Finset.card_image_le (f := i₆) (s := {x})).trans (Finset.card_singleton x).le))
    ((Finset.card_image_le (f := i₇)).trans hB)
  exact h.trans (by omega)

theorem card_blockSize (hg : g.Legal) (x : g.Y) :
    (Finset.univ.filter fun z : g.X ⊕ g.Y => Sum.elim g.index id z = x).card ≤
      (g.L + 1) ^ 2 + 1 := by
  classical
  have hsub : (Finset.univ.filter fun z : g.X ⊕ g.Y => Sum.elim g.index id z = x) ⊆
      (Finset.univ.filter fun y : g.X => g.index y = x).image Sum.inl ∪ {Sum.inr x} := by
    intro z hz
    have h := (Finset.mem_filter.mp hz).2
    cases z with
    | inl y =>
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simpa using h))
    | inr y =>
      exact Finset.mem_union_right _ (by simpa using h)
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  exact Nat.add_le_add (Finset.card_image_le.trans (card_block g hg x))
    (Finset.card_singleton _).le

/-- The blocks read by the cutoffs. -/
@[expose] def obsPatch (rcut : ℕ) : g.X ⊕ g.Y → Finset g.Y
  | .inl x => (ball x (rcut + 1)).image g.index
  | .inr Y => {Y}

private theorem ball_symm {R : ℕ} [NeZero R] {x y : Site R R} {r : ℕ} (h : y ∈ ball x r) :
    x ∈ ball y r := by
  rw [mem_ball_iff] at h ⊢
  unfold siteMaxDist at h ⊢
  rwa [← neg_sub x.1 y.1, ← neg_sub x.2 y.2, ZMod.natAbs_valMinAbs_neg,
    ZMod.natAbs_valMinAbs_neg]

theorem card_cutoffs (hg : g.Legal) (rcut : ℕ) (M : Finset g.Y) :
    (Finset.univ.filter fun z => (obsPatch g rcut z ∩ M).Nonempty).card ≤
      M.card * (g.L + 1) ^ 2 * (2 * (rcut + 1) + 1) ^ 2 + M.card := by
  classical
  let A : Finset g.X := M.biUnion fun Y => Finset.univ.filter fun y => g.index y = Y
  let B : Finset g.X := A.biUnion fun y => ball y (rcut + 1)
  have hA : A.card ≤ M.card * (g.L + 1) ^ 2 :=
    Finset.card_biUnion_le_card_mul _ _ _ fun Y _ => card_block g hg Y
  have hB : B.card ≤ M.card * (g.L + 1) ^ 2 * (2 * (rcut + 1) + 1) ^ 2 :=
    (Finset.card_biUnion_le_card_mul _ _ _ fun y _ => ball_card y (rcut + 1)).trans
      (Nat.mul_le_mul_right _ hA)
  have hsub : (Finset.univ.filter fun z => (obsPatch g rcut z ∩ M).Nonempty) ⊆
      B.image Sum.inl ∪ M.image Sum.inr := by
    intro z hz
    obtain ⟨Y, hY⟩ := (Finset.mem_filter.mp hz).2
    obtain ⟨hp, hM⟩ := Finset.mem_inter.mp hY
    cases z with
    | inl x =>
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp
      refine Finset.mem_union_left _ (Finset.mem_image_of_mem _
        (Finset.mem_biUnion.mpr ⟨y, ?_, ball_symm hy⟩))
      exact Finset.mem_biUnion.mpr ⟨_, hM, by simp⟩
    | inr Z =>
      obtain rfl := Finset.mem_singleton.mp hp
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hM)
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  exact Nat.add_le_add (Finset.card_image_le.trans hB) Finset.card_image_le

end SigmaModel.HistObsTests
