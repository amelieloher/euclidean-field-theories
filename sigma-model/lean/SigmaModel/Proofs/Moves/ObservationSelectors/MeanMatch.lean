module

public import SigmaModel.Defs.Moves.Match
public import SigmaModel.Proofs.Compact.Margins.Grid

/-!
# Matching the block means of CompactObservationSelectors
P2:L1710–1714, L1769.

Fine offsets preserve the even bump, and the matched blocks have the same denominator.
-/

public section

open SigmaModel.Compact

namespace SigmaModel.CompactObservationSelectors

private theorem bump_coordinate_eq {φ : ℝ → ℝ} (hφ : IsBump φ) {g g' : Grid}
    {y y' x x' : ℕ} {sg : ℤ} (hw : g.width y = g'.width y')
    (hx : axisStart g.L g.remainder y ≤ x) (hx' : axisStart g'.L g'.remainder y' ≤ x')
    (h : if sg = 1 then x - axisStart g.L g.remainder y = x' - axisStart g'.L g'.remainder y'
      else (x - axisStart g.L g.remainder y) +
        (x' - axisStart g'.L g'.remainder y') + 1 = g.width y) :
    φ (g.coord y x) = φ (g'.coord y' x') := by
  unfold Grid.coord
  rw [← hw, ← Nat.cast_sub hx, ← Nat.cast_sub hx']
  split at h
  · rw [h]
  · have h' : ((x - axisStart g.L g.remainder y : ℕ) : ℝ) +
        ((x' - axisStart g'.L g'.remainder y' : ℕ) : ℝ) + 1 = g.width y := by exact_mod_cast h
    have he : (((x' - axisStart g'.L g'.remainder y' : ℕ) : ℝ) -
        ((g.width y : ℝ) - 1) / 2) = -(((x - axisStart g.L g.remainder y : ℕ) : ℝ) -
          ((g.width y : ℝ) - 1) / 2) := by linarith
    rw [he, neg_div, hφ.even]

noncomputable section

variable {g g' : Grid} {A : Finset g.Y} {A' : Finset g'.Y} {s : ℕ}
  {m : Match A A' s} (P : RulePatchMap g.index id g'.index id m)

private def fineOver (Y : neighbourhood A s) :
    {x : g.X // g.index x = Y.val} ≃ {x : g'.X // g'.index x = (m.equiv Y).val} := by
  let onBlock := P.fine.subtypeEquiv
    (p := fun x => g.index x.val = Y.val)
    (q := fun x => g'.index x.val = (m.equiv Y).val) fun x => by
      rw [P.fine_block]
      constructor
      · intro h
        rw [show (⟨g.index x.val, x.property⟩ : neighbourhood A s) = Y from Subtype.ext h]
      · intro h
        exact congrArg Subtype.val (m.equiv.injective (Subtype.ext h))
  let inPatch : {x : g.X // g.index x = Y.val} ≃
      {x : {x : g.X // g.index x ∈ neighbourhood A s} // g.index x.val = Y.val} :=
    { toFun x := ⟨⟨x.val, by rw [x.property]; exact Y.property⟩, x.property⟩
      invFun x := ⟨x.val.val, x.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  let inPatch' : {x : g'.X // g'.index x = (m.equiv Y).val} ≃
      {x : {x : g'.X // g'.index x ∈ neighbourhood A' s} //
        g'.index x.val = (m.equiv Y).val} :=
    { toFun x := ⟨⟨x.val, by rw [x.property]; exact (m.equiv Y).property⟩, x.property⟩
      invFun x := ⟨x.val.val, x.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  exact inPatch.trans (onBlock.trans inPatch'.symm)

private theorem fineOver_apply (Y : neighbourhood A s) (x : {x : g.X // g.index x = Y.val}) :
    (fineOver P Y x).val = (P.fine ⟨x.val, by rw [x.property]; exact Y.property⟩).val := rfl

private theorem raw_fineOver (Y : neighbourhood A s) (x : {x : g.X // g.index x = Y.val})
    (hP : P.GridOffsets) (hg : g.Legal) (hg' : g'.Legal) {φ : ℝ → ℝ} (hφ : IsBump φ) :
    g.raw φ Y.val x.val = g'.raw φ (m.equiv Y).val (fineOver P Y x).val := by
  let x' := fineOver P Y x
  have hx₀ := CompactMargins.block_bounds g hg x.val
  have hx₁ := CompactMargins.block_bounds g' hg' x'.val
  rw [x.property] at hx₀
  rw [x'.property] at hx₁
  have hu (j : Fin 2) := hP ⟨x.val, by rw [x.property]; exact Y.property⟩ j
  have heq₀ := hu 0
  have heq₁ := hu 1
  simp only [ite_true, Fin.isValue, one_ne_zero, ite_false, ← fineOver_apply, x.property,
    (fineOver P Y x).property] at heq₀ heq₁
  simp only [Grid.raw, x.property, (fineOver P Y x).property, ite_true]
  rw [bump_coordinate_eq hφ heq₀.1 hx₀.1.1 hx₁.1.1 heq₀.2,
    bump_coordinate_eq hφ heq₁.1 hx₀.2.1 hx₁.2.1 heq₁.2]

private theorem denominator_on_block (g : Grid) (φ : ℝ → ℝ) (Y : g.Y) :
    ∑ x : g.X, g.raw φ Y x = ∑ x : {x : g.X // g.index x = Y}, g.raw φ Y x.val := by
  let S := g.block Y
  have hS : ∑ x ∈ S, g.raw φ Y x = ∑ x : g.X, g.raw φ Y x := by
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
    have hx' : g.index x ≠ Y := by simpa [S, Grid.block] using hx
    simp [Grid.raw, hx']
  rw [← hS, ← Finset.sum_coe_sort S (g.raw φ Y)]
  let E : S ≃ {x : g.X // g.index x = Y} :=
    Equiv.subtypeEquivRight (fun x => by simp [S, Grid.block])
  exact Fintype.sum_equiv E _ _ fun x => rfl

private theorem mean_on_block {n : ℕ} (g : Grid) (φ : ℝ → ℝ) (Y : g.Y) (q : Config g.X n) :
    g.mean φ q Y = ∑ x : {x : g.X // g.index x = Y}, g.Q φ Y x.val • (q x.val : Amb n) := by
  let S := g.block Y
  unfold Grid.mean
  have hS : ∑ x ∈ S, g.Q φ Y x • (q x : Amb n) =
      ∑ x : g.X, g.Q φ Y x • (q x : Amb n) := by
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
    have hx' : g.index x ≠ Y := by simpa [S, Grid.block] using hx
    simp [Grid.Q, Grid.raw, hx']
  rw [← hS, ← Finset.sum_coe_sort S (fun x => g.Q φ Y x • (q x : Amb n))]
  let E : S ≃ {x : g.X // g.index x = Y} :=
    Equiv.subtypeEquivRight (fun x => by simp [S, Grid.block])
  exact Fintype.sum_equiv E _ _ fun x => rfl

/-- The block means agree whenever the fine signatures agree on the lifted patch. -/
theorem mean_on_match {n : ℕ} {φ : ℝ → ℝ} (hφ : IsBump φ) (hg : g.Legal) (hg' : g'.Legal)
    (hP : P.GridOffsets) {q : Config g.X n} {q' : Config g'.X n}
    (h : ∀ x, q x.val = q' (P.fine x).val) (Y : neighbourhood A s) :
    g.mean φ q Y.val = g'.mean φ q' (m.equiv Y).val := by
  have hden : ∑ x : g.X, g.raw φ Y.val x = ∑ x : g'.X, g'.raw φ (m.equiv Y).val x := by
    rw [denominator_on_block, denominator_on_block]
    exact Fintype.sum_equiv (fineOver P Y) _ _ fun x => raw_fineOver P Y x hP hg hg' hφ
  rw [mean_on_block, mean_on_block]
  refine Fintype.sum_equiv (fineOver P Y) _ _ fun x => ?_
  have hx := h ⟨x.val, by rw [x.property]; exact Y.property⟩
  rw [← fineOver_apply] at hx
  rw [hx, Grid.Q, Grid.Q, raw_fineOver P Y x hP hg hg' hφ, hden]

end
end SigmaModel.CompactObservationSelectors

