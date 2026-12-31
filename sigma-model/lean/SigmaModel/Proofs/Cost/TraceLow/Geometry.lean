module

public import SigmaModel.Proofs.Cost.Separation.Partition
public import SigmaModel.Proofs.Model.Literal.SquareGeometry
public import SigmaModel.Defs.Cost.Cells

/-! Divisible grid cells used in the strip and interior subdivision, L5115. -/

public section

namespace SigmaModel.CostTraceLow

theorem costCell_eq_costCellOf {R v : ℕ} [NeZero R] (hd : v ∣ R)
    (a x : Site R R) : costCell a v x = costCellOf a v x := by
  have hl (k : ZMod R) : k.val / v < R / v :=
    Nat.div_lt_div_of_lt_of_dvd hd (ZMod.val_lt k)
  simp only [costCell, costCellOf, screenOwner, screenVertex,
    ZMod.val_natCast_of_lt (hl (x.1 - a.1)),
    ZMod.val_natCast_of_lt (hl (x.2 - a.2)), Nat.mul_comm v]

private theorem square_univ {R : ℕ} [NeZero R] (a : Site R R) :
    square a R = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [(SquareGeometry.proof R R a le_rfl).1]
  simp [Site, pow_two]

/-- A set saturated by cells can be partitioned into disjoint squares, with
the exact multiplicity of their area. -/
theorem partition_cells {R L k : ℕ} [NeZero R] (hL : 2 ≤ L) (hd : L ^ k ∣ R)
    (a : Site R R) (S : Finset (Site R R))
    (hS : ∀ x ∈ S, costCellOf a (L ^ k) x ⊆ S) :
    ∃ (I : Type) (_ : Fintype I) (c : I → Site R R),
      (∀ i j, i ≠ j → Disjoint (square (c i) (L ^ k)) (square (c j) (L ^ k))) ∧
      (∀ i, square (c i) (L ^ k) ⊆ S) ∧
      (∀ x ∈ S, ∃ i, x ∈ square (c i) (L ^ k)) ∧
      S.card = Fintype.card I * (L ^ k) ^ 2 := by
  classical
  let v := L ^ k
  let cell := costCellOf a v
  have hpart := (CostLevelPartition.proof L R R R k hL (NeZero.pos R) hd
    (Or.inr le_rfl) (Or.inr le_rfl) a).1 k le_rfl
  have hcell (x : Site R R) :
      x ∈ cell x ∧ ∀ y ∈ cell x, cell y = cell x := by
    have h := hpart x (by rw [square_univ]; exact Finset.mem_univ _)
    simpa only [cell, v, ← costCell_eq_costCellOf hd] using And.intro h.1 h.2.2.2
  let T := S.image cell
  let I := {s // s ∈ T}
  have hx (i : I) : ∃ x ∈ S, cell x = i.val := Finset.mem_image.mp i.property
  let x (i : I) := (hx i).choose
  let c (i : I) := screenVertex a v (screenOwner (R / v) (R / v) a v (x i))
  have he (i : I) : square (c i) v = i.val := (hx i).choose_spec.2
  have hsub (i : I) : square (c i) v ⊆ S := hS _ (hx i).choose_spec.1
  have hdisj (i j : I) (hij : i ≠ j) : Disjoint (square (c i) v) (square (c j) v) := by
    refine Finset.disjoint_left.mpr fun y hy hz => hij (Subtype.ext ?_)
    have hi := (hcell (x i)).2 y hy
    have hj := (hcell (x j)).2 y hz
    exact he i ▸ he j ▸ hi.symm.trans hj
  have hcover (y : Site R R) (hy : y ∈ S) : ∃ i : I, y ∈ square (c i) v := by
    let i : I := ⟨cell y, Finset.mem_image_of_mem cell hy⟩
    exact ⟨i, (he i).symm ▸ (hcell y).1⟩
  refine ⟨I, inferInstance, c, hdisj, hsub, hcover, ?_⟩
  have hUnion : Finset.univ.biUnion (fun i : I => square (c i) v) = S := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => hsub i hi, hcover y⟩
  rw [← hUnion, Finset.card_biUnion (fun i _ j _ hij => hdisj i j hij)]
  have hc (i : I) : (square (c i) v).card = v ^ 2 :=
    (SquareGeometry.proof R v (c i) (Nat.le_of_dvd (NeZero.pos R) hd)).1
  simp [hc, v]

end SigmaModel.CostTraceLow
