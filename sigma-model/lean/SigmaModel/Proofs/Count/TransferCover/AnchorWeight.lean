module

public import SigmaModel.Defs.Exp.Place

/-! The finite number of edges contributing at an output anchor (L7023–L7027). -/

public section

namespace SigmaModel

/-- The weight assigning an edge to one of its ends is absolutely summable over
edges for any fixed anchor, uniformly on all periods including the plane. -/
theorem coarseEndWeight_row_bound {G : Type} [AddCommGroup G] (T : Periods G) (Y : G) :
    Summable (fun e => coarseEndWeight T e Y) ∧
      (∑' e, coarseEndWeight T e Y) ≤ 4 := by
  classical
  let A : Finset (EdgeOf G) := Finset.univ.image (fun μ : Fin 2 => (Y, μ))
  let B : Finset (EdgeOf G) := Finset.univ.image (fun μ : Fin 2 => (Y - T.step μ, μ))
  let C := A ∪ B
  have hC : C.card ≤ 4 := by
    have hA : A.card ≤ 2 := Finset.card_image_le.trans (by simp)
    have hB : B.card ≤ 2 := Finset.card_image_le.trans (by simp)
    exact (Finset.card_union_le _ _).trans (by omega)
  have hzero (e : EdgeOf G) (he : e ∉ C) : coarseEndWeight T e Y = 0 := by
    unfold coarseEndWeight
    have h1 : e.1 ≠ Y := by
      intro h
      exact he (Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨e.2, Finset.mem_univ _, Prod.ext h.symm rfl⟩))
    have h2 : T.tip e ≠ Y := by
      intro h
      have heq : e.1 = Y - T.step e.2 := eq_sub_of_add_eq h
      exact he (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨e.2, Finset.mem_univ _, Prod.ext heq.symm rfl⟩))
    simp [h1, h2]
  have hval (e : EdgeOf G) : coarseEndWeight T e Y ≤ 1 := by
    unfold coarseEndWeight
    split_ifs <;> norm_num
  refine ⟨summable_of_ne_finset_zero hzero, ?_⟩
  rw [tsum_eq_sum hzero]
  calc
    _ ≤ ∑ _e ∈ C, (1 : ℝ) := Finset.sum_le_sum fun e _ => hval e
    _ ≤ 4 := by simpa using (show (C.card : ℝ) ≤ 4 by exact_mod_cast hC)

end SigmaModel
