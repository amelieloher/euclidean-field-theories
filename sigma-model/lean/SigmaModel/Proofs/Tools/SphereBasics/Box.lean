module

public import SigmaModel.Defs.FormCalc.Laws
public import SigmaModel.Statements.Bg.Laws.CondTower
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

/-!
Degree and exterior-field bounds for finite boxes (L5729–L5747, L5869).
Use these with any injectively labelled subset of lattice sites, including boxes on
short tori where bond multiplicities matter. For distance bounds see
`ScreenInterior.boxBond_dist`. The injective-labelling bound generalizes
`ScreenInterior.boxBond_row`.
-/

public section

namespace SigmaModel.Tools

open FormCalc Bg

/-- For an injective site labelling there is at most one occurrence of a given site. -/
private theorem sum_indicator_le_one {ι S : Type*} [Fintype ι] [DecidableEq S]
    (s : ι → S) (hs : Function.Injective s) (z : S) :
    (∑ y, if s y = z then (1 : ℝ) else 0) ≤ 1 := by
  classical
  by_cases hz : ∃ y, s y = z
  · obtain ⟨y, hy⟩ := hz
    have h (x : ι) : s x = z ↔ x = y := ⟨fun e => hs (e.trans hy.symm),
      fun e => e.symm ▸ hy⟩
    simp [h]
  · have h (x : ι) : s x ≠ z := fun e => hz ⟨x, e⟩
    simp [h]

/-- The total bond multiplicity of any site in an injectively labelled region is at most four. -/
theorem bondCount_row_le_four {ι : Type*} [Fintype ι] {t w : ℕ}
    (s : ι → Site t w) (hs : Function.Injective s) (x : ι) :
    ∑ y, bondCount s x y ≤ 4 := by
  classical
  unfold bondCount
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ : Fin 2, (2 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.sum_add_distrib, show (2 : ℝ) = 1 + 1 by norm_num]
      apply add_le_add (sum_indicator_le_one s hs _)
      have he (y : ι) : s x = s y + step t w i ↔ s y = s x - step t w i :=
        (sub_eq_iff_eq_add.symm).trans eq_comm
      simp only [he]
      exact sum_indicator_le_one s hs (s x - step t w i)
    _ = 4 := by norm_num

/-- Bond multiplicities are symmetric. -/
theorem bondCount_symm {ι : Type*} {t w : ℕ} (s : ι → Site t w) (x y : ι) :
    bondCount s x y = bondCount s y x :=
  Finset.sum_congr rfl fun _ _ => add_comm _ _

/-- Bond multiplicities are nonnegative. -/
theorem bondCount_nonneg {ι : Type*} {t w : ℕ} (s : ι → Site t w) (x y : ι) :
    0 ≤ bondCount s x y := by
  unfold bondCount
  exact Finset.sum_nonneg fun _ _ => add_nonneg (by split <;> norm_num) (by split <;> norm_num)

/-- In a finite region, the exterior field has norm at most four. -/
theorem exteriorField_norm_le_four {n t w : ℕ} (X : Finset (Site t w))
    (η : Config (Site t w) n) (x : X) :
    ‖exteriorField X η x‖ ≤ 4 := by
  unfold exteriorField
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => (2 : ℝ)) fun i _ => ?_).trans_eq (by norm_num)
  refine (norm_add_le _ _).trans ?_
  have h (z : Site t w) : ‖if z ∈ X then 0 else (η z : Amb n)‖ ≤ 1 := by
    split
    · simp
    · exact (mem_sphere_zero_iff_norm.mp (η z).property).le
  simpa only [one_add_one_eq_two] using add_le_add (h (x.val + step t w i))
    (h (x.val - step t w i))

/-- The column sum has the same degree bound as the row sum. -/
theorem bondCount_col_le_four {ι : Type*} [Fintype ι] {t w : ℕ}
    (s : ι → Site t w) (hs : Function.Injective s) (x : ι) :
    ∑ y, bondCount s y x ≤ 4 := by
  simp_rw [bondCount_symm s _ x]
  exact bondCount_row_le_four s hs x

end SigmaModel.Tools
