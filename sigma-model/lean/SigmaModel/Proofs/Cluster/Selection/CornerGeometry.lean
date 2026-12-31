module

public import SigmaModel.Statements.Cluster.Local

/-!
The corner geometry shared by `ScreenBadRestore` and `ScreenIncrement` at L6153 and L6169.

-/

public section

namespace SigmaModel
namespace ScreenSelection

variable {a b : ℕ}

private theorem natAbs_le_of_cast {n : ℕ} [NeZero n] (x : ZMod n) (z : ℤ) (h : (z : ZMod n) = x) :
    x.valMinAbs.natAbs ≤ z.natAbs := by
  rw [← h]
  rcases le_or_gt (2 * z.natAbs) n with h1 | h1
  · by_cases h2 : z * 2 = -n
    · have := ZMod.natAbs_valMinAbs_le (z : ZMod n); omega
    · rw [(ZMod.valMinAbs_spec (z : ZMod n) z).mpr ⟨rfl, by constructor <;> omega⟩]
  · have := ZMod.natAbs_valMinAbs_le (z : ZMod n); omega

private theorem maxDist_le_one [NeZero a] [NeZero b] (x y : Site a b) (i j : ℤ)
    (hi : i.natAbs ≤ 1) (hj : j.natAbs ≤ 1)
    (h : x = y + ((i : ZMod a), (j : ZMod b))) : siteMaxDist x y ≤ 1 := by
  subst h
  unfold siteMaxDist
  refine max_le ((natAbs_le_of_cast _ i ?_).trans hi)
    ((natAbs_le_of_cast _ j ?_).trans hj) <;> simp

/-- The closed unit ball at a cell corner contains every corner of the cell. -/
theorem corner_mem_unitBall [NeZero a] [NeZero b] {v x y : Site a b}
    (hx : x ∈ screenCorners v) (hy : y ∈ screenCorners v) : y ∈ screenUnitBall x := by
  simp only [screenUnitBall, Finset.mem_filter, Finset.mem_univ, true_and]
  have key : ∀ z ∈ screenCorners v, ∃ i j : ℤ, 0 ≤ i ∧ i ≤ 1 ∧ 0 ≤ j ∧ j ≤ 1 ∧
      z = v + ((i : ZMod a), (j : ZMod b)) := by
    intro z hz
    simp only [screenCorners, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact ⟨0, 0, by simp, by simp, by simp, by simp, by ext <;> simp⟩
    · exact ⟨1, 0, by simp, by simp, by simp, by simp, by ext <;> simp⟩
    · exact ⟨0, 1, by simp, by simp, by simp, by simp, by ext <;> simp⟩
    · exact ⟨1, 1, by simp, by simp, by simp, by simp, by ext <;> simp⟩
  obtain ⟨i, j, h1, h2, h3, h4, rfl⟩ := key x hx
  obtain ⟨i', j', h1', h2', h3', h4', rfl⟩ := key y hy
  refine maxDist_le_one _ _ (i - i') (j - j') (by omega) (by omega) ?_
  ext <;> push_cast <;> simp

end ScreenSelection
end SigmaModel
