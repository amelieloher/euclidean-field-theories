module

public import SigmaModel.Proofs.Compact.PassExtension.Geometry
public import SigmaModel.Defs.Moves.Families

/-!
# The stencil of a literal observation pass

P2:L1136–1166 and P2:L1769. The guard already contains the test stencil
of the prescribed allocation.
-/

public section

open SigmaModel.Compact SigmaModel.CompactPass

namespace SigmaModel.HistoryObservationMatch

variable {g : Grid}

theorem index_mem_ends_of_bCoeff {φ : ℝ → ℝ} {C : ℝ} {j : g.InputChord} {x : g.X}
    (h : g.bCoeff φ C j x ≠ 0) : g.index x ∈ g.testEnds (.inl j) := by
  rcases j with e | Y
  · have hx : x = e.1 ∨ x = e.tip := by
      by_contra hn
      exact h (ite_eq_right hn)
    rcases hx with rfl | rfl <;> simp [Grid.testEnds]
  · by_contra hn
    have hx : g.index x ≠ Y := by simpa [Grid.testEnds] using hn
    exact h (by simp [Grid.bCoeff, Grid.Q, Grid.raw, hx])

theorem testEnds_subset_guard (j : g.TestLabel) (r : ℕ) :
    g.testEnds j ⊆ g.guardPatch r j := by
  intro Y hY
  exact Finset.mem_biUnion.mpr ⟨Y, hY, ball_of_dist (by simp [siteDist])⟩

theorem guard_nonempty (j : g.TestLabel) (r : ℕ) : (g.guardPatch r j).Nonempty :=
  ⟨_, testEnds_subset_guard j r (testCentre_mem_ends g j)⟩

/-- Every term in the test stencil is already in the guard stencil. -/
theorem literal_patch_eq_guard (hg : g.Legal) (t : Tests) (φ : ℝ → ℝ)
    (C C₁ c₁ C₂ c₂ : ℝ) (M j₀ : ℕ) (j : g.TestLabel) :
    let A := Allocation.literal g t C (g.aCoeff C₁ c₁ C₂ c₂ t.τ M) (g.bCoeff φ C₂)
    g.testPatch A j₀ t.rcut j ∪ g.guardPatch (passRadius M j₀ t.rcut) j =
      g.guardPatch (passRadius M j₀ t.rcut) j := by
  dsimp only
  apply Finset.union_eq_right.mpr
  intro Y hY
  have hb (j : g.TestLabel) (Z : g.Y) (hZ : Z ∈ g.testEnds j)
      {k : ℕ} (hk : k ≤ passRadius M j₀ t.rcut) (hYZ : Y ∈ ball Z k) :
      Y ∈ g.guardPatch (passRadius M j₀ t.rcut) j := by
    refine Finset.mem_biUnion.mpr ⟨Z, hZ, ?_⟩
    rw [mem_ball_iff] at hYZ ⊢
    exact hYZ.trans hk
  have hj : j₀ ≤ passRadius M j₀ t.rcut := by unfold passRadius; omega
  rcases j with j | (e | e | x) | (Z | x)
  · rw [Grid.testPatch, Finset.mem_union] at hY
    rcases hY with hY | hY
    · obtain ⟨-, e, he, rfl | rfl⟩ := Finset.mem_filter.mp hY
      · have hd := (H_support g hg t C C₁ c₁ C₂ c₂ φ M j e he).1
        exact hb _ _ (testCentre_mem_ends g _) (by unfold passRadius; omega) (ball_of_dist hd)
      · have hd := (H_support g hg t C C₁ c₁ C₂ c₂ φ M j e he).2
        exact hb _ _ (testCentre_mem_ends g _) (by unfold passRadius; omega) (ball_of_dist hd)
    · obtain ⟨-, x, hx, hY⟩ := Finset.mem_filter.mp hY
      exact hb _ _ (index_mem_ends_of_bCoeff hx) hj hY
  · exact testEnds_subset_guard _ _ hY
  · exact testEnds_subset_guard _ _ hY
  · exact hb _ _ (Finset.mem_singleton_self _) hj hY
  · exact hb _ _ (Finset.mem_singleton_self _) (by unfold passRadius; omega) hY
  · exact hb _ _ (Finset.mem_singleton_self _) hj hY

end SigmaModel.HistoryObservationMatch
