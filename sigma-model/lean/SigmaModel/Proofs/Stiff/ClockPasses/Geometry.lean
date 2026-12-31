module

public import SigmaModel.Defs.Stiff.Systems
import SigmaModel.Proofs.Compact.MinimumMatch.GridGeometry
import SigmaModel.Proofs.Compact.PassExtension.Counts

/-! Patch bounds for `ClockPasses`, P2:L1166, L1471–1475, L1510. -/

public section

open SigmaModel.Compact SigmaModel.CompactPass SigmaModel.Stiff

namespace SigmaModel.ClockPasses

variable {d : ℕ} {r : ClockRules d} {g : Grid}

private theorem bCoeff_ends {φ C} (a : g.InputChord) (x : g.X)
    (hx : g.bCoeff φ C a x ≠ 0) : g.index x ∈ g.testEnds (.inl a) := by
  cases a with
  | inl e =>
    simp only [Grid.bCoeff, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      Classical.not_not] at hx
    rcases hx with h | h <;> simp [Grid.testEnds, h]
  | inr Y =>
    have he : g.index x = Y := by
      by_contra h
      exact hx (by simp [Grid.bCoeff, Grid.Q, Grid.raw, h])
    simp [Grid.testEnds, he]

/-- Literal test patches lie within the fixed block radius used for the pass extension. -/
theorem testPatch_subset (r : ClockRules d) (P : PassConstants r.t.τ) (hg : g.Legal)
    (I : Incoming g (d+1)) (S : Config g.Y (d+1) → Config g.X (d+1))
    (hS : g.LocalCentres r.t.τ r.j S) (j : g.TestLabel) :
    g.testPatch (r.input P g I S).A r.j r.t.rcut j ⊆
      ball (g.testCentre j) (10 * (P.M + r.j + r.t.rcut + 1)) := by
  let D : RawData g (d+1) := {
    φ := r.φ
    d := r.t
    A := (r.input P g I S).A
    S := S
    M := P.M
    j₀ := r.j
    legal := hg
    centre := hS
    Hlocal := H_support g hg r.t P.grow P.C₁ P.c₁ P.C₂ P.c₂ r.φ P.M
    Jlocal := J_support g r.t P.grow P.C₁ P.c₁ P.C₂ P.c₂ r.φ P.M
  }
  intro Y hY
  have hD : Y ∈ D.patch j := by
    match j with
    | .inl a =>
      simp only [Grid.testPatch, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        at hY
      rcases hY with ⟨e, he, rfl | rfl⟩ | ⟨x, hx, hY⟩
      · exact (D.patch_H a e he).1
      · exact (D.patch_H a e he).2
      · exact D.patch_centres (.inl a) x (bCoeff_ends a x hx) hY
    | .inr (.inl (.inl e)) => exact D.patch_ends _ hY
    | .inr (.inl (.inr (.inl e))) => exact D.patch_ends _ hY
    | .inr (.inl (.inr (.inr x))) =>
      exact D.patch_centres _ x (by simp [Grid.testEnds]) hY
    | .inr (.inr (.inl Z)) =>
      change Y ∈ ball Z (r.t.rcut + 1) at hY
      change Y ∈ ball Z (P.M + r.j + r.t.rcut + 3)
      rw [mem_ball_iff] at hY ⊢
      omega
    | .inr (.inr (.inr x)) =>
      exact D.patch_centres _ x (by simp [Grid.testEnds]) hY
  rw [RawData.patch, mem_ball_iff] at hD
  rw [mem_ball_iff]
  change siteMaxDist (g.testCentre j) Y ≤ P.M + r.j + r.t.rcut + 3 at hD
  omega

/-- Enlarging the test patch by two steps and moving to the base of a fine bond costs
at most three in the radius of the block square. -/
theorem near_testPatch (r : ClockRules d) (P : PassConstants r.t.τ) (hg : g.Legal)
    (I : Incoming g (d+1)) (S : Config g.Y (d+1) → Config g.X (d+1))
    (hS : g.LocalCentres r.t.τ r.j S) (j : g.TestLabel) {Y Z W : g.Y}
    (hZ : Z ∈ g.testPatch (r.input P g I S).A r.j r.t.rcut j)
    (hY : siteDist Y Z ≤ 2) (hW : siteDist W Y ≤ 1) :
    W ∈ ball (g.testCentre j) (10 * (P.M + r.j + r.t.rcut + 1) + 3) := by
  have hz := testPatch_subset r P hg I S hS j hZ
  rw [mem_ball_iff] at hz ⊢
  have hy := (maxDist_le_dist _ _).trans hY
  have hw := (maxDist_le_dist _ _).trans hW
  rw [ScreenChains.maxDist_comm] at hy hw
  have ht := ScreenChains.maxDist_triangle (g.testCentre j) Z Y
  have ht' := ScreenChains.maxDist_triangle (g.testCentre j) Y W
  omega

/-- The fine and coarse spin arguments above a square have bounded cardinality. -/
theorem readSites_card (hg : g.Legal) (Y : g.Y) (k : ℕ) :
    let Q := ball Y k
    let F := Finset.univ.filter (fun x : g.X => g.index x ∈ Q)
    (F.disjSum Q).card ≤ (2*k+1)^2 * ((g.L+1)^2+1) := by
  classical
  dsimp only
  let Q := ball Y k
  have he : (Finset.univ.filter (fun x : g.X => g.index x ∈ Q)) = Q.biUnion g.block := by
    ext x
    simp [Grid.block]
  change ((Finset.univ.filter (fun x : g.X => g.index x ∈ Q)).disjSum Q).card ≤ _
  rw [Finset.card_disjSum, he]
  have hF := Finset.card_biUnion_le_card_mul Q g.block ((g.L+1)^2)
    (fun Z _ => CompactMinimumComparison.block_card_bound g hg Z)
  calc
    _ ≤ Q.card * ((g.L+1)^2+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ (ball_card Y k)

end SigmaModel.ClockPasses
