module

public import SigmaModel.Statements.Compact.Tests
public import SigmaModel.Proofs.Compact.Margins.Grid
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
public import SigmaModel.Proofs.Cluster.Chains.Distance

/-! Geometry of the guard and its dependencies for CompactPassExtension, P2:L1166. -/

public section

namespace SigmaModel.CompactPass
open Compact Bg.PathGeometry

theorem mem_ball_iff {R : ℕ} [NeZero R] (x y : Site R R) (r : ℕ) :
    y ∈ ball x r ↔ siteMaxDist x y ≤ r := by
  constructor
  · intro hy
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hy
    simp only [Finset.mem_product, Finset.mem_range] at hij
    unfold siteMaxDist
    rw [max_le_iff]
    have hcast (a : ℤ) : (a : ZMod R).valMinAbs.natAbs ≤ a.natAbs :=
      ZMod.natAbs_min_of_le_div_two R _ _ (ZMod.coe_valMinAbs _)
        (ZMod.natAbs_valMinAbs_le _)
    constructor
    · have he : x.1 - (x.1 - (r : ZMod R) + (i : ZMod R)) =
          ((r : ℤ) - i : ℤ) := by push_cast; abel
      change (x.1 - (x.1 - (r : ZMod R) + (i : ZMod R))).valMinAbs.natAbs ≤ r
      rw [he]
      exact (hcast _).trans (by omega)
    · have he : x.2 - (x.2 - (r : ZMod R) + (j : ZMod R)) =
          ((r : ℤ) - j : ℤ) := by push_cast; abel
      change (x.2 - (x.2 - (r : ZMod R) + (j : ZMod R))).valMinAbs.natAbs ≤ r
      rw [he]
      exact (hcast _).trans (by omega)
  · intro h
    rw [siteMaxDist, max_le_iff] at h
    let i := ((r : ℤ) - (x.1 - y.1).valMinAbs).toNat
    let j := ((r : ℤ) - (x.2 - y.2).valMinAbs).toNat
    have hi : (i : ℤ) = (r : ℤ) - (x.1 - y.1).valMinAbs := by
      dsimp [i]; omega
    have hj : (j : ℤ) = (r : ℤ) - (x.2 - y.2).valMinAbs := by
      dsimp [j]; omega
    apply Finset.mem_image.mpr
    refine ⟨(i,j), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      omega
    · have hci := congrArg (fun z : ℤ => (z : ZMod R)) hi
      have hcj := congrArg (fun z : ℤ => (z : ZMod R)) hj
      push_cast at hci hcj
      apply Prod.ext
      · change x.1 - ↑r + ↑i = y.1
        rw [hci]
        abel
      · change x.2 - ↑r + ↑j = y.2
        rw [hcj]
        abel

theorem ball_of_dist {R : ℕ} [NeZero R] {x y : Site R R} {r : ℕ}
    (h : siteDist x y ≤ r) : y ∈ ball x r := by
  rw [mem_ball_iff, siteMaxDist, max_le_iff]
  unfold siteDist at h
  omega

theorem maxDist_le_dist {R : ℕ} (x y : Site R R) :
    siteMaxDist x y ≤ siteDist x y := by
  unfold siteMaxDist siteDist
  omega

private theorem axisIndex_next (g : Grid) (hg : g.Legal) (x : ZMod g.fine) :
    (axisIndex g.L g.remainder (x + 1).val : ZMod g.coarse) =
      (axisIndex g.L g.remainder x.val : ZMod g.coarse) ∨
    (axisIndex g.L g.remainder (x + 1).val : ZMod g.coarse) =
      (axisIndex g.L g.remainder x.val : ZMod g.coarse) + 1 := by
  let y := axisIndex g.L g.remainder x.val
  have hy := CompactMargins.axis_lt hg (ZMod.val_lt x)
  have hL : 0 < g.L := by have := hg.2.1; omega
  obtain ⟨hlo, hhi⟩ := CompactMargins.axis_le (r := g.remainder) (x := x.val) hL
  change y < g.coarse at hy
  change axisStart g.L g.remainder y ≤ x.val at hlo
  change x.val < axisStart g.L g.remainder (y + 1) at hhi
  have hf : 1 < g.fine := by
    have := hg.2.2.1
    have := hg.1
    have := hg.2.1
    nlinarith
  let : Fact (1 < g.fine) := ⟨hf⟩
  rw [ZMod.val_add, ZMod.val_one]
  by_cases hwrap : x.val + 1 < g.fine
  · rw [Nat.mod_eq_of_lt hwrap]
    by_cases hstay : x.val + 1 < axisStart g.L g.remainder (y + 1)
    · left
      rw [CompactMargins.index_eq_of_interval hg (y := y) (by omega) hstay]
    · right
      have heq : x.val + 1 = axisStart g.L g.remainder (y + 1) := by omega
      have hlt := CompactMargins.start_strict (r := g.remainder) hL
        (show y + 1 < y + 1 + 1 by omega)
      rw [CompactMargins.index_eq_of_interval hg (y := y + 1) heq.ge (heq ▸ hlt)]
      simp [y]
  · have hx : x.val + 1 = g.fine := by have := ZMod.val_lt x; omega
    have hend := CompactMargins.start_end g hg
    have heq : y + 1 = g.coarse := by
      by_contra! h
      have hlt : y + 1 < g.coarse := by omega
      have := CompactMargins.start_strict (r := g.remainder) hL hlt
      have : axisStart g.L g.remainder (y + 1) < g.fine := by simpa [hend] using this
      omega
    right
    rw [hx, Nat.mod_self]
    have hz : axisIndex g.L g.remainder 0 = 0 := by simp [axisIndex]
    rw [hz, Nat.cast_zero, ← Nat.cast_one, ← Nat.cast_add]
    change 0 = ((y + 1 : ℕ) : ZMod g.coarse)
    rw [heq]
    simp

theorem index_tip_dist (g : Grid) (hg : g.Legal) (e : Bond g.fine) :
    siteDist (g.index e.1) (g.index e.tip) ≤ 1 := by
  rcases e with ⟨x, μ⟩
  fin_cases μ
  · obtain h | h := axisIndex_next g hg x.1
    · simp [Bond.tip, step, Grid.index, h, siteDist]
    · simpa [Bond.tip, step, Grid.index, h] using
        dist_step_le (g.index x, (0 : Fin 2))
  · obtain h | h := axisIndex_next g hg x.2
    · simp [Bond.tip, step, Grid.index, h, siteDist]
    · simpa [Bond.tip, step, Grid.index, h] using
        dist_step_le (g.index x, (1 : Fin 2))

theorem testCentre_mem_ends (g : Grid) (j : g.TestLabel) :
    g.testCentre j ∈ g.testEnds j := by
  match j with
  | .inl (.inl e) => simp [Grid.testCentre, Grid.testEnds]
  | .inl (.inr Y) => simp [Grid.testCentre, Grid.testEnds]
  | .inr (.inl (.inl e)) => simp [Grid.testCentre, Grid.testEnds]
  | .inr (.inl (.inr (.inl e))) => simp [Grid.testCentre, Grid.testEnds]
  | .inr (.inl (.inr (.inr x))) => simp [Grid.testCentre, Grid.testEnds]
  | .inr (.inr (.inl Y)) => simp [Grid.testCentre, Grid.testEnds]
  | .inr (.inr (.inr x)) => simp [Grid.testCentre, Grid.testEnds]

theorem testEnds_dist (g : Grid) (hg : g.Legal) (j : g.TestLabel) (Y : g.Y)
    (hY : Y ∈ g.testEnds j) : siteDist (g.testCentre j) Y ≤ 1 := by
  match j with
  | .inl (.inl e) =>
    simp only [Grid.testEnds, Finset.mem_insert, Finset.mem_singleton] at hY
    rcases hY with rfl | rfl
    · simp [Grid.testCentre, siteDist]
    · exact index_tip_dist g hg e
  | .inl (.inr Z) =>
    have : Y = Z := by simpa [Grid.testEnds] using hY
    subst Y
    simp [Grid.testCentre, siteDist]
  | .inr (.inl (.inl e)) =>
    simp only [Grid.testEnds, Finset.mem_insert, Finset.mem_singleton] at hY
    rcases hY with rfl | rfl
    · simp [Grid.testCentre, siteDist]
    · exact dist_step_le e
  | .inr (.inl (.inr (.inl e))) =>
    simp only [Grid.testEnds, Finset.mem_insert, Finset.mem_singleton] at hY
    rcases hY with rfl | rfl
    · simp [Grid.testCentre, siteDist]
    · exact dist_step_le e
  | .inr (.inl (.inr (.inr x))) =>
    have : Y = g.index x := by simpa [Grid.testEnds] using hY
    subst Y
    simp [Grid.testCentre, siteDist]
  | .inr (.inr (.inl Z)) =>
    have : Y = Z := by simpa [Grid.testEnds] using hY
    subst Y
    simp [Grid.testCentre, siteDist]
  | .inr (.inr (.inr x)) =>
    have : Y = g.index x := by simpa [Grid.testEnds] using hY
    subst Y
    simp [Grid.testCentre, siteDist]

theorem centre_ball_subset_guard (g : Grid) (j : g.TestLabel) {s r : ℕ}
    (hs : s ≤ r) : ball (g.testCentre j) s ⊆ g.guardPatch r j := by
  intro Y hY
  apply Finset.mem_biUnion.mpr
  refine ⟨g.testCentre j, testCentre_mem_ends g j, ?_⟩
  rw [mem_ball_iff] at hY ⊢
  exact hY.trans hs

theorem guard_subset_ball (g : Grid) (hg : g.Legal) (j : g.TestLabel) (r : ℕ) :
    g.guardPatch r j ⊆ ball (g.testCentre j) (r + 1) := by
  intro Y hY
  obtain ⟨Z, hZ, hYZ⟩ := Finset.mem_biUnion.mp hY
  rw [mem_ball_iff] at hYZ ⊢
  have h := ScreenChains.maxDist_triangle (g.testCentre j) Z Y
  have h' := (maxDist_le_dist _ _).trans (testEnds_dist g hg j Z hZ)
  omega

theorem dist_to_bond_ends {R : ℕ} [NeZero R] {Y : Site R R} {e : Bond R}
    {M : ℕ} (h : bondDistance Y e ≤ M) :
    siteDist Y e.1 ≤ M + 1 ∧ siteDist Y e.tip ≤ M + 1 := by
  have hstep : siteDist e.1 e.tip ≤ 1 := dist_step_le e
  have h₁ := dist_triangle Y e.1 e.tip
  have h₂ := dist_triangle Y e.tip e.1
  rw [dist_comm e.tip e.1] at h₂
  unfold bondDistance at h
  omega

theorem inputDistance_support (g : Grid) (hg : g.Legal) (a : g.InputChord)
    (e : Bond g.coarse) {M : ℕ} (h : g.inputDistance a e ≤ M) :
    siteDist (g.testCentre (.inl a)) e.1 ≤ M + 2 ∧
      siteDist (g.testCentre (.inl a)) e.tip ≤ M + 2 := by
  cases a with
  | inl f =>
    simp only [Grid.inputDistance] at h
    by_cases hf : bondDistance (g.index f.1) e ≤ M
    · obtain ⟨h₁,h₂⟩ := dist_to_bond_ends hf
      exact ⟨by simpa [Grid.testCentre] using h₁.trans (by omega : M + 1 ≤ M + 2),
        by simpa [Grid.testCentre] using h₂.trans (by omega : M + 1 ≤ M + 2)⟩
    · have ht : bondDistance (g.index f.tip) e ≤ M := by omega
      obtain ⟨h₁,h₂⟩ := dist_to_bond_ends ht
      have hi := index_tip_dist g hg f
      have ht₁ := dist_triangle (g.index f.1) (g.index f.tip) e.1
      have ht₂ := dist_triangle (g.index f.1) (g.index f.tip) e.tip
      exact ⟨by dsimp [Grid.testCentre]; omega, by dsimp [Grid.testCentre]; omega⟩
  | inr Y =>
    obtain ⟨h₁,h₂⟩ := dist_to_bond_ends h
    exact ⟨by dsimp [Grid.testCentre]; omega, by dsimp [Grid.testCentre]; omega⟩

theorem H_support (g : Grid) (hg : g.Legal) (d : Tests)
    (C C₁ c₁ C₂ c₂ : ℝ) (φ : ℝ → ℝ) (M : ℕ) (a : g.InputChord)
    (e : Bond g.coarse)
    (h : (Allocation.literal g d C (g.aCoeff C₁ c₁ C₂ c₂ d.τ M)
      (g.bCoeff φ C₂)).H a e ≠ 0) :
    siteDist (g.testCentre (.inl a)) e.1 ≤ M + 2 ∧
      siteDist (g.testCentre (.inl a)) e.tip ≤ M + 2 := by
  apply inputDistance_support g hg a e
  by_contra! ht
  apply h
  simp [Allocation.literal, Grid.aCoeff, show ¬g.inputDistance a e ≤ M from by omega]

theorem J_support (g : Grid) (d : Tests) (C C₁ c₁ C₂ c₂ : ℝ)
    (φ : ℝ → ℝ) (M : ℕ) (a : g.InputChord) (x : g.X)
    (h : (Allocation.literal g d C (g.aCoeff C₁ c₁ C₂ c₂ d.τ M)
      (g.bCoeff φ C₂)).J a x ≠ 0) : g.index x ∈ g.testEnds (.inl a) := by
  cases a with
  | inl e =>
    by_contra! he
    simp only [Grid.testEnds, Finset.mem_insert, Finset.mem_singleton, not_or] at he
    have hx₁ : x ≠ e.1 := fun h => he.1 (congrArg g.index h)
    have hx₂ : x ≠ e.tip := fun h => he.2 (congrArg g.index h)
    exact h (by simp [Allocation.literal, Grid.bCoeff, hx₁, hx₂])
  | inr Y =>
    by_contra! he
    have hx : g.index x ≠ Y := by simpa [Grid.testEnds] using he
    exact h (by simp [Allocation.literal, Grid.bCoeff, Grid.Q, Grid.raw, hx])

end SigmaModel.CompactPass


