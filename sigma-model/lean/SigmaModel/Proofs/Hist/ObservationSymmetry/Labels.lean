module

public import SigmaModel.Defs.Compact.Allocation
public import SigmaModel.Proofs.Hist.ObservationSymmetry.BondPermutation
public import SigmaModel.Proofs.Hist.ObservationSymmetry.Isometry

/-!
# The permutation of the test labels (for `HistoryObservationSymmetry.Stmt`, P2:L1864, L2993)

A symmetry `(σ, f)` of the reference grid moves the fine and the coarse bonds, reversing
some of them, and hence the test labels of P2:L1120–1166. The literal allocation, the
label patches and the guard patches are carried along.
-/

public section

namespace SigmaModel.HistoryObservationSymmetry

open Compact CompactPenaltyRegularity

/-- The bond permutations of one grid symmetry. -/
structure Bonds (g : Grid) (σ : g.Y ≃ g.Y) (f : g.X ≃ g.X) where
  fine : Bond g.fine ≃ Bond g.fine
  coarse : Bond g.coarse ≃ Bond g.coarse
  fine_joins : ∀ e, Joins (fine e) (f e.1) (f e.tip)
  coarse_joins : ∀ e, Joins (coarse e) (σ e.1) (σ e.tip)

theorem exists_bonds {g : Grid} (hg : g.Legal) {σ : g.Y ≃ g.Y} {f : g.X ≃ g.X}
    (hf : ∀ x y, siteDist (f x) (f y) = siteDist x y)
    (hσ : ∀ x y, siteDist (σ x) (σ y) = siteDist x y) : Nonempty (Bonds g σ f) := by
  have hc : 3 ≤ g.coarse := hg.1
  have hfine : 3 ≤ g.fine := by
    have h1 := hg.2.1
    have h2 := hg.2.2.1
    nlinarith
  obtain ⟨β, hβ⟩ := exists_bondPerm hfine f hf
  obtain ⟨γ, hγ⟩ := exists_bondPerm hc σ hσ
  exact ⟨⟨β, γ, hβ, hγ⟩⟩

variable {g : Grid} {σ : g.Y ≃ g.Y} {f : g.X ≃ g.X}

/-- The action on the incoming bond and noise labels. -/
@[expose] def Bonds.input (B : Bonds g σ f) : g.InputChord ≃ g.InputChord :=
  Equiv.sumCongr B.fine σ

/-- The action on all test labels. -/
@[expose] def Bonds.label (B : Bonds g σ f) : g.TestLabel ≃ g.TestLabel :=
  Equiv.sumCongr B.input
    (Equiv.sumCongr (Equiv.sumCongr B.coarse (Equiv.sumCongr B.coarse f))
      (Equiv.sumCongr σ f))

section Constructors

variable (B : Bonds g σ f)

theorem label_input (j : g.InputChord) :
    B.label (Sum.inl j) = (Sum.inl (B.input j) : g.TestLabel) := rfl

theorem label_outgoing (e : Bond g.coarse) :
    B.label (Sum.inr (Sum.inl (Sum.inl e))) =
      (Sum.inr (Sum.inl (Sum.inl (B.coarse e))) : g.TestLabel) := rfl

theorem label_reserve (e : Bond g.coarse) :
    B.label (Sum.inr (Sum.inl (Sum.inr (Sum.inl e)))) =
      (Sum.inr (Sum.inl (Sum.inr (Sum.inl (B.coarse e)))) : g.TestLabel) := rfl

theorem label_residual (x : g.X) :
    B.label (Sum.inr (Sum.inl (Sum.inr (Sum.inr x)))) =
      (Sum.inr (Sum.inl (Sum.inr (Sum.inr (f x)))) : g.TestLabel) := rfl

theorem label_noise (Y : g.Y) :
    B.label (Sum.inr (Sum.inr (Sum.inl Y))) =
      (Sum.inr (Sum.inr (Sum.inl (σ Y))) : g.TestLabel) := rfl

theorem label_wall (x : g.X) :
    B.label (Sum.inr (Sum.inr (Sum.inr x))) =
      (Sum.inr (Sum.inr (Sum.inr (f x))) : g.TestLabel) := rfl

end Constructors

private theorem mem_testPatch_input (A : Allocation g) (j₀ rcut : ℕ) (j : g.InputChord)
    (z : g.Y) :
    z ∈ g.testPatch A j₀ rcut (Sum.inl j) ↔
      (∃ e : Bond g.coarse, A.H j e ≠ 0 ∧ (z = e.1 ∨ z = e.tip)) ∨
        ∃ x : g.X, A.b j x ≠ 0 ∧ z ∈ ball (g.index x) j₀ := by
  simp only [Grid.testPatch, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]

section Geometry

variable {n : ℕ} {φ : ℝ → ℝ} {τ : ℝ} {U : Config g.X n → ℝ}
  {S : Config g.Y n → Config g.X n}

theorem testEnds_perm (I : GridIsometry g φ τ U S σ f) (B : Bonds g σ f) (j : g.TestLabel) :
    g.testEnds (B.label j) = (g.testEnds j).map σ.toEmbedding := by
  have pair {e e' : Bond g.coarse} (h : Joins e' (σ e.1) (σ e.tip)) :
      ({e'.1, e'.tip} : Finset g.Y) = {σ e.1, σ e.tip} :=
    symm_ends h (fun a b => ({a, b} : Finset g.Y)) Finset.pair_comm
  have one (y : g.Y) : ({σ y} : Finset g.Y) = ({y} : Finset g.Y).map σ.toEmbedding := by
    simp
  have two (e : Bond g.coarse) :
      ({(B.coarse e).1, (B.coarse e).tip} : Finset g.Y) =
        ({e.1, e.tip} : Finset g.Y).map σ.toEmbedding := by
    rw [pair (B.coarse_joins e)]
    simp [Finset.map_insert]
  have site (x : g.X) :
      ({g.index (f x)} : Finset g.Y) = ({g.index x} : Finset g.Y).map σ.toEmbedding := by
    rw [I.index]
    exact one _
  rcases j with (e | Y) | (e | e | x) | (Y | x)
  · change ({g.index (B.fine e).1, g.index (B.fine e).tip} : Finset g.Y) =
      ({g.index e.1, g.index e.tip} : Finset g.Y).map σ.toEmbedding
    rw [symm_ends (B.fine_joins e) (fun a b => ({g.index a, g.index b} : Finset g.Y))
      (fun _ _ => Finset.pair_comm _ _)]
    simp [I.index, Finset.map_insert]
  · exact one Y
  · exact two e
  · exact two e
  · exact site x
  · exact one Y
  · exact site x

theorem ball_perm (I : GridIsometry g φ τ U S σ f) (y : g.Y) (r : ℕ) :
    ball (σ y) r = (ball y r).map σ.toEmbedding := by
  ext z
  obtain ⟨z, rfl⟩ := σ.surjective z
  rw [mem_ball_perm I.coarse_max, Finset.mem_map_equiv, Equiv.symm_apply_apply]

theorem guardPatch_perm (I : GridIsometry g φ τ U S σ f) (B : Bonds g σ f) (r : ℕ)
    (j : g.TestLabel) :
    g.guardPatch r (B.label j) = (g.guardPatch r j).map σ.toEmbedding := by
  ext z
  obtain ⟨z, rfl⟩ := σ.surjective z
  simp only [Grid.guardPatch, testEnds_perm I B, Finset.mem_biUnion, Finset.mem_map,
    Equiv.toEmbedding_apply, σ.apply_eq_iff_eq, exists_eq_right]
  constructor
  · rintro ⟨y, ⟨y', hy', rfl⟩, h⟩
    exact ⟨y', hy', (mem_ball_perm I.coarse_max _ _ _).mp h⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨σ y, ⟨y, hy, rfl⟩, (mem_ball_perm I.coarse_max _ _ _).mpr h⟩

end Geometry

/-- What the patches and the passes use of an allocation: it is invariant. -/
structure InvariantAllocation (A : Allocation g) (B : Bonds g σ f) : Prop where
  b : ∀ j x, A.b (B.input j) (f x) = A.b j x
  H : ∀ j e, A.H (B.input j) (B.coarse e) = A.H j e
  J : ∀ j x, A.J (B.input j) (f x) = A.J j x

theorem testPatch_perm {n : ℕ} {φ : ℝ → ℝ} {τ : ℝ} {U : Config g.X n → ℝ}
    {S : Config g.Y n → Config g.X n} (I : GridIsometry g φ τ U S σ f) (B : Bonds g σ f)
    {A : Allocation g} (hA : InvariantAllocation A B) (j₀ rcut : ℕ) (j : g.TestLabel) :
    g.testPatch A j₀ rcut (B.label j) = (g.testPatch A j₀ rcut j).map σ.toEmbedding := by
  have pair {e e' : Bond g.coarse} (h : Joins e' (σ e.1) (σ e.tip)) :
      ({e'.1, e'.tip} : Finset g.Y) = ({e.1, e.tip} : Finset g.Y).map σ.toEmbedding := by
    rw [symm_ends h (fun a b => ({a, b} : Finset g.Y)) Finset.pair_comm]
    simp [Finset.map_insert]
  have input (j : g.InputChord) :
      g.testPatch A j₀ rcut (B.label (Sum.inl j)) =
        (g.testPatch A j₀ rcut (Sum.inl j)).map σ.toEmbedding := by
    ext z
    obtain ⟨z, rfl⟩ := σ.surjective z
    rw [Finset.mem_map_equiv, Equiv.symm_apply_apply, label_input, mem_testPatch_input,
      mem_testPatch_input]
    refine or_congr ?_ ?_
    · rw [← B.coarse.exists_congr_right]
      simp only [hA.H, mem_ends (B.coarse_joins _)]
    · rw [← f.exists_congr_right]
      simp only [hA.b, I.index, mem_ball_perm I.coarse_max]
  have site (x : g.X) :
      ball (g.index (f x)) j₀ = (ball (g.index x) j₀).map σ.toEmbedding := by
    rw [I.index, ball_perm I]
  rcases j with j | (e | e | x) | (Y | x)
  · exact input j
  · exact pair (B.coarse_joins e)
  · exact pair (B.coarse_joins e)
  · exact site x
  · exact ball_perm I Y (rcut + 1)
  · exact site x

/-- The literal allocation of P2:L1136–1138 is invariant. -/
theorem invariant_literal {n : ℕ} {φ : ℝ → ℝ} {τ : ℝ} {U : Config g.X n → ℝ}
    {S : Config g.Y n → Config g.X n} (I : GridIsometry g φ τ U S σ f) (B : Bonds g σ f)
    (t : Tests) (C C₁ c₁ C₂ c₂ : ℝ) (M : ℕ) :
    InvariantAllocation
      (Allocation.literal g t C (g.aCoeff C₁ c₁ C₂ c₂ t.τ M) (g.bCoeff φ C₂)) B := by
  have hdist (j : g.InputChord) (e : Bond g.coarse) :
      g.inputDistance (B.input j) (B.coarse e) = g.inputDistance j e := by
    rcases j with d | Y
    · change min (bondDistance (g.index (B.fine d).1) (B.coarse e))
          (bondDistance (g.index (B.fine d).tip) (B.coarse e)) =
        min (bondDistance (g.index d.1) e) (bondDistance (g.index d.tip) e)
      rw [symm_ends (B.fine_joins d)
        (fun a b => min (bondDistance (g.index a) (B.coarse e))
          (bondDistance (g.index b) (B.coarse e))) (fun _ _ => min_comm _ _)]
      simp only [I.index, bondDistance_perm I.coarse_dist (B.coarse_joins e)]
    · exact bondDistance_perm I.coarse_dist (B.coarse_joins e) Y
  have ha (j : g.InputChord) (e : Bond g.coarse) :
      g.aCoeff C₁ c₁ C₂ c₂ t.τ M (B.input j) (B.coarse e) =
        g.aCoeff C₁ c₁ C₂ c₂ t.τ M j e := by
    unfold Grid.aCoeff
    rw [hdist]
    rcases j with d | Y <;> rfl
  have hb (j : g.InputChord) (x : g.X) :
      g.bCoeff φ C₂ (B.input j) (f x) = g.bCoeff φ C₂ j x := by
    rcases j with d | Y
    · change (if f x = (B.fine d).1 ∨ f x = (B.fine d).tip then (1 : ℝ) else 0) =
        if x = d.1 ∨ x = d.tip then 1 else 0
      simp only [mem_ends (B.fine_joins d)]
    · change C₂ * g.Q φ (σ Y) (f x) = C₂ * g.Q φ Y x
      rw [I.weight]
  have hscale (j : g.InputChord) : g.inputScale t (B.input j) = g.inputScale t j := by
    rcases j with d | Y <;> rfl
  have hsa (j : g.InputChord) :
      ∑ e, g.aCoeff C₁ c₁ C₂ c₂ t.τ M (B.input j) e =
        ∑ e, g.aCoeff C₁ c₁ C₂ c₂ t.τ M j e := by
    rw [← Equiv.sum_comp B.coarse]
    simp only [ha]
  have hsb (j : g.InputChord) :
      ∑ x, g.bCoeff φ C₂ (B.input j) x = ∑ x, g.bCoeff φ C₂ j x := by
    rw [← Equiv.sum_comp f]
    simp only [hb]
  refine ⟨hb, fun j e => ?_, fun j x => ?_⟩
  · simp only [Allocation.literal, hscale, hsa, ha]
  · simp only [Allocation.literal, hscale, hsb, hb]

end SigmaModel.HistoryObservationSymmetry
