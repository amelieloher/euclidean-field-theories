module

public import SigmaModel.Proofs.Compact.PassExtension.Geometry

/-! Local dependencies of all seven kinds of passes, P2:L1145–1166. -/

@[expose] public section

namespace SigmaModel.CompactPass
open Compact Bg.PathGeometry

noncomputable section

theorem mean_agree {g : Grid} {n : ℕ} (φ : ℝ → ℝ) (Y : g.Y)
    (q q' : Config g.X n) (h : ∀ x, g.index x = Y → q x = q' x) :
    g.mean φ q Y = g.mean φ q' Y := by
  unfold Grid.mean
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : g.index x = Y
  · rw [h x hx]
  · rw [CompactMargins.Q_zero_of_outside g φ Y x hx, zero_smul, zero_smul]

theorem guard_agree {g : Grid} {n : ℕ} {φ : ℝ → ℝ} {τ : ℝ}
    (cτ : PassProfile (τ / 4) (τ / 2)) (cm : PassProfile (1 / 4) (1 / 2))
    (r : ℕ) (j : g.TestLabel) (q q' : Config g.X n) (V V' : Config g.Y n)
    (hq : ∀ x, g.index x ∈ g.guardPatch r j → q x = q' x)
    (hV : ∀ Y ∈ g.guardPatch r j, V Y = V' Y) :
    g.passGuard φ cτ cm r j q V = g.passGuard φ cτ cm r j q' V' := by
  classical
  unfold Grid.passGuard
  congr 1
  · apply Finset.prod_congr rfl
    intro e _
    split
    · rename_i h
      rw [chord, chord, hV _ h.1, hV _ h.2]
    · rfl
  · apply Finset.prod_congr rfl
    intro Y hY
    rw [mean_agree φ Y q q' (fun x hx => hq x (hx ▸ hY))]

/-- A literal allocation and its local centre field, with the two support estimates. -/
structure RawData (g : Grid) (n : ℕ) where
  φ : ℝ → ℝ
  d : Tests
  A : Allocation g
  S : Config g.Y n → Config g.X n
  M : ℕ
  j₀ : ℕ
  legal : g.Legal
  centre : g.LocalCentres d.τ j₀ S
  Hlocal : ∀ a e, A.H a e ≠ 0 →
    siteDist (g.testCentre (.inl a)) e.1 ≤ M + 2 ∧
      siteDist (g.testCentre (.inl a)) e.tip ≤ M + 2
  Jlocal : ∀ a x, A.J a x ≠ 0 → g.index x ∈ g.testEnds (.inl a)

def RawData.radius {g : Grid} {n : ℕ} (D : RawData g n) : ℕ :=
  D.M + D.j₀ + D.d.rcut + 3

def RawData.patch {g : Grid} {n : ℕ} (D : RawData g n) (j : g.TestLabel) :
    Finset g.Y := ball (g.testCentre j) D.radius

theorem RawData.patch_ends {g : Grid} {n : ℕ} (D : RawData g n)
    (j : g.TestLabel) : g.testEnds j ⊆ D.patch j := by
  intro Y hY
  apply ball_of_dist
  exact (testEnds_dist g D.legal j Y hY).trans (by unfold RawData.radius; omega)

theorem RawData.patch_centres {g : Grid} {n : ℕ} (D : RawData g n)
    (j : g.TestLabel) (x : g.X) (hx : g.index x ∈ g.testEnds j) :
    ball (g.index x) D.j₀ ⊆ D.patch j := by
  intro Y hY
  rw [RawData.patch, mem_ball_iff]
  rw [mem_ball_iff] at hY
  have h₁ := (maxDist_le_dist _ _).trans (testEnds_dist g D.legal j _ hx)
  have h₂ := ScreenChains.maxDist_triangle (g.testCentre j) (g.index x) Y
  unfold RawData.radius
  omega

theorem RawData.patch_H {g : Grid} {n : ℕ} (D : RawData g n)
    (a : g.InputChord) (e : Bond g.coarse) (h : D.A.H a e ≠ 0) :
    e.1 ∈ D.patch (.inl a) ∧ e.tip ∈ D.patch (.inl a) := by
  obtain ⟨h₁,h₂⟩ := D.Hlocal a e h
  exact ⟨ball_of_dist (h₁.trans (by unfold RawData.radius; omega)),
    ball_of_dist (h₂.trans (by unfold RawData.radius; omega))⟩

theorem RawData.patch_cut {g : Grid} {n : ℕ} (D : RawData g n)
    (Y : g.Y) (e : Bond g.coarse) (h : bondDistance Y e ≤ D.d.rcut) :
    e.1 ∈ D.patch (.inr (.inr (.inl Y))) ∧
      e.tip ∈ D.patch (.inr (.inr (.inl Y))) := by
  obtain ⟨h₁,h₂⟩ := dist_to_bond_ends h
  exact ⟨ball_of_dist (h₁.trans (by unfold RawData.radius; omega)),
    ball_of_dist (h₂.trans (by unfold RawData.radius; omega))⟩

theorem RawData.raw_agree {g : Grid} {n : ℕ} (D : RawData g n)
    (b θ : ℝ) (j : g.TestLabel) (q q' : Config g.X n) (V V' : Config g.Y n)
    (hq : ∀ x, g.index x ∈ D.patch j → q x = q' x)
    (hV : ∀ Y ∈ D.patch j, V Y = V' Y) :
    D.A.pass D.φ D.d b θ q V (D.S V) j =
      D.A.pass D.φ D.d b θ q' V' (D.S V') j := by
  classical
  have hch (e : Bond g.coarse) (he : e.1 ∈ D.patch j) (ht : e.tip ∈ D.patch j) :
      chord V e = chord V' e := by rw [chord, chord, hV _ he, hV _ ht]
  have hr (x : g.X) (hx : g.index x ∈ g.testEnds j) :
      residualChord q (D.S V) x = residualChord q' (D.S V') x := by
    rw [residualChord, residualChord, hq x (D.patch_ends j hx),
      D.centre.2.1 V V' x (fun Y hY => hV Y (D.patch_centres j x hx hY))]
  match j with
  | .inl a =>
    have heq : g.inputChord D.φ q V a = g.inputChord D.φ q' V' a := by
      cases a with
      | inl e =>
        change chord q e = chord q' e
        rw [chord, chord, hq _ (D.patch_ends _ (by simp [Grid.testEnds])),
          hq _ (D.patch_ends _ (by simp [Grid.testEnds]))]
      | inr Y =>
        change g.noiseChord D.φ q V Y = g.noiseChord D.φ q' V' Y
        have hy : Y ∈ D.patch (.inl (.inr Y)) :=
          D.patch_ends _ (by simp [Grid.testEnds])
        rw [Grid.noiseChord, Grid.noiseChord, hV Y hy,
          mean_agree D.φ Y q q' (fun x hx => hq x (hx ▸ hy))]
    have hH : (∑ e, D.A.H a e * D.d.B D.d.δ (chord V e)) =
        ∑ e, D.A.H a e * D.d.B D.d.δ (chord V' e) := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases h : D.A.H a e = 0
      · simp [h]
      · obtain ⟨he,ht⟩ := D.patch_H a e h
        rw [hch e he ht]
    have hJ : (∑ x, D.A.J a x * D.d.B (D.d.kpen * D.d.δ)
        (residualChord q (D.S V) x)) =
        ∑ x, D.A.J a x * D.d.B (D.d.kpen * D.d.δ) (residualChord q' (D.S V') x) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : D.A.J a x = 0
      · simp [h]
      · rw [hr x (D.Jlocal a x h)]
    simp only [Allocation.pass, heq, hH, hJ]
  | .inr (.inl (.inl e)) =>
    simp only [Allocation.pass, hch e (D.patch_ends _ (by simp [Grid.testEnds]))
      (D.patch_ends _ (by simp [Grid.testEnds]))]
  | .inr (.inl (.inr (.inl e))) =>
    simp only [Allocation.pass, hch e (D.patch_ends _ (by simp [Grid.testEnds]))
      (D.patch_ends _ (by simp [Grid.testEnds]))]
  | .inr (.inl (.inr (.inr x))) =>
    simp only [Allocation.pass, hr x (by simp [Grid.testEnds])]
  | .inr (.inr (.inl Y)) =>
    simp only [Allocation.pass, Tests.χ]
    congr 2
    unfold Tests.Ezero
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : bondDistance Y e ≤ D.d.rcut
    · obtain ⟨he,ht⟩ := D.patch_cut Y e h
      rw [ite_eq_left h, ite_eq_left h, hch e he ht]
    · simp [h]
  | .inr (.inr (.inr x)) =>
    simp only [Allocation.pass, hr x (by simp [Grid.testEnds])]

theorem RawData.patch_guard {g : Grid} {n : ℕ} (D : RawData g n)
    (j : g.TestLabel) : D.patch j ⊆ g.guardPatch (passRadius D.M D.j₀ D.d.rcut) j :=
  centre_ball_subset_guard g j (by unfold RawData.radius passRadius; omega)

end
end SigmaModel.CompactPass

