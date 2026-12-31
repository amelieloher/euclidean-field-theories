module

public import SigmaModel.Defs.Hist.Observation
import SigmaModel.Proofs.Compact.PassExtension.Geometry
import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry

/-!
# The second difference of the incoming energy (for `DelReverseHistoryBias`), P2:L3812–3813
For an observation step the history energy is the incoming energy plus terms which are local to
one bond or one block. Hence the increment bound of the history energy (e.clk.inc) gives the
same bound for the second difference of the incoming energy.
-/

public section

namespace SigmaModel.DelReverseHistoryBias

open Compact Hist

variable {g : Grid} {d : ℕ}

/-- The terms of the observation energy which are added to the incoming energy. -/
private noncomputable def localPart (φ : ℝ → ℝ) (t : Tests) (q : Config g.X d)
    (V : Config g.Y d) : ℝ :=
  t.V q + g.Wzero φ q V + g.Nzero φ t q V

private theorem localPart_second_diff (hg : g.Legal) (φ : ℝ → ℝ) (t : Tests)
    (V : Config g.Y d) {P₀ : Finset g.Y} {s : ℕ} (hs : 1 ≤ s)
    {q₀ q₁ v₀ v₁ : Config g.X d}
    (hq : ∀ x, g.index x ∉ P₀ → q₁ x = q₀ x) (hv : ∀ x, g.index x ∉ P₀ → v₁ x = v₀ x)
    (hnear : ∀ x, g.index x ∈ neighbourhood P₀ s → q₀ x = v₀ x ∧ q₁ x = v₁ x) :
    localPart φ t q₁ V - localPart φ t q₀ V =
      localPart φ t v₁ V - localPart φ t v₀ V := by
  have hmem : ∀ Y Z : g.Y, Z ∈ P₀ → siteDist Y Z ≤ s → Y ∈ neighbourhood P₀ s :=
    fun Y Z hZ h => Finset.mem_filter.2 ⟨Finset.mem_univ _, Z, hZ, h⟩
  have hself : ∀ Y : g.Y, siteDist Y Y = 0 := fun Y =>
    (Bg.PathGeometry.dist_zero_iff Y Y).2 rfl
  have hbond : ∀ e : Bond g.fine,
      t.B t.δ (chord q₁ e) - t.B t.δ (chord q₀ e) =
        t.B t.δ (chord v₁ e) - t.B t.δ (chord v₀ e) := by
    intro e
    by_cases h : g.index e.1 ∈ P₀ ∨ g.index e.tip ∈ P₀
    · have h1 := CompactPass.index_tip_dist g hg e
      have both : g.index e.1 ∈ neighbourhood P₀ s ∧ g.index e.tip ∈ neighbourhood P₀ s := by
        rcases h with h | h
        · refine ⟨hmem _ _ h (by rw [hself]; exact Nat.zero_le _), hmem _ _ h ?_⟩
          rw [Bg.PathGeometry.dist_comm]
          exact h1.trans hs
        · exact ⟨hmem _ _ h (h1.trans hs), hmem _ _ h (by rw [hself]; exact Nat.zero_le _)⟩
      have a := hnear _ both.1
      have b := hnear _ both.2
      simp only [chord, a.1, a.2, b.1, b.2]
    · rw [not_or] at h
      simp only [chord, hq _ h.1, hq _ h.2, hv _ h.1, hv _ h.2, sub_self]
  have hblock : ∀ Y : g.Y,
      (g.noiseChord φ q₀ V Y = g.noiseChord φ v₀ V Y ∧
        g.noiseChord φ q₁ V Y = g.noiseChord φ v₁ V Y) ∨
      (g.noiseChord φ q₁ V Y = g.noiseChord φ q₀ V Y ∧
        g.noiseChord φ v₁ V Y = g.noiseChord φ v₀ V Y) := by
    intro Y
    have hmean : ∀ a b : Config g.X d, (∀ x, g.index x = Y → a x = b x) →
        g.noiseChord φ a V Y = g.noiseChord φ b V Y := by
      intro a b hab
      have : g.mean φ a Y = g.mean φ b Y := by
        unfold Grid.mean
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : g.index x = Y
        · rw [hab x hx]
        · have h0 : g.Q φ Y x = 0 := by
            unfold Grid.Q Grid.raw
            rw [ite_eq_right hx, zero_div]
          rw [h0, zero_smul, zero_smul]
      unfold Grid.noiseChord
      rw [this]
    by_cases hY : Y ∈ P₀
    · have hn := hmem Y Y hY (by rw [hself]; exact Nat.zero_le _)
      exact .inl ⟨hmean _ _ fun x hx => (hnear x (hx ▸ hn)).1,
        hmean _ _ fun x hx => (hnear x (hx ▸ hn)).2⟩
    · exact .inr ⟨hmean _ _ fun x hx => hq x (hx ▸ hY), hmean _ _ fun x hx => hv x (hx ▸ hY)⟩
  have hfun : ∀ F : ℝ → ℝ, ∑ Y, F (g.noiseChord φ q₁ V Y) - ∑ Y, F (g.noiseChord φ q₀ V Y) =
      ∑ Y, F (g.noiseChord φ v₁ V Y) - ∑ Y, F (g.noiseChord φ v₀ V Y) := by
    intro F
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rcases hblock Y with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]
    · rw [h0, h1, sub_self, sub_self]
  have hV : t.V q₁ - t.V q₀ = t.V v₁ - t.V v₀ := by
    unfold Tests.V
    rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun e _ => hbond e)
  have hW := hfun (fun a => a ^ 2 / 2)
  have hN := congrArg (t.ζ * ·) (hfun (t.B (t.h * t.δ)))
  simp only [mul_sub] at hN
  unfold localPart Grid.Wzero Grid.Nzero
  linarith

/-- e.clk.inc for the incoming energy, read from the history energy of an observation step. -/
theorem incoming_second_diff (hg : g.Legal) {p : StepData g.X g.Y g.Y g.TestLabel d}
    {φ : ℝ → ℝ} {t : Tests} {U : Config g.X d → ℝ} {S : Config g.Y d → Config g.X d}
    {θ : ℝ} {a : Allocation g} (hobs : ObservationStep g p φ t U S θ a) {C α : ℝ}
    {P s₀ : ℕ} (hinc : Incoming p C P α s₀) (V : Config g.Y d) (P₀ : Finset g.Y) {s : ℕ}
    (hs₀ : s₀ ≤ s) (hs : 1 ≤ s) {q₀ q₁ v₀ v₁ : Config g.X d}
    (h₀ : q₀ ∈ chart t.τ) (h₁ : q₁ ∈ chart t.τ) (h₀' : v₀ ∈ chart t.τ)
    (h₁' : v₁ ∈ chart t.τ)
    (hq : ∀ x, g.index x ∉ P₀ → q₁ x = q₀ x) (hv : ∀ x, g.index x ∉ P₀ → v₁ x = v₀ x)
    (hnear : ∀ x, g.index x ∈ neighbourhood P₀ s → q₀ x = v₀ x ∧ q₁ x = v₁ x) :
    |(U q₁ - U q₀) - (U v₁ - U v₀)| ≤ C * p.b ^ P * P₀.card * Real.exp (-α * s) := by
  obtain ⟨hblock, hobsBlock, -, hchart, -, -, henergy, -⟩ := hobs
  have hmem : ∀ q ∈ chart t.τ, (q, V) ∈ p.chart := by
    intro q hq
    rw [hchart]
    exact hq
  have hag : ∀ (A : Finset g.Y) (a b : Config g.X d), (∀ x, g.index x ∈ A → a x = b x) →
      p.Agree A (a, V) (b, V) := by
    intro A a b hab z hz
    cases z with
    | inr y => rfl
    | inl x =>
      change p.block x ∈ A at hz
      rw [hblock] at hz
      exact hab x hz
  have key := hinc.increment P₀ s hs₀ (q₀, V) (hmem _ h₀) (q₁, V) (hmem _ h₁)
    (v₀, V) (hmem _ h₀') (v₁, V) (hmem _ h₁')
    (hag _ _ _ fun x hx => (hq x (Finset.mem_sdiff.1 hx).2).symm)
    (hag _ _ _ fun x hx => (hv x (Finset.mem_sdiff.1 hx).2).symm)
    (hag _ _ _ fun x hx => (hnear x hx).1) (hag _ _ _ fun x hx => (hnear x hx).2)
  have he : ∀ q ∈ chart t.τ, p.energy (q, V) = U q + localPart φ t q V := by
    intro q hq
    rw [henergy _ (hmem q hq)]
    unfold Grid.Aincoming localPart
    ring
  rw [he _ h₀, he _ h₁, he _ h₀', he _ h₁'] at key
  have hR := localPart_second_diff hg φ t V hs hq hv hnear
  refine le_of_eq_of_le (congrArg _ ?_) key
  linarith

end SigmaModel.DelReverseHistoryBias
