module

public import SigmaModel.Defs.Stiff.Systems
import SigmaModel.Proofs.Compact.Allocation.CoeffBounds

/-! Allocation rows and observation margins for `ClockPasses`, P2:L1124–1129, L1156–1164. -/

public section

open SigmaModel.Compact SigmaModel.Compact.AllocationProof SigmaModel.Stiff SigmaModel.Hist

namespace SigmaModel.ClockPasses

variable {d : ℕ} {r : ClockRules d} {g : Grid}

/-- Bounds on exponential sums over the bonds and observations of one grid. -/
@[expose] def InputExponentialMass (g : Grid) (c W : ℝ) : Prop :=
  (∀ j, ∑ e, Real.exp (-c * g.inputDistance j e) ≤ W) ∧
  (∀ e, ∑ f : Bond g.fine, Real.exp (-c * g.inputDistance (.inl f) e) ≤ W * ((g.L : ℝ)+1)^2) ∧
  (∀ e, ∑ Y : g.Y, Real.exp (-c * g.inputDistance (.inr Y) e) ≤ W)

/-- The fine-bond row budget follows from the two exponential mass bounds. -/
theorem fine_rows {C₁ c₁ C₂ c₂ W₁ W₂ τ : ℝ} (M : ℕ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hτ : 0 < τ) (hmass₁ : InputExponentialMass g c₁ W₁) (hmass₂ : InputExponentialMass g c₂ W₂)
    (hτW : τ * (C₂*W₂) ≤ C₁ * (g.L : ℝ)^(-9/10 : ℝ) * W₁)
    (hR : (2*C₁*W₁) * (g.L : ℝ)^(-9/10 : ℝ) ≤ 1/16) :
    ∀ e : Bond g.fine, ∑ f, g.aCoeff C₁ c₁ C₂ c₂ τ M (.inl e) f < 1/8 := by
  obtain ⟨hr₁, hc₁, _⟩ := hmass₁
  obtain ⟨hr₂, hc₂, hn₂⟩ := hmass₂
  have hτW' : C₂*τ*W₂ ≤ C₁ * (g.L : ℝ)^(-9/10 : ℝ) * W₁ := calc
    _ = τ * (C₂*W₂) := by ring
    _ ≤ _ := hτW
  obtain ⟨_, hrow, _, _, _⟩ :=
    aCoeff_bounds g M hC₁ hC₂ hτ hr₁ hc₁ hr₂ hc₂ hn₂ hτW'
  intro e
  refine (hrow e).trans_lt ?_
  have he : 2*C₁*(g.L : ℝ)^(-9/10 : ℝ)*W₁ = (2*C₁*W₁)*(g.L : ℝ)^(-9/10 : ℝ) := by ring
  rw [he]
  exact hR.trans_lt (by norm_num)

/-- The transfers of the incoming bond and observation chords to coarse chords and residuals. -/
@[expose] def ChordReads {n : ℕ} (g : Grid) (φ : ℝ → ℝ) (A : Allocation g)
    (q S : Config g.X n) (V : Config g.Y n) : Prop :=
  ∀ j, g.inputChord φ q V j ≤
    (∑ e, A.a j e * chord V e) + ∑ x, A.b j x * residualChord q S x

/-- Combine the chart and residual mean guards with the test margin estimate. -/
theorem observation_margins {P : PassConstants r.t.τ}
    {I : Incoming g (d+1)} {S : Config g.Y (d+1) → Config g.X (d+1)}
    (hτ : 0 < r.t.τ)
    (hchart : ∀ q : Config g.X (d+1), q ∈ chart r.t.τ → ∀ Y, 3/4 < ‖g.mean r.φ q Y‖)
    (hresidual : ∀ V ∈ chart r.t.τ, ∀ q : Config g.X (d+1),
      (∀ x, residualChord q (S V) x ≤ 2*r.t.σ) → ∀ Y, 3/4 < ‖g.mean r.φ q Y‖)
    (hchords : ∀ V ∈ chart (4*r.t.τ), ∀ q : Config g.X (d+1),
      (∀ Y, 1/2 < ‖g.mean r.φ q Y‖) → ChordReads g r.φ (r.input P g I S).A q (S V) V)
    (hmargin : ∀ V ∈ chart r.t.τ, ∀ q : Config g.X (d+1),
      (∀ Y, 1/2 < ‖g.mean r.φ q Y‖) → (∀ x, residualChord q (S V) x ≤ 2*r.t.σ) →
      ChordReads g r.φ (r.input P g I S).A q (S V) V →
      q ∈ chart (r.t.τ/4) ∧ (Ecut r.t.rate V ≤ 8*r.t.T →
        Ecut r.t.rate q < r.t.T/2 ∧ ∀ Y, g.noiseChord r.φ q V Y < r.t.ν₀/2)) :
    ObservationMargins (r.input P g I S) r.φ r.t := by
  refine ⟨hchart, fun V hV q hq => ?_⟩
  have hm (Y : g.Y) : 1/2 < ‖g.mean r.φ q Y‖ := by linarith [hresidual V hV q hq Y]
  have hread := hchords V (fun e => (hV e).trans (by linarith)) q hm
  obtain ⟨hchart', he⟩ := hmargin V hV q hm hq hread
  exact ⟨hchart', hm, he⟩

end SigmaModel.ClockPasses
