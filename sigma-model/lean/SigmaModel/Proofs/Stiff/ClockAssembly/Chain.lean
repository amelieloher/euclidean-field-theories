module

public import SigmaModel.Proofs.Stiff.ClockAssembly.Step
public import SigmaModel.Statements.Stiff.Construction

/-!
# t.grad.scales: the two extensions of a chain from one step, P2:L2976–3058
`Extends` and `Finishes` from the step of a pair of grids, the geometry of the schedule and the
bookkeeping of the chain.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Pred SigmaModel.Stiff SigmaModel.Hist
open scoped ENNReal Matrix

namespace SigmaModel.ClockSupply

noncomputable section

variable {d : ℕ} {r : ClockRules d}

theorem extends_of (hd : 2 ≤ d) (hG : ScheduleGeometry.Stmt) (hA : ChainStart.Stmt)
    (hB : ChainStep.Stmt) (ha : 0 < r.a) {Cinc ρ : ℝ} (hCi : 0 < Cinc)
    (h : r.Supplies Cinc ρ) : r.Extends Cinc ρ := by
  have hsteps := steps_of hd h
  obtain ⟨hS, hL, -, hstart, -, -⟩ := h
  obtain ⟨b₁, B₁, m₁, hb₁, hB₁, hA⟩ := hA d hd r hS hL hstart
  obtain ⟨b₂, B₂, c₂, m₂, hb₂, hB₂, hc₂, hB⟩ := hB d hd r hS hL Cinc ρ hCi hsteps
  intro D₀ C' hD₀ hC'
  obtain ⟨H₀, hH₀, hG⟩ := hG (d+1) r.L r.t.mesh (by omega) (by have := hS.side.1; omega)
    hS.side.2.1 hL.valid.2.2.2.2.2.2.2.2.2.2.2.2.1 r.a D₀ (max B₁ B₂) (min 1 c₂) (max 1 C') ha hD₀
    (lt_max_of_lt_left hB₁) (lt_min one_pos hc₂) (lt_max_of_lt_left one_pos) (max m₁ m₂)
  refine ⟨max H₀ b₂, le_max_of_le_left hH₀, fun H hH => ?_⟩
  obtain ⟨β₀, hβ₀, hG⟩ := hG H ((le_max_left _ _).trans hH)
  refine ⟨max β₀ b₁, hβ₀.trans (le_max_left _ _), fun β hβ R hR => ?_⟩
  obtain ⟨hs, hroom⟩ := hG β ((le_max_left _ _).trans hβ) R hR
  refine ⟨hs, ?_, ?_⟩
  · exact hA D₀ H β R hs ((le_max_right _ _).trans hβ)
      (hroom.mono (le_max_left _ _) hB₁.le (min_le_left _ _) (le_max_left _ _) (le_max_left _ _))
  · exact hB D₀ H β C' R hs ((le_max_right _ _).trans hH) hC'
      (hroom.mono (le_max_right _ _) hB₂.le (min_le_right _ _) (le_max_right _ _)
        (le_max_right _ _))

theorem finishes_of (hd : 2 ≤ d) (hG : ScheduleGeometry.Stmt) (hE : ChainEnd.Stmt)
    (ha : 0 < r.a) {Cinc ρ : ℝ} (h : r.Supplies Cinc ρ) : r.Finishes := by
  obtain ⟨hS, hL, hP, -, hends, -⟩ := h
  obtain ⟨b₁, B₁, c₁, m₁, hb₁, hB₁, hc₁, hE⟩ := hE d hd r hS hL hP hends
  intro D₀ C' hD₀ hC'
  obtain ⟨H₀, hH₀, hG⟩ := hG (d+1) r.L r.t.mesh (by omega) (by have := hS.side.1; omega)
    hS.side.2.1 hL.valid.2.2.2.2.2.2.2.2.2.2.2.2.1 r.a D₀ B₁ c₁ C' ha hD₀ hB₁ hc₁ hC' m₁
  refine ⟨max H₀ b₁, le_max_of_le_left hH₀, fun H hH => ?_⟩
  obtain ⟨β₀, hβ₀, hG⟩ := hG H ((le_max_left _ _).trans hH)
  refine ⟨β₀, hβ₀, fun β hβ R hR hs D hD hlow hup => ?_⟩
  obtain ⟨hs', hroom⟩ := hG β hβ R hR
  exact hE D₀ H β C' R hs ((le_max_right _ _).trans hH) hC' hroom D hD hlow hup

/-- The construction from the constants and the chain. -/
theorem construction_of (hC : ForClockRules fun _ r Cinc ρ => r.Supplies Cinc ρ)
    (hG : ScheduleGeometry.Stmt) (hA : ChainStart.Stmt) (hB : ChainStep.Stmt)
    (hE : ChainEnd.Stmt) : CompactClockConstruction.Stmt :=
  ForClockRules.mono (Q' := fun _ r Cinc ρ => r.Extends Cinc ρ ∧ r.Finishes)
    (fun _ hd _ _ _ ha hCi _ _ h => ⟨extends_of hd hG hA hB ha hCi h, finishes_of hd hG hE ha h⟩)
    hC

end
end SigmaModel.ClockSupply
