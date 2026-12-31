module

public import SigmaModel.Statements.Tilt.Local
public import SigmaModel.Statements.Cal.Support
public import SigmaModel.Statements.Cal.Assembly
public import SigmaModel.Statements.Gap.Actual

/-! `TiltLocal.Stmt` with the premises which `GapAverage.Stmt` offers, for the present text of
`CalOutputSupport.Stmt`. -/

public section

open MeasureTheory

namespace SigmaModel

open Compact Stiff Gap Cal

/-- P2:L5810–5837. The local law of the reference for all valid rules and references. -/
theorem tiltLocal_plain (localLaw : TiltLocal.Stmt) (supp : CalOutputSupport.Stmt) :
    Cal.ForLargeRules fun r => ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ u : ℕ, ∀ δ : ℝ, 0 < δ →
      ∃ (h₀ : ℕ) (β₀ ε : ℝ), 0 < h₀ ∧ H ≤ β₀ ∧ 0 < ε ∧
      ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs),
        s.H = H → β₀ ≤ s.β → ∀ E : Cal.Reference D true, E.Valid r →
        ∀ [NeZero (s.sideAt true (Fin.last s.J : Fin (s.J+1)) / s.mesh)],
          Tilt.LocalAt (Cal.vertexLaw (K := s.mesh) E.samplers
            (E.W r.t (Fin.last s.J)) r.a₂ r.cut) u h₀ ε δ := by
  refine Cal.forLargeRules_mono ?_ localLaw
  intro r hr h
  have hfree : Tilt.FreeInput r := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,f1,f2,f3,_⟩ := hr
    exact ⟨f1,f2,f3⟩
  obtain ⟨H₀,hH₀,h⟩ := h hfree
  refine ⟨H₀,hH₀,fun H hH u δ hδ => ?_⟩
  obtain ⟨h₀,β₀,ε,a1,a2,a3,h⟩ := h H hH u δ hδ
  exact ⟨h₀,β₀,ε,a1,a2,a3,fun s hs D b1 b2 E hE =>
    h s hs D b1 b2 E hE fun i ω => supp r hr s hs D E hE i ω⟩

end SigmaModel
