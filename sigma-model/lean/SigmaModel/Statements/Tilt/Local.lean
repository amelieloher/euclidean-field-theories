module

public import SigmaModel.Defs.Tilt.Reference

/-!
# t.tilt.local, u.tilt.rectangle, P2:L5201–5217, L5759–5767, L4567,L5310–5312
The terminal marginal form suffices for P2:L5832–5837. Projection of a
joint tilt decreases relative entropy; restoring the reference conditional
law lifts a marginal tilt at exactly its marginal entropy.
-/

@[expose] public section

open MeasureTheory InformationTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt

namespace SigmaModel

/-- Uniform terminal local laws, with the same homogeneous experiment and
rules as Section 9. Both the side and entropy thresholds precede beta,
period, square and exterior-dependent changes of density. -/
def Tilt.LocalAtRules (r : Cal.Rules) (H : ℝ) : Prop :=
  ∀ u : ℕ, ∀ δ : ℝ, 0 < δ →
    ∃ (h₀ : ℕ) (β₀ ε : ℝ), 0 < h₀ ∧ H ≤ β₀ ∧ 0 < ε ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs),
      s.H = H → β₀ ≤ s.β → ∀ E : Cal.Reference D true, E.Valid r →
      PointwiseOutputSupport E r →
      ∀ [NeZero (s.sideAt true (Fin.last s.J : Fin (s.J+1)) / s.mesh)],
        LocalAt (Cal.vertexLaw (K := s.mesh) E.samplers
          (E.W r.t (Fin.last s.J)) r.a₂ r.cut) u h₀ ε δ

def TiltLocal.Stmt : Prop :=
  Tilt.ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, LocalAtRules r H

end SigmaModel
