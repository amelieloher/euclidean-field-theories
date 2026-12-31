module

public import SigmaModel.Statements.Del.Residual

/-!
# The projected tests of a valid chain, P2:L3499–3503, L3553, L3612
Regularity without a bound; used at each level of p.del.insert and p.del.disk.
-/

@[expose] public section

namespace SigmaModel

open Compact Hist Stiff Grad Del MeasureTheory
open scoped ENNReal ContDiff

/-- P2:L3499-3503, L3553, L3612. All projected tests of a valid chain are measurable,
bounded, smooth on the chart, and have integrable costs. No bound is claimed. -/
def DelLevelTests.Stmt : Prop :=
  ∀ (L : ℕ) (r : Rules 3 L), r.Valid →
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧
    ∀ (H β : ℝ) (R : ℕ), H₀ ≤ H → ∀ hs : (r.schedule H β R).Valid,
    ∀ D : Chain (r.schedule H β R) hs, r.ChainValid D → DelThreeControls r D →
    ∀ K : ReverseKernels (r.schedule H β R) hs false, ReverseIdentities D r.φ r.t K →
    letI := (r.schedule H β R).levelNeZero hs false 0
    ∀ f : Config ((r.schedule H β R).LevelSite false 0) 3 → ℂ,
      Measurable f → ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ) →
    ∀ i : Fin ((r.schedule H β R).J+1),
      letI := (r.schedule H β R).levelNeZero hs false i
      Measurable (projected K f i) ∧ boundedTest (projected K f i) ∧
      ContDiffOn ℝ ∞ (normalizedExtension (projected K f i)) (ambientChart (chart r.t.τ)) ∧
      costIntegrable r.t (D.b i.val) r.Kvel ((D.laws false).U i)
        (irregularWeights (r.schedule H β R) hs r.φ D.b (D.incoming false) (D.incoming true)
          i) (projected K f i)

end SigmaModel
