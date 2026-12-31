module

public import SigmaModel.Statements.Del.Reverse

/-!
# x.del.combinedCost (P2:L3731–3739)
For the conditional data of a chain step, `DelReverseCost` is the integrand of
`Del.reverseBias`.
-/

@[expose] public section

namespace SigmaModel

open Compact Hist Stiff Grad Del MeasureTheory

theorem delReverseCost_eq {L : ℕ} {r : Rules 3 L} {H β : ℝ} {R : ℕ}
    {hs : (r.schedule H β R).Valid} (D : Chain (r.schedule H β R) hs)
    (l : Fin (r.schedule H β R).J) (u c : ℝ)
    (F : Config ((r.schedule H β R).grid hs false l).X 3 → ℂ)
    (o : ((r.schedule H β R).grid hs false l).Y)
    (V : Config ((r.schedule H β R).grid hs false l).Y 3) :
    letI := (D.steps false l).order
    let g := (r.schedule H β R).grid hs false l
    let p := (D.steps false l).data
    let res := fun V => g.conditionalFine r.φ r.t (D.b l.val) ((D.laws false).U l.castSucc)
      ((D.laws false).centres l) ((D.laws false).Zstep l) V
    ∀ W : ConditionalData g 2, W.φ = r.φ → W.tests = r.t → W.b = D.b l.val →
      W.incoming = D.incoming false l → W.centres = (D.laws false).centres l →
      W.Z = (D.laws false).Zstep l →
      DelReverseCost W p u c F o V =
        (∫ q, ∫ γ, ∑ x, Real.exp (-u*siteDist (t := g.coarse) (w := g.coarse) o (g.index x)) *
          complexSiteSq (X := g.X) F (Collection.undo γ (q,V)).1 x ∂p.π ∅ (q,V) ∂res V) +
        Real.exp (-c*D.b l.val) * ∫ q, historyRemoval p u (some o) F (q,V) ∂res V := by
  intro g p res W h1 h2 h3 h4 h5 h6
  have h : compactResidual W V = res V := by
    unfold compactResidual
    rw [h1, h2, h3, h4, h5, h6]
    rfl
  unfold DelReverseCost residualRemoval
  rw [h, h3]
  rfl

end SigmaModel
