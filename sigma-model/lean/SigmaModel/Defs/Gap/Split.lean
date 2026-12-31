module

public import SigmaModel.Defs.Gap.Last
public import SigmaModel.Defs.Grad.Chain
public import SigmaModel.Statements.Del.Residual

/-!
# The clauses of `Del.Rules.ChainValid`, by the part which produces them
P2:L1968–1980, L2363–2379, L3313–3314, L3447–3455, L3685, L3719, L3766–3774, L2784–2798,
L3842–3845.
They are used to split the chain readout of t.gap.lower into statements of single parts.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal ContDiff

namespace SigmaModel

open Compact Stiff Gap Grad Del Hist

section Clauses
variable {n L : ℕ} (r : Del.Rules n L) {H β : ℝ} {R : ℕ}
  {hs : (r.schedule H β R).Valid} (D : Chain (r.schedule H β R) hs)

/-- P2:L3685, L3719, L1968–1980: moving disks, path speeds and the incoming energies of the
marked stages on the actual grid. Producer: Moves, Ends and Stiff/HistoryInput. -/
def Gap.StageClause : Prop :=
  (∀ i : Fin (r.schedule H β R).J,
    letI := (D.steps false i).order
    let p := (D.steps false i).data
    StageGeometry p r.moveRadius r.pathSpeed ∧
      Hist.Incoming p r.Cmove r.Pmove r.α r.s₀) ∧
  (letI : NeZero ((r.schedule H β R).sideAt false 0) :=
      (r.schedule H β R).levelNeZero hs false 0
   letI := (r.schedule H β R).levelNeZero hs false 0
   letI := (D.initial false).order
   let p := (D.initial false).data
   StageGeometry p r.moveRadius r.pathSpeed ∧ Hist.Incoming p r.Cmove r.Pmove r.α r.s₀) ∧
  (letI := (r.schedule H β R).levelNeZero hs false (Fin.last (r.schedule H β R).J)
   letI := (D.terminal false).order
   let p := (D.terminal false).data
   StageGeometry p r.moveRadius r.pathSpeed ∧ Hist.Incoming p r.Cmove r.Pmove r.α r.s₀)

/-- P2:L3313–3314, L3447–3455: the metric `M_i` is equivalent to the squared counting norm.
Producer: Grad. -/
def Gap.MetricClause : Prop :=
  ∀ (i : Fin ((r.schedule H β R).J+1)),
    letI := (r.schedule H β R).levelNeZero hs false i
    ∀ q : Config ((r.schedule H β R).LevelSite false i) n, q ∈ chart r.t.τ →
    ∀ v, Tangent q v →
      let W := Grad.irregularWeights (r.schedule H β R) hs r.φ D.b
        (D.incoming false) (D.incoming true) i
      countSq v/2 ≤ metric r.Kvel W q v ∧ metric r.Kvel W q v ≤ r.metricBound*countSq v

/-- P2:L2363–2379, L3766–3774: predictions, their matrices and minimum families. Producer: Pred
with the matrix bound of the stiffness step. -/
def Gap.PredictionClause : Prop :=
  ∀ i : Fin (r.schedule H β R).J,
    let g := (r.schedule H β R).grid hs false i
    let I := D.incoming false i
    (∀ Y x, |g.Q r.φ Y x| ≤ r.Cpred/(L : ℝ)^2) ∧
    (∀ Y : g.Y, ∑ Z : g.Y,
      |D.K false i.succ Y Z - (if Y = Z then 1 else 0) +
        (g.Q r.φ * g.P r.φ I.K) Y Z| ≤ r.Cquad / D.b i.val) ∧
    (∀ V : Config g.Y n, ∀ dv : ℝ, 0 ≤ dv →
      (∀ e : Bond g.coarse, chord V e ≤ dv) →
      ∀ e : Bond g.fine,
        ‖g.predict r.φ I.K V e.1 - g.predict r.φ I.K V e.tip‖ ≤ r.Cpred/L*dv) ∧
    (∀ Sstar, g.MinimumFamily r.φ (D.b i.val) r.t.τ I Sstar →
      g.CentreJetBound (4*r.t.τ) r.Cquad r.ac Sstar 1 ∧
      (∀ V ∈ chart (4*r.t.τ), ∀ dv : ℝ, 0 ≤ dv →
        (∀ e : Bond g.coarse, chord V e ≤ dv) →
        ∀ x, ‖(Sstar V x : Amb (r.schedule H β R).n)-g.predict r.φ I.K V x‖ ≤ r.Cquad/2*dv^2) ∧
      ∀ V ∈ chart (4*r.t.τ), ∀ V' ∈ chart (4*r.t.τ),
        ∀ A : Finset g.Y, A.Nonempty → (∀ Y ∉ A, V Y = V' Y) →
        ∀ x, dist (Sstar V x) (Sstar V' x) ≤
          r.Cquad*Real.exp (-r.ac*Hist.setDistance {g.index x} A))

/-- The residual controls of P2:L2784–2798 and L3842–3845, asked only at three components.
Producer: Del (`DelThreeControls`). -/
def Gap.ThreeControls : Prop :=
  ∀ h3 : n = 3, (show Prop from by subst n; exact DelThreeControls r D)

end Clauses

end SigmaModel
