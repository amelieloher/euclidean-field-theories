module

public import SigmaModel.Statements.Cal.Scalar
public import SigmaModel.Statements.Grad.Lift

/-!
# l.cal.bonds, P2:L4828–4865
The coefficient of the parent bond norm is fixed at one half before the
moment order. The starting measure may be singular and any depth is legal.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SigmaModel

open Compact Stiff Cal

/-- Single-step contraction and distance to the parent (P2:L4854–4863).
The reverse-start index w is at least the coarse step index. -/
def CalBondStep.Stmt : Prop :=
  ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ p : ℝ≥0, 1 ≤ p →
    ∃ C : ℝ, 0 < C ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
    ∀ E : Reference D true, E.Valid r →
    ∀ (w : Fin (s.J+1)) (ν : Measure (Level s true w)),
      Supported ν (levelSupport D r.t true w) →
    ∀ (i : Fin s.J), i.succ ≤ w →
      let μ := E.restart w ν
      let g := s.grid hs true i
      bondLp true i.castSucc hs μ p ≤
        bondLp true i.succ hs μ p / 2 + C * spinNoise (D.b (i.val+1 : ℕ)) ∧
      fieldLpLe μ p (fun z (x : g.X) =>
        (z.v i.castSucc x : Amb s.n) - (z.v i.succ (g.index x) : Amb s.n))
        (C * (spinNoise (D.b (i.val+1 : ℕ)) + bondLp true i.succ hs μ p))

/-- Bond bounds for a reverse run, including the last and initial levels.
P2:L4828–4837. -/
def CalBonds.Stmt : Prop :=
  ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ p : ℝ≥0, 1 ≤ p →
    ∃ C : ℝ, 0 < C ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
    ∀ E : Reference D true, E.Valid r →
    ∀ (w : Fin (s.J+1)) (ν : Measure (Level s true w)),
      Supported ν (levelSupport D r.t true w) →
    let μ := E.restart w ν
    (∀ i : Fin (s.J+1), i ≤ w →
      bondLp true i hs μ p ≤ C*spinNoise (D.b i.val) +
        (1/2 : ℝ)^(w.val-i.val)*bondLp true w hs μ p) ∧
    ∀ i : Fin s.J, i.succ ≤ w →
      let g := s.grid hs true i
      fieldLpLe μ p (fun z (x : g.X) =>
        (z.v i.castSucc x : Amb s.n) - (z.v i.succ (g.index x) : Amb s.n))
        (C*(spinNoise (D.b (i.val+1 : ℕ)) + bondLp true i.succ hs μ p))

end SigmaModel
