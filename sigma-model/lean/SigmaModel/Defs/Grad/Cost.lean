module

public import SigmaModel.Defs.Grad.Lift
public import SigmaModel.Defs.Gradient
public import SigmaModel.Defs.Grad.Weights
public import SigmaModel.Defs.Hist.Observation
public import SigmaModel.Defs.Hist.Deletion

/-!
# x.grad.cost, x.grad.deletion, x.grad.initialRemoval
P2:L3497–3514, L3606. Site supremum follows integration for each omission.
Removal costs use all omissions; omitted gradient costs use nonempty ones.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace SigmaModel.Grad

open Compact Hist Stiff

noncomputable section

def complexSiteSq {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    (f : Config X n → ℂ) (q : Config X n) (x : X) : ℝ :=
  siteDerivativeSq (fun q => (f q).re) q x +
    siteDerivativeSq (fun q => (f q).im) q x

def complexDualSq {R n : ℕ} [NeZero R] (Kvel : ℝ)
    (W : Matrix (Site R R) (Site R R) ℝ) (f : Config (Site R R) n → ℂ)
    (q : Config (Site R R) n) : ℝ :=
  dualSq q (metric Kvel W q) (derivative (fun q => (f q).re) q).toLinearMap +
    dualSq q (metric Kvel W q) (derivative (fun q => (f q).im) q).toLinearMap

def omittedGradient {R n : ℕ} [NeZero R] (tests : Tests) (b : ℝ)
    (U : Config (Site R R) n → ℝ) (f : Config (Site R R) n → ℂ) : ℝ :=
  ∑ x, sSup { t | ∃ D : Finset (Site R R), D.Nonempty ∧
    t = ∫ q, complexSiteSq f q x ∂omittedLaw tests b U D }

def gradientCost {R n : ℕ} [NeZero R] (tests : Tests) (b Kvel : ℝ)
    (U : Config (Site R R) n → ℝ) (W : Matrix (Site R R) (Site R R) ℝ)
    (f : Config (Site R R) n → ℂ) : ℝ :=
  (∫ q, complexDualSq Kvel W f q ∂compactLaw tests b U) +
    omittedGradient tests b U f

def costIntegrable {R n : ℕ} [NeZero R] (tests : Tests) (b Kvel : ℝ)
    (U : Config (Site R R) n → ℝ) (W : Matrix (Site R R) (Site R R) ℝ)
    (f : Config (Site R R) n → ℂ) : Prop :=
  Integrable (complexDualSq Kvel W f) (compactLaw tests b U) ∧
    ∀ x D, Integrable (fun q => complexSiteSq f q x) (omittedLaw tests b U D)

def microscopicEnergy {R n : ℕ} [NeZero R] (β : ℝ)
    (f : Config (Site R R) n → ℂ) : ℝ :=
  ∫ q, ∑ x, complexSiteSq f q x ∂torusLaw β R R n

def historyTest {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
    (h : StepData X Y (Site R R) J n) (f : Config X n → ℂ)
    (r : State X Y n) (Γ : h.Collection) : ℂ :=
  f (Collection.undo Γ r).1

def historyMean {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
    (h : StepData X Y (Site R R) J n) (f : Config X n → ℂ)
    (r : State X Y n) : ℂ :=
  ∫ Γ, historyTest h f r Γ ∂h.π ∅ r

def historyRemoval {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
    (h : StepData X Y (Site R R) J n) (u₀ : ℝ) (o : Option (Site R R))
    (f : Config X n → ℂ) (r : State X Y n) : ℝ :=
  h.form ∅ r (match o with
    | none => fun _ => 1
    | some x => spatialWeight h x u₀) (historyTest h f r)

def projectedTest {g : Grid} {d : ℕ} [LinearOrder g.TestLabel]
    (D : ConditionalData g d) (h : StepData g.X g.Y g.Y g.TestLabel (d+1))
    (f : Config g.X (d+1) → ℂ) (V : Config g.Y (d+1)) : ℂ :=
  ∫ q, historyMean h f (q,V) ∂compactResidual D V

def residualRemoval {g : Grid} {d : ℕ} [LinearOrder g.TestLabel]
    (D : ConditionalData g d) (h : StepData g.X g.Y g.Y g.TestLabel (d+1))
    (u₀ : ℝ) (o : Option g.Y) (f : Config g.X (d+1) → ℂ)
    (V : Config g.Y (d+1)) : ℝ :=
  ∫ q, historyRemoval h u₀ o f (q,V) ∂compactResidual D V

def removalCost {R n : ℕ} [NeZero R] (tests : Tests) (b : ℝ)
    (U : Config (Site R R) n → ℝ)
    (Rcost : Option (Site R R) → Config (Site R R) n → ℝ) : ℝ :=
  (∫ q, Rcost none q ∂compactLaw tests b U) +
    ∑ o, sSup (Set.range (fun D : Finset (Site R R) =>
      ∫ q, Rcost (some o) q ∂omittedLaw tests b U D))

def removalIntegrable {R n : ℕ} [NeZero R] (tests : Tests) (b : ℝ)
    (U : Config (Site R R) n → ℝ)
    (Rcost : Option (Site R R) → Config (Site R R) n → ℝ) : Prop :=
  Integrable (Rcost none) (compactLaw tests b U) ∧
    ∀ o D, Integrable (Rcost (some o)) (omittedLaw tests b U D)

def initialTest {R n : ℕ} [NeZero R] [LinearOrder (InitialLabel R)]
    (h : StepData (Site R R) Empty (Site R R) (InitialLabel R) n)
    (f : Config (Site R R) n → ℂ) : Config (Site R R) n → ℂ :=
  fun q => historyMean h f (spinState q)

def initialRemoval {R n : ℕ} [NeZero R] [LinearOrder (InitialLabel R)]
    (h : StepData (Site R R) Empty (Site R R) (InitialLabel R) n)
    (u₀ : ℝ) (o : Option (Site R R)) (f : Config (Site R R) n → ℂ)
    (q : Config (Site R R) n) : ℝ :=
  historyRemoval h u₀ o f (spinState q)

end
end SigmaModel.Grad
