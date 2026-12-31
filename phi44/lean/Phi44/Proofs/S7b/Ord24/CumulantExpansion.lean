module

public import Phi44.Statements.Foundations.S7b.CumulantCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Phi44.Proofs.S7b.Ord24.IntervalTaylor
import Phi44.Proofs.S7b.Ord5.Parameter
import Phi44.Proofs.S7b.Ord5.Convolution
import Mathlib.Tactic.Ring

/-!
# Affine parameter interpolation of a cumulant

The integral of a parameter derivative adds a factor with a minus sign.
The quadratic remainder in e.expand adds two copies of the factor
(paper lines 1453–1458).
-/

open MeasureTheory Set intervalIntegral
open scoped ContDiff

namespace Phi44.Proofs.Ord24

variable {X : Type} [Fintype X] [DecidableEq X]

/-- First- and second-order expansions along a coercive affine path.
The parameter derivative supplies continuity of the integrands. -/
public theorem cumulantExpansion (hparam : JointCumulant.DerivParameter.Stmt)
    {W G : (X → ℝ) → ℝ} (hW : ContDiff ℝ ∞ W) (hG : HasBoundedHigherDerivs G)
    {a b c : ℝ} (hc : 0 < c)
    (hco : ∀ t ∈ uIcc a b, HessianGE c (fun x => W x + t * G x))
    {l : ℕ} (hl : 1 ≤ l) (F : Fin l → (X → ℝ) → ℝ) (hF : ∀ j, HasExpGrowth (F j)) :
    let μ := fun t => gibbsLaw (fun x => W x + t * G x)
    jointCumulant (μ b) F - jointCumulant (μ a) F =
        -(∫ t in a..b, jointCumulant (μ t) (Fin.cons G F)) ∧
    jointCumulant (μ b) F = jointCumulant (μ a) F -
        (b - a) * jointCumulant (μ a) (Fin.cons G F) +
        ∫ t in a..b, (b - t) * jointCumulant (μ t) (Fin.cons G (Fin.cons G F)) := by
  let μ := fun t => gibbsLaw (fun x => W x + t * G x)
  let F₁ : Fin (l + 1) → (X → ℝ) → ℝ := Fin.cons G F
  let F₂ : Fin (l + 2) → (X → ℝ) → ℝ := Fin.cons G F₁
  have hGexp := ordFive_hasExpGrowth hG
  have hF₁ : ∀ j, HasExpGrowth (F₁ j) := Fin.cases hGexp hF
  have hF₂ : ∀ j, HasExpGrowth (F₂ j) := Fin.cases hGexp hF₁
  have hd {n : ℕ} (hn : 1 ≤ n) (A : Fin n → (X → ℝ) → ℝ) (hA : ∀ j, HasExpGrowth (A j)) :
      ∀ t ∈ uIcc a b, HasDerivAt (fun s => jointCumulant (μ s) A)
        (-jointCumulant (μ t) (Fin.cons G A)) t :=
    fun t ht => ordFive_cumulant_parameter hparam hW hG hGexp hc (hco t ht) hn A hA
  have hg (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun s => -jointCumulant (μ s) F₁) (jointCumulant (μ t) F₂) t :=
    (hd (by omega) F₁ hF₁ t ht).neg.congr_deriv (neg_neg _)
  have hc₁ : ContinuousOn (fun t => -jointCumulant (μ t) F₁) (uIcc a b) :=
    fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have hc₂ : ContinuousOn (fun t => jointCumulant (μ t) F₂) (uIcc a b) :=
    fun t ht => (hd (by omega) F₂ hF₂ t ht).continuousAt.continuousWithinAt
  constructor
  · rw [endpointDifference (hd hl F hF) hc₁, intervalIntegral.integral_neg]
  · have h := secondOrderRemainder (hd hl F hF) hg hc₂
    change jointCumulant (μ b) F = jointCumulant (μ a) F -
        (b - a) * jointCumulant (μ a) F₁ + ∫ t in a..b, (b - t) * jointCumulant (μ t) F₂
    rw [← h]
    ring

end Phi44.Proofs.Ord24
