module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Phi44Eps.Proofs.Foundations.Reversible.Flow.EntropyCalculus
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounded tests for a gradient Markov semigroup

The contraction and continuity estimates below concern bounded real observables.

Background for the finite reversible diffusions (paper `paper/phi44eps.tex`, lines 5673, 6137). Ported from
the formalization of the four-dimensional model, `Phi44/Proofs/S1314/TorusRev`.
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace Filter Set
open scoped Gradient NNReal Topology

namespace Phi44Eps.Proofs.Reversible.Flow

variable {E : Type*}

section Tests

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The bounded `C¹` test functions with bounded gradient. -/
structure SemigroupC1b [CompleteSpace E] (f : E → ℝ) : Prop where
  contDiff : ContDiff ℝ 1 f
  bounded : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C
  grad_bounded : ∃ C : ℝ, ∀ x, ‖∇ f x‖ ≤ C

theorem semigroupC1b_const [CompleteSpace E] (c : ℝ) : SemigroupC1b (fun _ : E => c) :=
  ⟨contDiff_const, ⟨‖c‖, fun _ => le_rfl⟩, ⟨0, fun x => by simp only [gradient_fun_const, norm_zero, le_rfl]⟩⟩

end Tests

variable [MeasurableSpace E]

end Phi44Eps.Proofs.Reversible.Flow
