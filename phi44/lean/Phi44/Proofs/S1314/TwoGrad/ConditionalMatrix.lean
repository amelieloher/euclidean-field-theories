module

public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Defs.S12.Setup
import Phi44.Proofs.S1314.TwoGrad.Posterior
import Phi44.Proofs.S1314.TwoGrad.OneStepConditional
import Phi44.Proofs.S1314.TwoGrad.TransferNorms

/-!
# Deterministic matrices commute with conditioning

The first term at line 5311 takes the matrix product of the
two normalized block sums outside the conditional expectation.
-/

open Filter MeasureTheory Matrix
open scoped ENNReal Matrix Matrix.Norms.L2Operator

namespace Phi44.Proofs.TwoGrad

/-- The conditional expectation of a finite matrix sum is the
matrix sum of the conditional expectations. -/
public theorem backward_matrix_ae (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g)
    (e d : ℕ) (he : e + d ≤ M + 1) {X Y : Type*} [Fintype X] :
    let C := depthChain b Q M mass g
    ∀ (A : Matrix Y X ℝ) (u : TorusField (C.extSide e) → X → ℂ),
      (∀ x, MemLp (fun φ => u φ x) 2 (C.extLaw e)) →
      ∀ y, (fun φ => C.condExpUp e d he (fun ψ => ∑ x, (A y x : ℂ) * u ψ x) φ) =ᵐ[C.extLaw (e + d)]
        fun φ => ∑ x, (A y x : ℂ) * C.condExpUp e d he (fun ψ => u ψ x) φ := by
  intro C A u hu y
  let v (ψ : TorusField (C.extSide e)) := ∑ x, (A y x : ℂ) * u ψ x
  have hv : MemLp v 2 (C.extLaw e) := memLp_finsetSum _ fun x _ => (hu x).const_mul _
  have hU := ae_all_iff.mpr (fun x => condExpUp_ae_posterior hD hCons b Q M mass g hg e d he _ (hu x))
  have hV := condExpUp_ae_posterior hD hCons b Q M mass g hg e d he v hv
  filter_upwards [hU, hV] with φ hφ hV
  change C.condExpUp e d he v φ = _
  rw [hV.2]
  have := (backwardLaw_marginal hD hCons b Q M mass g hg e d he).2.1 φ
  have h (x : X) : Integrable (fun ψ => u ψ x) (C.stepLawUp e d he φ) :=
    ((hφ x).1.integrable (by norm_num))
  rw [show (fun ψ => v ψ) = (fun ψ => ∑ x, (A y x : ℂ) * u ψ x) from rfl,
    integral_finsetSum _ (fun x _ => (h x).const_mul _)]
  exact Finset.sum_congr rfl fun x _ => (integral_const_mul _ _).trans
    (congrArg ((A y x : ℂ) * ·) (hφ x).2.symm)

/-- In an (L²) field a matrix applied at every field value
obeys its finite spatial operator norm. -/
public theorem backward_matrix_norm_le (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g)
    (e d : ℕ) (he : e + d ≤ M + 1) {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] :
    let C := depthChain b Q M mass g
    ∀ (A : Matrix Y X ℝ) (u : TorusField (C.extSide e) → X → ℂ),
      (∀ x, MemLp (fun φ => u φ x) 2 (C.extLaw e)) →
      ∀ {a : ℝ}, ‖A‖ ≤ a →
      (sqNormField (C.extLaw (e + d)) (C.condExpUpField e d he
        (fun ψ y => ∑ x, (A y x : ℂ) * u ψ x))).toReal ≤
          a ^ 2 * (sqNormField (C.extLaw e) u).toReal := by
  intro C A u hu a ha
  obtain ⟨hAu, hAuN⟩ := field_matrix_norm_le A u hu ha
  exact (condExpUpField_l2 hD hCons b Q M mass g hg e d he _ hAu).2.trans hAuN

end Phi44.Proofs.TwoGrad
