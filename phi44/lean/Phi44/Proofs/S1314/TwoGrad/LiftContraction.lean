module

public import Phi44.Statements.S12.ChainRule
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.TwoGrad.TransferNorms
import Phi44.Proofs.S1314.TwoGrad.OneStepConditional
import Phi44.Proofs.S1314.TwoGrad.ScalarNorm
import Phi44.Proofs.S1314.TwoGrad.BlockContraction
import Phi44.Proofs.S1314.TwoGrad.FieldPairing

/-!
# Gradient contraction under forward conditioning

The factor (ℓᵢ/ℓⱼ) in line 5313 comes from the weak chain
rule. The normalized block matrix and the conditional
expectation are both contractions.
-/

open Filter MeasureTheory Matrix
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Phi44.Proofs.TwoGrad

/-- Forward conditional expectation contracts the square norm of
a field with finitely many complex components. -/
public theorem condExpDownField_l2 (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g)
    (e d : ℕ) (he : e + d ≤ M + 1) {X : Type*} [Fintype X] :
    let C := depthChain b Q M mass g
    ∀ (u : TorusField (C.extSide (e + d)) → X → ℂ),
      (∀ i, MemLp (fun φ => u φ i) 2 (C.extLaw (e + d))) →
      let V φ i := C.condExpDown e d he (fun ψ => u ψ i) φ
      (∀ i, MemLp (fun φ => V φ i) 2 (C.extLaw e)) ∧
        (sqNormField (C.extLaw e) V).toReal ≤ (sqNormField (C.extLaw (e + d)) u).toReal := by
  intro C u hu V
  have h (i) := condExpDown_memLp hD hCons b Q M mass g hg e d he _ (hu i)
  have hV (i : X) : MemLp (fun φ => V φ i) 2 (C.extLaw e) := (h i).1
  refine ⟨hV, ?_⟩
  rw [field_norm_sum hV, field_norm_sum hu]
  exact Finset.sum_le_sum fun i _ => ENNReal.toReal_mono (scalar_sqNorm_ne_top (hu i)) (h i).2

/-- Conditioning a scalar test from level (j) to an earlier
level (i) reduces the gradient norm by at least the scale ratio. -/
public theorem forward_lift_gradient_sq_le (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (hLift : LiftGradient.Weak.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g) (hb : Odd b)
    (i d : ℕ) (he : i + 1 + d ≤ M + 1) :
    let C := depthChain b Q M mass g
    let μ := C.extLaw (i + 1)
    let ν := C.extLaw (i + 1 + d)
    ∀ (f : TorusField (C.extSide (i + 1 + d)) → ℂ)
      (G : TorusField (C.extSide (i + 1 + d)) → TorusSite (C.extSide (i + 1 + d)) → ℂ),
      IsWeakGrad ν f G →
      let V := C.condExpDown (i + 1) d he f
      let r := C.extEll (i + 1) / C.extEll (i + 1 + d)
      ∃ U, IsWeakGrad μ V U ∧ (sqNormField μ U).toReal ≤ r ^ 2 * (sqNormField ν G).toReal := by
  intro C μ ν f G hG V r
  let A := C.blockSum (i + 1) d he
  let G' φ y := C.condExpDown (i + 1) d he (fun ψ => G ψ y) φ
  have hG' := condExpDownField_l2 hD hCons b Q M mass g hg (i + 1) d he G hG.2.1
  have hA : ‖A‖ ≤ 1 := real_matrix_norm_le_one A (blockSum_gram_eq C hb i d he).le
  have hAt : ‖Aᵀ‖ ≤ 1 := by
    simpa only [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose] using hA
  let W φ x := ∑ y, (Aᵀ x y : ℂ) * G' φ y
  have hW := field_matrix_norm_le Aᵀ G' hG'.1 hAt
  have hu := hLift b Q M mass g hg (i + 1) d he f G hG
  refine ⟨fun φ x => (r : ℂ) * W φ x, hu, ?_⟩
  have hr : 0 ≤ r := by
    dsimp only [r]
    rw [show i + 1 + d = i + d + 1 by omega, ObservationChain.extEll, ObservationChain.extEll]
    have hpos : (0 : ℝ) < C.b := by exact_mod_cast C.b_pos
    positivity
  rw [sqNormField_const_mul _ W hW.1, ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_enorm,
    Complex.norm_real, Real.norm_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left ((by simpa only [one_pow, one_mul] using hW.2 :
    (sqNormField μ W).toReal ≤ (sqNormField μ G').toReal).trans hG'.2) (sq_nonneg r)

end Phi44.Proofs.TwoGrad
