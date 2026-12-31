module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import YMFlow.Paper.Defs.Formal
public import YMFlow.Paper.Defs.S11Crit
public import YMFlow.Lib.Laplace.RQ17

/-!
# YMFlow.Lib.Critical.XN1

Library subject `Critical`:

- `critHessT_posDef` (from `YMFlow.M2.Proofs.FixedField.P1.critHessT_posDef`, `M2/Proofs/FixedField/P1/THess.lean`): the
  second derivative `critHessT` at a point where `A ↦ Φ(exp(A)U, V)` is `C²` and the Hessian bound `HessGeT` holds is
  positive definite.
-/

public section

noncomputable section

open Matrix

namespace YMFlow.Lib.Critical

open YMFlow YMFlow.M2

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- The second derivative at a point where `A ↦ Φ(exp(A)U, V)` is `C²` and the Hessian bound holds is
positive definite. -/
theorem critHessT_posDef (K : Construction N ε) (W0 : LocalAction N c Cj) {Lc Lf : ℕ+}
    (V : Field (Torus Lc) (SU N)) (U : Field (Torus Lf) (SU N))
    (hC2 : ContDiffAt ℝ 2 (fun A => torusPhi K W0 (expMul A U) V) 0) {cH : ℝ} (hcH : 0 < cH)
    (hH : HessGeT (critHessT K W0 V U) cH) : (critHessT K W0 V U).PosDef := by
  have hs := hC2.isSymmSndFDerivAt (by simp)
  have hherm : (critHessT K W0 V U).IsHermitian := by
    ext p p'
    simp only [conjTranspose_apply, star_trivial]
    show dirDeriv _ 0 ![p'.1.1, p.1.1] ![lieBasis N p'.1.2, lieBasis N p.1.2] =
      dirDeriv _ 0 ![p.1.1, p'.1.1] ![lieBasis N p.1.2, lieBasis N p'.1.2]
    rw [YMFlow.Lib.Laplace.dirDeriv_two _ _ hC2, YMFlow.Lib.Laplace.dirDeriv_two _ _ hC2]
    exact hs _ _
  refine PosDef.of_dotProduct_mulVec_pos hherm fun x hx => ?_
  have h1 := hH x
  have h2 : 0 < ∑ p, x p ^ 2 := by
    obtain ⟨p, hp⟩ := Function.ne_iff.1 hx
    exact lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hp)))
      (Finset.single_le_sum (f := fun p => x p ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ p))
  have h3 : star x ⬝ᵥ (critHessT K W0 V U *ᵥ x) = ∑ p, ∑ p', x p * critHessT K W0 V U p p' * x p' := by
    simp only [star_trivial, dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_
    ring
  rw [h3]
  nlinarith

end YMFlow.Lib.Critical
