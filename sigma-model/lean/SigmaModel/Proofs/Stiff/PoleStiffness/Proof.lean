module

public import SigmaModel.Statements.Stiff.ScaledParts
import SigmaModel.Proofs.Stiff.RegularMapDecay.Covariance
import SigmaModel.Proofs.Compact.Quartic.Geometry
import Mathlib.Analysis.Matrix.Order

/-!
# PoleStiffness

`PoleStiffness.proof` (P2:L2708, L2724). The quadratic form at the pole acts on every component
by the fine precision `K + QᵀQ`. That matrix is symmetric and coercive, so it is positive
definite and its inverse is the covariance. The absolute row sums of the covariance are bounded
uniformly in the volume, since the inverse decays on the scale `L`
(`RegularMapDecay.inverse_decay`, a Combes–Thomas bound).
-/

public section

namespace SigmaModel

open SigmaModel.Compact SigmaModel.Stiff
open scoped Matrix Kronecker

namespace PoleStiffness

/-- The matrix which acts on every component by `A`. -/
private theorem componentwise_eq_kronecker {X : Type*} (d : ℕ) (A : Matrix X X ℝ) :
    (fun x y : X × Fin d => if x.2 = y.2 then A x.1 y.1 else 0) =
      (A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  ext x y
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]

/-- An absolute row sum of the matrix which acts on every component by `C` is a row sum of `C`. -/
private theorem sum_abs_componentwise {X : Type*} [Fintype X] (d : ℕ) (C : Matrix X X ℝ)
    (i : X × Fin d) :
    ∑ k : X × Fin d, |if i.2 = k.2 then C i.1 k.1 else 0| = ∑ y, |C i.1 y| := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single i.2]
  · rw [ite_eq_left rfl]
  · intro j _ hj
    rw [ite_eq_right hj.symm, abs_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Uniform row sums of the inverse of a coercive precision on a square torus. -/
private theorem inverse_row_sum {c B a ℓ : ℝ} (hc : 0 < c) (hB : 0 ≤ B) (ha : 0 < a)
    (hℓ : 0 < ℓ) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∀ (R : ℕ) [NeZero R] (A : Matrix (Site R R) (Site R R) ℝ),
      A.transpose = A → (∀ f : Site R R → ℝ, c / ℓ ^ 2 * ∑ x, f x ^ 2 ≤ quadratic A f) →
      (∀ x, ∑ y, |A x y| * (siteDist x y : ℝ) ^ 2 * Real.exp (a * siteDist x y / ℓ) ≤ B) →
      ∀ x, ∑ y, |A⁻¹ x y| ≤ Λ := by
  have hrate : 0 < RegularMapDecay.covarianceRate c B a / ℓ :=
    div_pos (RegularMapDecay.covarianceRate_pos hc hB ha) hℓ
  obtain ⟨M, hM, hmass⟩ := CompactQuartic.exp_mass hrate
  have hK : 0 < 2 * ℓ ^ 2 / c := div_pos (mul_pos two_pos (pow_pos hℓ 2)) hc
  refine ⟨2 * ℓ ^ 2 / c * M, mul_pos hK hM, fun R _ A hsym hco hrow x => ?_⟩
  refine le_trans (Finset.sum_le_sum fun y _ => ?_)
    ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left (hmass R x) hK.le))
  refine (RegularMapDecay.inverse_decay A hc hB ha hℓ hsym hco hrow x y).trans_eq ?_
  congr 2
  ring

end PoleStiffness

/-- P2:L2708, L2724. The quadratic form in all components is positive, its inverse is the
covariance, and the absolute row sums of the covariance are bounded uniformly in the volume. -/
theorem PoleStiffness.proof : PoleStiffness.Stmt := by
  intro d c B a hc hB ha L hL
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  obtain ⟨Λ, hΛ, hsum⟩ := PoleStiffness.inverse_row_sum hc hB.le ha hL0
  refine ⟨Λ, hΛ, fun g hgL _ D hprec => ?_⟩
  obtain ⟨hsym, hco, hrow, -⟩ := hprec
  rw [hgL] at hco hrow
  have hpd : (g.A D.φ D.incoming.K).PosDef :=
    RegularMapDecay.posDef_of_coercive _ (div_pos hc (pow_pos hL0 2)) hsym hco
  have hstiff : D.stiffness =
      (g.A D.φ D.incoming.K ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) :=
    PoleStiffness.componentwise_eq_kronecker d _
  have hcov : D.covariance =
      ((g.A D.φ D.incoming.K)⁻¹ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) :=
    PoleStiffness.componentwise_eq_kronecker d _
  refine ⟨hstiff ▸ hpd.kronecker Matrix.PosDef.one, ?_, fun i => ?_⟩
  · refine Matrix.inv_eq_right_inv ?_
    rw [hstiff, hcov, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit),
      Matrix.one_kronecker_one]
  · refine (PoleStiffness.sum_abs_componentwise d (g.C D.φ D.incoming.K) i).trans_le ?_
    exact hsum g.fine (g.A D.φ D.incoming.K) hsym hco hrow i.1

end SigmaModel
