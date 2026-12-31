module

public import Phi44.Statements.Foundations.Fnd.Convex
public import Phi44.Defs.S7b.ModeShift
import Phi44.Proofs.S7b.Adm.Calculus
import Phi44.Proofs.S7.Coercive.Forms
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Existence and uniqueness of the mode

The uniform part of (S1) gives the minimizer at paper lines 1405 and 1412.
-/

open Matrix
open scoped Matrix ContDiff

namespace Phi44.Proofs

private theorem adm_square_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (a : ℝ) (x : E) (v : Fin 2 → E) :
    iteratedFDeriv ℝ 2 (fun z => 1 / 2 * (L z - a) ^ 2) x v = L (v 0) * L (v 1) := by
  let G (z : E) := 1 / 2 * (L z - a) ^ 2
  have hD (z : E) : HasFDerivAt G ((L z - a) • L) z := by
    have h := (((L.hasFDerivAt (x := z)).sub_const a).pow 2).const_mul (1 / 2 : ℝ)
    convert h using 1
    ext w
    simp only [_root_.smul_apply, smul_eq_mul]
    ring
  have hL : ContDiff ℝ 2 (fun z => L z - a) := L.contDiff.sub contDiff_const
  have hs : ContDiff ℝ 2 G := (hL.pow 2).const_smul (1 / 2 : ℝ)
  have hd := (hs.differentiable_iteratedFDeriv (m := 1) (by norm_num)) x
  rw [hd.iteratedFDeriv_succ_apply_left']
  simp only [iteratedFDeriv_one_apply, Fin.tail_def]
  change fderiv ℝ (fun z => fderiv ℝ G z (v 1)) x (v 0) = _
  simp_rw [(hD _).fderiv, _root_.smul_apply, smul_eq_mul]
  rw [(((L.hasFDerivAt (x := x)).sub_const a).mul_const (L (v 1))).fderiv]
  simp [mul_comm]

private theorem adm_potential_hessian {b N : ℕ} [NeZero b] [NeZero N]
    {H : TorusField (b * N) → ℝ} (hH : ContDiff ℝ ∞ H) (p : TorusField N) :
    ContDiff ℝ ∞ (conditionalPotential b H p) ∧
      ∀ x, hessian (conditionalPotential b H p) x = hessian H x + (blockAvg b N)ᵀ * blockAvg b N := by
  let T := blockAvg b N
  let L (y : TorusSite N) : TorusField (b * N) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj y).comp T.mulVecLin.toContinuousLinearMap
  have hL (y : TorusSite N) (z : TorusField (b * N)) : L y z = (T *ᵥ z) y := rfl
  let Q (y : TorusSite N) (z : TorusField (b * N)) := 1 / 2 * (L y z - p y) ^ 2
  have hQ (y : TorusSite N) : ContDiff ℝ ∞ (Q y) := by
    have hl : ContDiff ℝ ∞ (fun z => L y z - p y) := (L y).contDiff.sub contDiff_const
    exact (hl.pow 2).const_smul (1 / 2 : ℝ)
  have hP : conditionalPotential b H p = fun z => H z + ∑ y, Q y z := by
    funext z
    simp only [conditionalPotential, Finset.mul_sum, Q, hL, T]
  rw [hP]
  have hsum : ContDiff ℝ ∞ (fun z => ∑ y, Q y z) := ContDiff.sum fun y _ => hQ y
  have htwo : (2 : WithTop ℕ∞) ≤ ∞ := by simp
  refine ⟨hH.add hsum, fun x => ?_⟩
  ext i j
  simp only [hessian, Matrix.of_apply, derivEntry, Matrix.add_apply]
  rw [fun_iteratedFDeriv_add_apply (hH.of_le htwo).contDiffAt (hsum.of_le htwo).contDiffAt,
    _root_.add_apply,
    iteratedFDeriv_fun_sum_apply (fun y _ => ((hQ y).of_le htwo).contDiffAt),
    _root_.sum_apply]
  congr 1
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  change iteratedFDeriv ℝ 2 (fun z => 1 / 2 * (L y z - p y) ^ 2) x _ = _
  rw [adm_square_jet]
  simp only [hL, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply, Matrix.transpose_apply, T]

public theorem adm_mode_exists (hmin : UniformlyConvex.minimizer.Stmt)
    {b N : ℕ} [NeZero b] [NeZero N] {H : TorusField (b * N) → ℝ}
    (hH : ContDiff ℝ ∞ H) {c : ℝ} (hc : 0 < c)
    (h : ∀ x, FormLE
      (c • (-laplacian (b * N) + ((b : ℝ) ^ 2)⁻¹ • (1 : Matrix (TorusSite (b * N)) _ ℝ)))
      (hessian H x + (blockAvg b N)ᵀ * blockAvg b N)) (p : TorusField N) :
    ∃! q, IsMode b H p q := by
  have hb : (0 : ℝ) < b := by exact_mod_cast NeZero.pos b
  obtain ⟨hs, hess⟩ := adm_potential_hessian hH p
  have hge : HessianGE (c * ((b : ℝ) ^ 2)⁻¹) (conditionalPotential b H p) := by
    apply (adm_hessian_ge_iff hs _).mpr
    intro x f
    rw [hess, Matrix.add_mulVec, dotProduct_add]
    have hform := h x f
    have hprod : f ⬝ᵥ f = ∑ i, f i ^ 2 := by simp only [dotProduct, pow_two]
    simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_smul,
      dotProduct_add, smul_eq_mul, hprod] at hform
    calc
      _ = c * (((b : ℝ) ^ 2)⁻¹ * ∑ i, f i ^ 2) := mul_assoc _ _ _
      _ ≤ _ := (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (coercive_laplacian_nonneg f)) hc.le).trans hform
  exact (hmin _ (conditionalPotential b H p) _ (by positivity) (hs.of_le (by simp)) hge).1

end Phi44.Proofs
