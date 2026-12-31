module

public import Phi44.Statements.Foundations.S1011.GaussianChain
public import Phi44.Statements.Foundations.S7.ReferenceChain
public import Phi44.Statements.Foundations.S7.ReferenceInvertible
public import Phi44.Statements.Foundations.Fnd.Gaussian
import Phi44.Proofs.Foundations.Fnd.ConvexGaussian.Covariance
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Ring

/-!
# The scheduled Gaussian chain

The step of the reference chain is the quadratic case of `e.Rmap` (paper lines
284–285, 402 and 1659). The resulting energies give the example of a chain on
line 3439.
-/

open Matrix MeasureTheory
open scoped Matrix

namespace Phi44.Proofs

private theorem centered_hasGibbsDensity (h : GibbsLaw.quadratic.Stmt)
    {X : Type} [Fintype X] [DecidableEq X] (A : Matrix X X ℝ) (hA : A.PosDef) :
    HasGibbsDensity (fun x => 1 / 2 * (x ⬝ᵥ (A *ᵥ x))) := by
  simpa only [zero_dotProduct, sub_zero] using (h X A 0 hA).1

private theorem referenceEnergy_transport {b N N' : ℕ} [NeZero b] [NeZero N] [NeZero N']
    (e : N = N') (i : ℕ) (ν t : ℝ) :
    transportEnergy e (fun x => 1 / 2 * (x ⬝ᵥ ((refCov b i N ν t)⁻¹ *ᵥ x))) =
      fun x => 1 / 2 * (x ⬝ᵥ ((refCov b i N' ν t)⁻¹ *ᵥ x)) := by
  subst N'
  rfl

private theorem gaussian_stepDomain (h : GibbsLaw.quadratic.Stmt)
    {b N : ℕ} [NeZero b] [NeZero N] (C : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ)
    (hC : C.PosDef) :
    StepDomain b N (fun x => 1 / 2 * (x ⬝ᵥ (C⁻¹ *ᵥ x))) := by
  intro y
  have hd := (centered_hasGibbsDensity h C⁻¹ hC.inv).1
  refine hd.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · unfold stepKernel dotProduct mulVec
    exact (show Continuous _ by fun_prop).aestronglyMeasurable
  · rw [stepKernel, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    exact sub_le_self _ (mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => sq_nonneg _))

private theorem gaussian_complete_square {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (C : Matrix X X ℝ) (T : Matrix Y X ℝ) (hC : C.PosDef)
    (x : X → ℝ) (y : Y → ℝ) :
    let A := C⁻¹ + Tᵀ * T
    let B := T * C * Tᵀ + 1
    let z := A⁻¹ *ᵥ (Tᵀ *ᵥ y)
    1 / 2 * (x ⬝ᵥ (C⁻¹ *ᵥ x)) + 1 / 2 * (∑ j, ((T *ᵥ x) j - y j) ^ 2) =
      1 / 2 * ((x - z) ⬝ᵥ (A *ᵥ (x - z))) + 1 / 2 * (y ⬝ᵥ (B⁻¹ *ᵥ y)) := by
  intro A B z
  obtain ⟨hA, hB, _, hJ⟩ := gaussianObservationCovariance X Y C T hC
  change A.PosDef at hA
  change B.PosDef at hB
  change A⁻¹ * Tᵀ = C * Tᵀ * B⁻¹ at hJ
  have hz : A *ᵥ z = Tᵀ *ᵥ y := by
    change A *ᵥ (A⁻¹ *ᵥ (Tᵀ *ᵥ y)) = _
    rw [mulVec_mulVec, mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hA.isUnit), one_mulVec]
  have hSchur : 1 - T * (A⁻¹ * Tᵀ) = B⁻¹ := by
    rw [hJ, ← Matrix.mul_assoc]
    apply sub_eq_iff_eq_add.mpr
    rw [add_comm B⁻¹]
    calc
      1 = B * B⁻¹ := (mul_nonsing_inv B ((isUnit_iff_isUnit_det B).mp hB.isUnit)).symm
      _ = T * (C * Tᵀ) * B⁻¹ + B⁻¹ := by
        simp only [B, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
  have hremainder : y ⬝ᵥ (B⁻¹ *ᵥ y) = y ⬝ᵥ y - z ⬝ᵥ (Tᵀ *ᵥ y) := by
    rw [← hSchur, sub_mulVec, one_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec,
      ← dotProduct_transpose_mulVec T z y]
  have hsym : z ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (A *ᵥ z) := by
    simpa using hA.isHermitian.star_dotProduct_mulVec_comm z x
  have hquad : x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (C⁻¹ *ᵥ x) + (T *ᵥ x) ⬝ᵥ (T *ᵥ x) := by
    dsimp only [A]
    rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, dotProduct_transpose_mulVec]
  have hnorm : (∑ j, ((T *ᵥ x) j - y j) ^ 2) = (T *ᵥ x - y) ⬝ᵥ (T *ᵥ x - y) := by
    simp only [dotProduct, Pi.sub_apply, pow_two]
  rw [hnorm, hremainder]
  simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, hsym, hz, hquad,
    dotProduct_transpose_mulVec T x y, dotProduct_comm (T *ᵥ x) y]
  ring

private theorem gaussian_rgStep (h : GibbsLaw.quadratic.Stmt)
    {b N : ℕ} [NeZero b] [NeZero N] (C : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ)
    (hC : C.PosDef) :
    let T := blockAvg b N
    let B := T * C * Tᵀ + 1
    let H := fun x => 1 / 2 * (x ⬝ᵥ (C⁻¹ *ᵥ x))
    ∃ c : ℝ, ∀ y : TorusField N, 1 / 2 * (y ⬝ᵥ (B⁻¹ *ᵥ y)) = rgStep b N H y + c := by
  intro T B H
  let A := C⁻¹ + Tᵀ * T
  let f : TorusField (b * N) → ℝ := fun x => Real.exp (-(1 / 2 * (x ⬝ᵥ (A *ᵥ x))))
  let Z := ∫ x, f x
  have hA : A.PosDef := (gaussianObservationCovariance _ _ C T hC).1
  have hZ : 0 < Z := (centered_hasGibbsDensity h A hA).2
  refine ⟨Real.log Z, fun y => ?_⟩
  let q := 1 / 2 * (y ⬝ᵥ (B⁻¹ *ᵥ y))
  let z := A⁻¹ *ᵥ (Tᵀ *ᵥ y)
  have hk (x : TorusField (b * N)) : stepKernel b N H y x = Real.exp (-q) * f (x - z) := by
    have hs := gaussian_complete_square C T hC x y
    change H x + 1 / 2 * (∑ j, ((T *ᵥ x) j - y j) ^ 2) =
      1 / 2 * ((x - z) ⬝ᵥ (A *ᵥ (x - z))) + q at hs
    unfold stepKernel
    change Real.exp (-H x - 1 / 2 * (∑ j, ((T *ᵥ x) j - y j) ^ 2)) = _
    rw [sub_eq_add_neg, ← neg_add, hs, neg_add, Real.exp_add, mul_comm]
  have hint : (∫ x, f (x - z)) = Z := by
    simpa only [Z, sub_eq_add_neg] using (integral_add_right_eq_self f (-z))
  change q = _
  rw [rgStep_eq_neg_log_integral_stepKernel b N H (gaussian_stepDomain h C hC),
    show stepKernel b N H y = _ from funext hk, integral_const_mul, hint,
    Real.log_mul (Real.exp_ne_zero _) hZ.ne', Real.log_exp]
  ring

/-- The reference energies form a chain on every interval of levels in the depth. -/
public theorem gaussianChainIsChain_of (h1 : ReferenceMatrices.posDef.Stmt)
    (h2 : ReferenceChain.Stmt) (h3 : GibbsLaw.quadratic.Stmt) :
    GaussianChainIsChain.Stmt := by
  intro b _ hb Q _ M k n hkn hn ν θ hν hθ
  have hb' : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)
  have ht (i : ℕ) : 0 < schedAt b M θ i := mul_pos hθ (zpow_pos hb' _)
  have htSucc (i : ℕ) : schedAt b M θ (i + 1) = (b : ℝ) ^ 2 * schedAt b M θ i := by
    unfold schedAt
    rw [show 2 * (((i + 1 : ℕ) : ℤ) - M) = 2 * ((i : ℤ) - M) + 2 by
      rw [Nat.cast_add, Nat.cast_one]; ring,
      zpow_add₀ hb'.ne', zpow_two, pow_two]
    ring
  refine ⟨hkn, hn, ?_, ?_, ?_⟩
  · intro i _ _
    exact centered_hasGibbsDensity h3 _ (((h1 _).2 b i ν _ hν (ht i)).2.inv)
  · intro i _ hi
    rw [toStep, referenceEnergy_transport]
    exact gaussian_stepDomain h3 _ ((h1 _).2 b i ν _ hν (ht i)).2
  · intro i _ hi
    rw [toStep, referenceEnergy_transport, htSucc i, (h2 b hb _ i ν _ hν (ht i)).1]
    exact gaussian_rgStep h3 _ ((h1 _).2 b i ν _ hν (ht i)).2

end Phi44.Proofs
