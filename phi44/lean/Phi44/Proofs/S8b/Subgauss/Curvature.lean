module

public import Phi44.Proofs.S8b.Subgauss.Moments
public import Phi44.Proofs.S7b.Cond.Variance
public import Phi44.Defs.S7b.ConditionalLaw
import Phi44.Proofs.S7b.Shift.StepPotential
import Phi44.Proofs.S7.Convex.Laplacian
import Phi44.Proofs.S7b.Gibbs.Moments
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The terminal and conditional Hessian estimates in Lemma 8.19 (paper lines 2486 and 2496). -/

open MeasureTheory
open scoped Matrix ContDiff ENNReal

namespace Phi44.Proofs.Subgauss

private theorem hessian_entry {N : ℕ} [NeZero N] {H : TorusField N → ℝ}
    (hH : ContDiff ℝ 2 H) (z : TorusField N) (i j : TorusSite N) :
    sitePartial i (sitePartial j H) z = hessian H z i j := by
  rw [gibbs_secondPartial hH, hessian, Matrix.of_apply, derivEntry, iteratedFDeriv_two_apply]
  rfl

private theorem screened_form {N : ℕ} [NeZero N] {c t : ℝ} (hc : 0 ≤ c)
    {A : Matrix (TorusSite N) (TorusSite N) ℝ}
    (hA : FormLE (c • (-laplacian N + t • (1 : Matrix (TorusSite N) (TorusSite N) ℝ))) A)
    (v : TorusField N) :
    c * t * (∑ i, v i ^ 2) ≤ v ⬝ᵥ (A *ᵥ v) := by
  have hh := hA v
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, dotProduct_add, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    convex_laplacian_energy] at hh
  have hdiag : v ⬝ᵥ v = ∑ i, v i ^ 2 := by simp only [dotProduct, pow_two]
  rw [hdiag] at hh
  have hn : 0 ≤ ∑ k : Fin 4, ∑ x, (v (x + unitSite k) - v x) ^ 2 := by positivity
  nlinarith only [hh, mul_nonneg hc hn]

private theorem matrix_form_sum {I : Type*} [Fintype I] (v : I → ℝ) (A : Matrix I I ℝ) :
    v ⬝ᵥ (A *ᵥ v) = ∑ i, ∑ j, v i * A i j * v j := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

/-- The uniform scalar lower bound at the last level. -/
public theorem terminal_hessian {N : ℕ} [NeZero N] {H : TorusField N → ℝ}
    (hH : ContDiff ℝ 2 H) {c t a : ℝ} (hc : 0 < c) (ha : a ≤ c * t / 2)
    (h : ∀ z, FormLE
      (c • (-laplacian N + t • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) -
        a • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) (hessian H z)) :
    HessianGE (c * t / 2) H := by
  intro z v
  have hh := h z v
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec a, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul] at hh
  have hdiag : v ⬝ᵥ v = ∑ i, v i ^ 2 := by simp only [dotProduct, pow_two]
  rw [hdiag] at hh
  have hl := screened_form hc.le (A := c • (-laplacian N +
    t • (1 : Matrix (TorusSite N) (TorusSite N) ℝ))) (fun _ => le_rfl) v
  simp only [hessian_entry hH, ← matrix_form_sum]
  nlinarith only [hl, hh, mul_nonneg (sub_nonneg.mpr ha)
    (show 0 ≤ ∑ i, v i ^ 2 by positivity)]

/-- The block observation adds its Gram matrix to the Hessian. -/
public theorem conditional_hessian {b N : ℕ} [NeZero b] [NeZero N]
    {H : TorusField (b * N) → ℝ} (hH : ContDiff ℝ 2 H) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ z, FormLE (c • (-laplacian (b * N) +
      ((b : ℝ) ^ 2)⁻¹ • (1 : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ)))
      (hessian H z + (blockAvg b N)ᵀ * blockAvg b N))
    (p : TorusField N) : HessianGE (c * ((b : ℝ) ^ 2)⁻¹) (conditionalPotential b H p) := by
  intro z v
  have hh := screened_form hc (h z) v
  rw [matrix_form_sum] at hh
  simpa only [shift_conditional_secondPartial hH, hessian_entry hH, Matrix.add_apply] using hh

private theorem coordinate_mean_zero {X : Type} [Fintype X] {H : (X → ℝ) → ℝ}
    (hH : ∀ z, H (-z) = H z) (i : X) :
    (∫ z, z i ∂gibbsLaw H) = 0 := by
  rw [gibbsLaw, integral_tilted]
  let f (z : X → ℝ) := (Real.exp (-H z) / ∫ w, Real.exp (-H w)) • z i
  have hf (z : X → ℝ) : f (-z) = -f z := by
    simp only [f, hH, Pi.neg_apply, smul_neg]
  have hi := integral_neg_eq_self f (volume : Measure (X → ℝ))
  change (∫ z, f (-z)) = ∫ z, f z at hi
  simp_rw [hf, integral_neg] at hi
  change (∫ z, f z) = 0
  linarith only [hi]

/-- Exponential moments at the even, uniformly convex terminal energy. -/
public theorem terminal_exp (hBL : BrascampLieb.Stmt) (hSG : SubGaussian.ofTiltedVariance.Stmt)
    {X : Type} [Fintype X] [DecidableEq X] {H : (X → ℝ) → ℝ} {a : ℝ}
    (ha : 0 < a) (hH : ContDiff ℝ 2 H) (hh : HessianGE a H)
    (he : ∀ z, H (-z) = H z) (i : X) (t : ℝ) :
    Integrable (fun z => Real.exp (t * z i)) (gibbsLaw H) ∧
      (∫ z, Real.exp (t * z i) ∂gibbsLaw H) ≤ Real.exp (a⁻¹ * t ^ 2 / 2) := by
  obtain ⟨hd, _, hexp⟩ := gibbsLawExpMoments X H a ha hH hh
  have hscreen (z v : X → ℝ) :
      √(∑ y, v y ^ 4) ≤ a⁻¹ * ∑ i, v i * ∑ j, sitePartial i (sitePartial j H) z * v j := by
    have hsum : ∑ y, v y ^ 4 ≤ (∑ y, v y ^ 2) ^ 2 := by
      rw [pow_two, Finset.sum_mul]
      exact Finset.sum_le_sum fun y _ => by
        rw [show v y ^ 4 = v y ^ 2 * v y ^ 2 by ring]
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => sq_nonneg (v j))
          (Finset.mem_univ y)) (sq_nonneg _)
    have h := hh z v
    calc
      _ ≤ ∑ y, v y ^ 2 := (Real.sqrt_le_sqrt hsum).trans_eq
        (Real.sqrt_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      _ ≤ _ := by
        rw [inv_mul_eq_div, le_div_iff₀ ha, mul_comm]
        simpa only [Finset.mul_sum, mul_assoc] using h
  have h := cond_coordinate_exp hBL hSG ha (inv_pos.mpr ha) hH hh hd hexp hscreen i t
  simpa only [coordinate_mean_zero he i, sub_zero] using h

end Phi44.Proofs.Subgauss
