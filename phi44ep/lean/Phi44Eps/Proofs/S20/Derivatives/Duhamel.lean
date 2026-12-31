module

public import Phi44Eps.Proofs.S20.Tangent.Linear
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Two linear flows

Paper `paper/phi44eps.tex`, line 9247: "By the formula of variation of constants". `U₀` and `U₁` solve linear equations with the coefficients `M₀` and `M₁` from the time `s`. Their difference is an integral over the times `τ` of
`R(τ,t) (M₁(τ) - M₀(τ)) U₀(τ)`, where `R(τ,·)` solves the equation with the coefficient `M₁` from the time `τ` (`duhamel`).
-/

public section

open MeasureTheory Set
open scoped Matrix

namespace Phi44Eps.Proofs.CoarseDeriv

open LowerTangent

variable {X : Type} [Fintype X] [DecidableEq X] {M M₀ : ℝ → Matrix X X ℝ} {s a : ℝ} {U U₀ : ℝ → Matrix X X ℝ}

omit [DecidableEq X] in
/-- The derivative of the entries of a product. -/
private theorem hasDerivAt_mul {A B : ℝ → Matrix X X ℝ} {A' B' : Matrix X X ℝ} {t : ℝ} (hA : ∀ x y, HasDerivAt (fun t => A t x y) (A' x y) t) (hB : ∀ x y, HasDerivAt (fun t => B t x y) (B' x y) t) (x y : X) :
    HasDerivAt (fun t => (A t * B t) x y) ((A' * B t + A t * B') x y) t := by
  simp only [Matrix.mul_apply, Matrix.add_apply]
  refine (HasDerivAt.fun_sum fun z _ => (hA x z).mul (hB z y)).congr_deriv ?_
  rw [Finset.sum_add_distrib]

/-- The inverse of a flow. -/
private theorem exists_inverse (hM : ContinuousOn M (Ici s)) (hU : Solves M s a U) : ∃ V : ℝ → Matrix X X ℝ, ContinuousOn V (Ici s) ∧ V s = 1 ∧
    (∀ t, s < t → ∀ x y, HasDerivAt (fun t => V t x y) ((-(a • V t) - V t * M t) x y) t) ∧ ∀ t, s ≤ t → V t * U t = 1 := by
  have hM' : ContinuousOn (fun t => -(M t)ᵀ) (Ici s) := (continuous_id.matrix_transpose.comp_continuousOn hM).neg
  obtain ⟨W, hW⟩ := exists_solves hM' (-a)
  have hVd : ∀ t, s < t → ∀ x y, HasDerivAt (fun t => (W t)ᵀ x y) ((-(a • (W t)ᵀ) - (W t)ᵀ * M t) x y) t := fun t ht x y => by
    refine (hW.hasDerivAt hM' ht y x).congr_deriv ?_
    have e : (-a • W t + -(M t)ᵀ * W t) = (-(a • (W t)ᵀ) - (W t)ᵀ * M t)ᵀ := by
      rw [Matrix.transpose_sub, Matrix.transpose_neg, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose, neg_smul, Matrix.neg_mul, sub_eq_add_neg]
    rw [e, Matrix.transpose_apply]
  have hVc : ContinuousOn (fun t => (W t)ᵀ) (Ici s) := continuous_id.matrix_transpose.comp_continuousOn hW.continuousOn_matrix
  refine ⟨fun t => (W t)ᵀ, hVc, by simp [hW.start], hVd, fun t ht => ?_⟩
  ext x y
  have h1 : ContinuousOn (fun t => ((W t)ᵀ * U t) x y) (Icc s t) := (continuousOn_entry (hVc.mul hU.continuousOn_matrix) x y).mono Icc_subset_Ici_self
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht h1 (f' := fun _ => 0) (fun τ hτ => by
    refine (hasDerivAt_mul (hVd τ hτ.1) (hU.hasDerivAt hM hτ.1) x y).congr_deriv ?_
    have e : (-(a • (W τ)ᵀ) - (W τ)ᵀ * M τ) * U τ + (W τ)ᵀ * (a • U τ + M τ * U τ) = 0 := by
      rw [Matrix.sub_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      abel
    rw [e, Matrix.zero_apply]) intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at h2
  change ((W t)ᵀ * U t) x y = _
  rw [sub_eq_zero.1 h2.symm, hW.start, hU.start]
  simp

/-- **The formula of variation of constants** for two flows. -/
theorem duhamel (hM : ContinuousOn M (Ici s)) (hM₀ : ContinuousOn M₀ (Ici s)) (hU : Solves M s a U) (hU₀ : Solves M₀ s a U₀) :
    ∃ R : ℝ → ℝ → Matrix X X ℝ, (∀ τ, s ≤ τ → Solves M τ a (R τ)) ∧
      ∀ t, s ≤ t → ∀ (v : X → ℝ) (x : X), ((U t - U₀ t) *ᵥ v) x = ∫ τ in s..t, (R τ t *ᵥ ((M τ - M₀ τ) *ᵥ (U₀ τ *ᵥ v))) x := by
  obtain ⟨V, hVc, hVs, hVd, hVU⟩ := exists_inverse hM hU
  have hUV (t : ℝ) (ht : s ≤ t) : U t * V t = 1 := mul_eq_one_comm.1 (hVU t ht)
  refine ⟨fun τ t => U t * V τ, fun τ hτ => ?_, fun t ht v x => ?_⟩
  · have hc : ContinuousOn (fun t => U t * V τ) (Ici τ) := (hU.continuousOn_matrix.mono (Ici_subset_Ici.2 hτ)).mul continuousOn_const
    refine solves_of_hasDerivAt (hM.mono (Ici_subset_Ici.2 hτ)) (fun x y => continuousOn_entry hc x y) (hUV τ hτ) fun t ht x y => ?_
    refine (hasDerivAt_mul (hU.hasDerivAt hM (hτ.trans_lt ht)) (B := fun _ => V τ) (B' := 0) (fun _ _ => hasDerivAt_const _ _) x y).congr_deriv ?_
    rw [Matrix.mul_zero, add_zero, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc]
  -- the product `V U₀`
  have hF : ContinuousOn (fun τ => V τ * ((M τ - M₀ τ) * U₀ τ)) (Ici s) := hVc.mul ((hM.sub hM₀).mul hU₀.continuousOn_matrix)
  have h1 (x y : X) : (1 : Matrix X X ℝ) x y - (V t * U₀ t) x y = ∫ τ in s..t, (V τ * ((M τ - M₀ τ) * U₀ τ)) x y := by
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht (((continuousOn_entry (hVc.mul hU₀.continuousOn_matrix) x y).mono Icc_subset_Ici_self).neg)
      (f' := fun τ => (V τ * ((M τ - M₀ τ) * U₀ τ)) x y) (fun τ hτ => by
        refine (hasDerivAt_mul (hVd τ hτ.1) (hU₀.hasDerivAt hM₀ hτ.1) x y).neg.congr_deriv ?_
        rw [← Matrix.neg_apply]
        refine congrFun (congrFun ?_ x) y
        simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_assoc]
        abel)
      (by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le ht]
        exact (continuousOn_entry hF x y).mono Icc_subset_Ici_self)
    rw [h2]
    change _ = -(V t * U₀ t) x y - -(V s * U₀ s) x y
    rw [hVs, hU₀.start, Matrix.mul_one]
    ring
  have h3 : U t - U₀ t = U t * (1 - V t * U₀ t) := by rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hUV t ht, Matrix.one_mul]
  have hint (z y : X) : IntervalIntegrable (fun τ => (V τ * ((M τ - M₀ τ) * U₀ τ)) z y) volume s t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht]
    exact (continuousOn_entry hF z y).mono Icc_subset_Ici_self
  have h5 (τ : ℝ) : ((U t * V τ) *ᵥ ((M τ - M₀ τ) *ᵥ (U₀ τ *ᵥ v))) x = ∑ y, ∑ z, U t x z * v y * (V τ * ((M τ - M₀ τ) * U₀ τ)) z y := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ => by ring
  simp only [h5]
  have hint' (y : X) : IntervalIntegrable (fun τ => ∑ z, U t x z * v y * (V τ * ((M τ - M₀ τ) * U₀ τ)) z y) volume s t := by
    have h6 := IntervalIntegrable.sum Finset.univ fun z (_ : z ∈ Finset.univ) => (hint z y).const_mul (U t x z * v y)
    convert h6 using 1
    funext τ
    simp only [Finset.sum_apply]
  rw [intervalIntegral.integral_finsetSum fun y _ => hint' y, h3, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [intervalIntegral.integral_finsetSum fun z _ => (hint z y).const_mul _, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [intervalIntegral.integral_const_mul, ← h1 z y, Matrix.sub_apply]
  ring

end Phi44Eps.Proofs.CoarseDeriv
