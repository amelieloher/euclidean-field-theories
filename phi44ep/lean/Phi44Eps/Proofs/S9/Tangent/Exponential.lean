module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exponentials of matrices with nonnegative entries, and of convolutions

Paper `paper/phi44eps.tex`, lines 3007 and 3018–3024. For a matrix `A` with nonnegative entries and a weight `v ≥ 0` with `∑ₓ v(x) A(x,y) ≤ s v(y)` one has `∑ₓ v(x) e^A(x,y) ≤ e^s v(y)`, with
equality if there is equality for `A` (`sum_mul_exp_le`, `sum_mul_exp_eq`). The exponential of a convolution is a convolution. Convolutions commute, so `t ↦ exp(∫₀ᵗ M(s) ds)` solves the linear
equation `E' = M E` (`exp_integral_eq`).
-/

public section

open MeasureTheory Set
open scoped Matrix Nat

namespace Phi44Eps.Proofs.SourceTangent

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The exponential series, entry by entry. -/
theorem hasSum_exp_apply (A : Matrix X X ℝ) (x y : X) : HasSum (fun n : ℕ => (n ! : ℝ)⁻¹ * (A ^ n) x y) (NormedSpace.exp A x y) := by
  let _ : NormedRing (Matrix X X ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix X X ℝ) := Matrix.linftyOpNormedAlgebra
  exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).mapL (Matrix.entryLinearMap ℝ ℝ x y).toContinuousLinearMap

private theorem pow_nonneg' {A : Matrix X X ℝ} (hA : ∀ x y, 0 ≤ A x y) (n : ℕ) (x y : X) : 0 ≤ (A ^ n) x y := by
  induction n generalizing x y with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (ih x z) (hA z y)

theorem exp_apply_nonneg {A : Matrix X X ℝ} (hA : ∀ x y, 0 ≤ A x y) (x y : X) : 0 ≤ NormedSpace.exp A x y :=
  (hasSum_exp_apply A x y).nonneg fun n => mul_nonneg (by positivity) (pow_nonneg' hA n x y)

private theorem hasSum_sum_mul_exp (A : Matrix X X ℝ) (v : X → ℝ) (y : X) :
    HasSum (fun n : ℕ => (n ! : ℝ)⁻¹ * ∑ x, v x * (A ^ n) x y) (∑ x, v x * NormedSpace.exp A x y) := by
  refine (hasSum_sum fun x (_ : x ∈ Finset.univ) => (hasSum_exp_apply A x y).mul_left (v x)).congr_fun fun n => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

private theorem hasSum_real_exp (s a : ℝ) : HasSum (fun n : ℕ => (n ! : ℝ)⁻¹ * (s ^ n * a)) (Real.exp s * a) := by
  have h : HasSum (fun k : ℕ => s ^ k / k !) (Real.exp s) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp s
  exact (h.mul_right a).congr_fun fun n => by ring

private theorem sum_mul_pow_succ (A : Matrix X X ℝ) (v : X → ℝ) (n : ℕ) (y : X) : ∑ x, v x * (A ^ (n + 1)) x y = ∑ z, (∑ x, v x * (A ^ n) x z) * A z y := by
  simp only [pow_succ, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem sum_mul_exp_eq {A : Matrix X X ℝ} {v : X → ℝ} {s : ℝ} (h : ∀ y, ∑ x, v x * A x y = s * v y) (y : X) :
    ∑ x, v x * NormedSpace.exp A x y = Real.exp s * v y := by
  have hn (n : ℕ) : ∀ y, ∑ x, v x * (A ^ n) x y = s ^ n * v y := by
    induction n with
    | zero => intro y; simp [Matrix.one_apply]
    | succ n ih =>
      intro y
      rw [sum_mul_pow_succ]
      simp only [ih, mul_assoc]
      rw [← Finset.mul_sum, h, pow_succ, mul_assoc]
  refine (hasSum_sum_mul_exp A v y).unique ((hasSum_real_exp s (v y)).congr_fun fun n => ?_)
  rw [hn]

theorem sum_mul_exp_le {A : Matrix X X ℝ} (hA : ∀ x y, 0 ≤ A x y) {v : X → ℝ} {s : ℝ} (hs : 0 ≤ s) (h : ∀ y, ∑ x, v x * A x y ≤ s * v y) (y : X) :
    ∑ x, v x * NormedSpace.exp A x y ≤ Real.exp s * v y := by
  have hn (n : ℕ) : ∀ y, ∑ x, v x * (A ^ n) x y ≤ s ^ n * v y := by
    induction n with
    | zero => intro y; simp [Matrix.one_apply]
    | succ n ih =>
      intro y
      rw [sum_mul_pow_succ]
      calc _ ≤ ∑ z, s ^ n * v z * A z y := Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (ih z) (hA z y)
        _ = s ^ n * ∑ z, v z * A z y := by simp only [Finset.mul_sum, mul_assoc]
        _ ≤ s ^ n * (s * v y) := mul_le_mul_of_nonneg_left (h y) (pow_nonneg hs n)
        _ = _ := by rw [pow_succ, mul_assoc]
  exact hasSum_le (fun n => mul_le_mul_of_nonneg_left (hn n y) (by positivity)) (hasSum_sum_mul_exp A v y) (hasSum_real_exp s (v y))

section Convolution

variable [AddCommGroup X]

/-- The exponential of a convolution is a convolution. -/
theorem exp_translate {A : Matrix X X ℝ} (hA : ∀ a x y, A (x + a) (y + a) = A x y) (a x y : X) : NormedSpace.exp A (x + a) (y + a) = NormedSpace.exp A x y := by
  have hn (n : ℕ) : ∀ x y, (A ^ n) (x + a) (y + a) = (A ^ n) x y := by
    induction n with
    | zero => intro x y; simp [Matrix.one_apply]
    | succ n ih =>
      intro x y
      rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (Equiv.addRight a)]
      exact Finset.sum_congr rfl fun z _ => by rw [Equiv.coe_addRight, ih, hA]
  exact (hasSum_exp_apply A (x + a) (y + a)).unique ((hasSum_exp_apply A x y).congr_fun fun n => by rw [hn])

omit [DecidableEq X] in
/-- Convolutions commute. -/
theorem commute_of_translate {A B : Matrix X X ℝ} (hA : ∀ a x y, A (x + a) (y + a) = A x y) (hB : ∀ a x y, B (x + a) (y + a) = B x y) : Commute A B := by
  ext x y
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (Equiv.subLeft (x + y))]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h1 : A x (x + y - z) = A z y := by
    rw [← hA (z - x) x (x + y - z)]
    congr 1 <;> abel
  have h2 : B (x + y - z) y = B x z := by
    rw [← hB (z - y) _ y]
    congr 1 <;> abel
  rw [Equiv.subLeft_apply, h1, h2, mul_comm]

/-- **The exponential of an integral of convolutions** solves the linear equation. -/
theorem exp_integral_eq {M : ℝ → Matrix X X ℝ} (hM : Continuous M) (hT : ∀ t a x y, M t (x + a) (y + a) = M t x y) :
    (Continuous fun t : ℝ => NormedSpace.exp (Matrix.of fun x y => ∫ s in (0 : ℝ)..t, M s x y)) ∧
    ∀ t x y, NormedSpace.exp (Matrix.of fun x y => ∫ s in (0 : ℝ)..t, M s x y) x y =
      (1 : Matrix X X ℝ) x y + ∫ r in (0 : ℝ)..t, (M r * NormedSpace.exp (Matrix.of fun x y => ∫ s in (0 : ℝ)..r, M s x y)) x y := by
  let _ : NormedRing (Matrix X X ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix X X ℝ) := Matrix.linftyOpNormedAlgebra
  set B : ℝ → Matrix X X ℝ := fun t => Matrix.of fun x y => ∫ s in (0 : ℝ)..t, M s x y with hB
  have hc (x y : X) : Continuous fun t => M t x y := hM.matrix_elem x y
  have hBT (t : ℝ) (a x y : X) : B t (x + a) (y + a) = B t x y := by simp only [hB, Matrix.of_apply, hT]
  have hBd (t : ℝ) : HasDerivAt B (M t) t :=
    hasDerivAt_pi.2 fun x => hasDerivAt_pi.2 fun y => intervalIntegral.integral_hasDerivAt_right ((hc x y).intervalIntegrable _ _)
      (hc x y).aestronglyMeasurable.stronglyMeasurableAtFilter (hc x y).continuousAt
  have hEd (t : ℝ) : HasDerivAt (fun s => NormedSpace.exp (B s)) (M t * NormedSpace.exp (B t)) t := by
    have h1 : HasDerivAt (fun s => B s - B t) (M t) t := (hBd t).sub_const _
    have h2 : HasFDerivAt (𝕜 := ℝ) (NormedSpace.exp : Matrix X X ℝ → Matrix X X ℝ) 1 (B t - B t) := by
      rw [sub_self]
      exact hasFDerivAt_exp_zero
    refine ((h2.comp_hasDerivAt t h1).mul_const (NormedSpace.exp (B t))).congr_of_eventuallyEq (.of_forall fun s => ?_)
    have h3 : Commute (B s - B t) (B t) := (commute_of_translate (hBT s) (hBT t)).sub_left (Commute.refl _)
    simp only [Function.comp_apply]
    rw [← Matrix.exp_add_of_commute _ _ h3, sub_add_cancel]
  have hE : Continuous fun s => NormedSpace.exp (B s) := continuous_iff_continuousAt.2 fun t => (hEd t).continuousAt
  refine ⟨hE, fun t x y => ?_⟩
  have h1 (s : ℝ) : HasDerivAt (fun s => NormedSpace.exp (B s) x y) ((M s * NormedSpace.exp (B s)) x y) s :=
    (Matrix.entryLinearMap ℝ ℝ x y).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (hEd s)
  have h2 : Continuous fun s => (M s * NormedSpace.exp (B s)) x y := (hM.matrix_mul hE).matrix_elem x y
  have h0 : B 0 = 0 := by
    ext x y
    simp [hB]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h1 s) (h2.intervalIntegrable _ _), h0, NormedSpace.exp_zero]
  ring

end Convolution

end Phi44Eps.Proofs.SourceTangent
