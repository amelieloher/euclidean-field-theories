module

public import YMFlow.M1.Proofs.Normal.WLim2
public import YMFlow.Defs.Admissible
public import YMFlow.M1.Defs.Family
public import YMFlow.Defs.Field
public import YMFlow.M1.Defs.Common
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import YMFlow.Defs.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import YMFlow.Defs.LocalTerms
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import YMFlow.M1.Defs.Nodes
public import YMFlow.Defs.Measure
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import YMFlow.M1.Defs.GaussStep
public import YMFlow.M1.Defs.Fourier
public import YMFlow.M1.Defs.FlowData
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.OneStep.OneStep04
import YMFlow.Lib.OneStep.OneStep05

@[expose] public section

noncomputable section

open Filter Topology

namespace YMFlow.M1.Normal

open YMFlow

/-- The test vector. -/
def vv : Dir → ℝ := ![1, -1, 0, 0]

/-- The test momentum. -/
def kt (t : ℝ) : Dir → ℝ := fun _ => t

theorem Q0_eq (t : ℝ) :
    ∑ i, ∑ i', vv i * vv i' * (symbolK0 (kt t) i i').re = 8 * (2 - 2 * Real.cos t) := by
  have hh : ∀ i : Dir, hvec (kt t) i = Complex.exp (Complex.I * (t : ℂ)) - 1 := fun i => rfl
  have hn : Complex.normSq (Complex.exp (Complex.I * (t : ℂ)) - 1) = 2 - 2 * Real.cos t :=
    Lib.OneStep.normSq_h t
  unfold symbolK0 hsq
  simp only [Fin.sum_univ_four, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, Pi.star_apply, hh, vv]
  simp [hn, Complex.cos_ofReal_re]
  ring

theorem curl_row_summable (i i' : Dir) : Summable fun z : Pt ℤ => |curlKern (0, i) (z, i')| := by
  have h1 : Summable fun z : Pt ℤ => ∑ q ∈ plaqAround {((0 : Pt ℤ), i)},
      curl (unitField ((0 : Pt ℤ), i)) q * curl (unitField (z, i')) q :=
    summable_sum fun q _ => summable_of_ne_finset_zero (s := (Lib.OneStep.linkOf q).image Prod.fst)
      fun z hz => by
        rw [Lib.OneStep.curl_unitField_of_not_mem (z, i') q (fun h => hz (Finset.mem_image.2 ⟨_, h, rfl⟩)), mul_zero]
  exact h1.abs

theorem diff_bound (Mn : Matrix Dir Dir ℂ) (B : ℝ) (h : mnorm Mn ≤ B) :
    |∑ i, ∑ i', vv i * vv i' * (Mn i i').re| ≤ 4 * B := by
  have h1 : ∀ i i', |(Mn i i').re| ≤ B := fun i i' =>
    (Complex.abs_re_le_norm _).trans ((Lib.Misc.norm_entry_le_mnorm Mn i i').trans h)
  simp only [Fin.sum_univ_four, vv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h0 := h1 0 0
  have h2 := h1 0 1
  have h3 := h1 1 0
  have h4 := h1 1 1
  rw [abs_le] at *
  constructor <;> simp <;> nlinarith [h0.1, h0.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

theorem small_aux (a B : ℝ) (h : ∀ t : ℝ, 0 < t → t ≤ Real.pi → a * t ^ 2 ≤ B * t ^ 3) : a ≤ 0 := by
  by_contra ha
  push Not at ha
  have hB : 0 < 2 * (|B| + 1) := by positivity
  set t : ℝ := min Real.pi (a / (2 * (|B| + 1))) with ht
  have ht0 : 0 < t := lt_min Real.pi_pos (div_pos ha hB)
  have ht1 : t ≤ Real.pi := min_le_left _ _
  have ht2 : t ≤ a / (2 * (|B| + 1)) := min_le_right _ _
  have h1 := h t ht0 ht1
  have h2 : a ≤ B * t := by
    have : a * t ^ 2 ≤ (B * t) * t ^ 2 := by nlinarith [h1]
    exact le_of_mul_le_mul_right this (by positivity)
  have h3 : B * t ≤ |B| * t := mul_le_mul_of_nonneg_right (le_abs_self B) ht0.le
  have h4 : |B| * t ≤ |B| * (a / (2 * (|B| + 1))) := mul_le_mul_of_nonneg_left ht2 (abs_nonneg B)
  have h5 : |B| * (a / (2 * (|B| + 1))) < a := by
    rw [← mul_div_assoc, div_lt_iff₀ hB]
    nlinarith [abs_nonneg B]
  linarith

theorem Q0_ge (t : ℝ) (h0 : 0 < t) (h1 : t ≤ Real.pi) :
    32 * t ^ 2 / Real.pi ^ 2 ≤ 8 * (2 - 2 * Real.cos t) := by
  have hs : 2 / Real.pi * (t / 2) ≤ Real.sin (t / 2) :=
    Real.mul_le_sin (by positivity) (by linarith)
  have hc : 2 - 2 * Real.cos t = 4 * Real.sin (t / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h1
    nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
  rw [hc]
  have h2 : t / Real.pi ≤ Real.sin (t / 2) := by
    have : 2 / Real.pi * (t / 2) = t / Real.pi := by field_simp
    linarith
  have h3 : (t / Real.pi) ^ 2 ≤ Real.sin (t / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h2 2
  have h4 : 32 * t ^ 2 / Real.pi ^ 2 = 32 * (t / Real.pi) ^ 2 := by
    rw [div_pow]; ring
  rw [h4]
  nlinarith

end YMFlow.M1.Normal
