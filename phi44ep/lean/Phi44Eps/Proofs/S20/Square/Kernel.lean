module

public import Phi44Eps.Statements.S20.GainStatements
import Phi44Eps.Proofs.S20.Kernels.Calculus
public import Phi44Eps.Proofs.S20.Kernels.Weight
import Phi44Eps.Proofs.S20.Kernels.Levels

/-!
# The product kernel of two levels

Paper lines 9006–9007 and 9022. The product kernel vanishes for separated
bands. Its weighted absolute mass at the longer of the two lengths is bounded
by the product of those of the individual kernels.
-/

public section

open Finset
open scoped Matrix

namespace Phi44Eps.Proofs.LowerSquare

open LowerKernel

variable {B : LowerBlock}

private theorem mat_mul (S T : ℝ → ℝ) : B.mat S * B.mat T = B.mat (S * T) :=
  (torusFunctionalCalculus B.N).1 _ _

/-- The entry at `(x,0)` identifies a kernel with the corresponding column
of its circulant matrix. -/
theorem product_kernel (t s : ℝ) (x : TorusSite B.N) :
    B.op (B.symk t * B.symk s) x = ∑ z, B.kKer t (x - z) * B.kKer s z := by
  have h := congrArg (fun M : B.Mat => M x 0) (mat_mul (B := B) (B.symk t) (B.symk s))
  simpa only [LowerBlock.mat, LowerBlock.kKer, Matrix.mul_apply, Matrix.circulant_apply, sub_zero] using h.symm

/-- The product is zero whenever the two `f` bands are disjoint. -/
theorem product_zero {t s : ℝ} (h : B.mat (B.symF t) * B.mat (B.symF s) = 0) :
    ∀ x, B.op (B.symk t * B.symk s) x = 0 := by
  have hsym : B.symk t * B.symk s = (B.symF t * B.symF s) *
      (fun X => (B.d t)⁻¹ * B.symD t X * ((B.d s)⁻¹ * B.symD s X)) := by
    funext X
    simp only [Pi.mul_apply, LowerBlock.symk]
    ring
  have hm : B.mat (B.symk t * B.symk s) = 0 := by
    rw [hsym, ← mat_mul, ← mat_mul, h, Matrix.zero_mul]
  intro x
  have hx := congrArg (fun M : B.Mat => M x 0) hm
  simpa only [LowerBlock.mat, Matrix.circulant_apply, sub_zero, Matrix.zero_apply] using hx

/-- Absolute mass with the weight at the longer length. -/
theorem product_wsum {t s : ℝ} (hr : 0 < B.r₀) (hts : t ≤ s)
    (hl : 1 ≤ B.len s) (M : ℕ) {E : ℝ} (hE : 0 ≤ E)
    (hk : ∀ a ∈ Set.Icc t s, ∀ x, |B.kKer a x| ≤ E * B.len a ^ (-3 : ℝ) / wt (B.len a) x ^ (M + 6)) :
    wsum (B.len t) M (B.op (B.symk t * B.symk s)) ≤ 4096 * E ^ 2 := by
  have hr_t := B.len_pos hr t
  have hr_s := B.len_pos hr s
  have hlen := len_anti hr hts
  have hb (a : ℝ) (ha : a ∈ Set.Icc t s) : wsum (B.len a) M (B.kKer a) ≤ 64 * E := by
    have hl' : 1 ≤ B.len a := hl.trans (len_anti hr ha.2)
    have hp := B.len_pos hr a
    have he (x : TorusSite B.N) : |B.kKer a x| ≤ E * B.len a ^ (-3 : ℝ) * (wt (B.len a) x ^ (M + 6))⁻¹ := by
      rw [← div_eq_mul_inv]
      exact hk a ha x
    have h := wsum_le_of_abs_le hl' M (mul_nonneg hE (Real.rpow_nonneg hp.le _)) he
    refine h.trans_eq ?_
    rw [mul_assoc, ← Real.rpow_natCast, mul_assoc E, ← Real.rpow_add hp]
    norm_num
  have h1 := hb t ⟨le_rfl, hts⟩
  have h2 := (wsum_anti hr_s hlen M (B.kKer s)).trans (hb s ⟨hts, le_rfl⟩)
  have he : B.op (B.symk t * B.symk s) = fun x => ∑ z, B.kKer t (x - z) * B.kKer s z := funext (product_kernel t s)
  rw [he]
  exact (wsum_conv hr_t M _ _).trans ((mul_le_mul h1 h2 (wsum_nonneg hr_t M _) (by positivity)).trans_eq (by ring))

end Phi44Eps.Proofs.LowerSquare
