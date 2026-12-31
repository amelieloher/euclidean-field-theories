module

public import YMFlow.M1.Defs.Forms
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The weighted norm of a polynomial as a real sum (helper of GaussCompare, note:1053)

If `‖P‖°_ν < ∞`, the sums `∑_es e^{ν max|e_i|} ‖P^{(l)}(es)‖` converge and add up to `(‖P‖°_ν).toReal`.
-/

public section

namespace YMFlow.M1.GaussCompare

open YMFlow ENNReal

variable {N d : ℕ}

private theorem wnorm_term_eq (P : Poly N d) (ν : ℝ) (l : ℕ) (es : Fin l → Link ℤ) :
    ENNReal.ofReal (Real.exp (ν * tupleRadius es)) * (‖P.coef l es‖₊ : ℝ≥0∞) =
      ENNReal.ofReal (Real.exp (ν * tupleRadius es) * ‖P.coef l es‖) := by
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact congrArg _ (ENNReal.ofReal_coe_nnreal (p := ‖P.coef l es‖₊)).symm

private theorem wnorm_level_le (P : Poly N d) (ν : ℝ) {l : ℕ} (hl : l ≤ d) :
    (∑' es : Fin l → Link ℤ, ENNReal.ofReal (Real.exp (ν * tupleRadius es)) * (‖P.coef l es‖₊ : ℝ≥0∞))
      ≤ P.wnorm ν := by
  unfold Poly.wnorm
  exact Finset.single_le_sum (f := fun l => ∑' es : Fin l → Link ℤ,
    ENNReal.ofReal (Real.exp (ν * tupleRadius es)) * (‖P.coef l es‖₊ : ℝ≥0∞))
    (fun _ _ => zero_le) (Finset.mem_range.2 (by omega))

theorem wnorm_summable (P : Poly N d) (ν : ℝ) (h : P.wnorm ν ≠ ⊤) {l : ℕ} (hl : l ≤ d) :
    Summable fun es : Fin l → Link ℤ => Real.exp (ν * tupleRadius es) * ‖P.coef l es‖ := by
  have h1 := ne_top_of_le_ne_top h (wnorm_level_le P ν hl)
  simp_rw [wnorm_term_eq] at h1
  exact (ENNReal.summable_toReal h1).congr fun es => ENNReal.toReal_ofReal (by positivity)

theorem wnorm_toReal (P : Poly N d) (ν : ℝ) (h : P.wnorm ν ≠ ⊤) :
    (P.wnorm ν).toReal = ∑ l ∈ Finset.range (d + 1),
      ∑' es : Fin l → Link ℤ, Real.exp (ν * tupleRadius es) * ‖P.coef l es‖ := by
  have hl : ∀ l ∈ Finset.range (d + 1), (∑' es : Fin l → Link ℤ,
      ENNReal.ofReal (Real.exp (ν * tupleRadius es)) * (‖P.coef l es‖₊ : ℝ≥0∞)) ≠ ⊤ := fun l hl =>
    ne_top_of_le_ne_top h (wnorm_level_le P ν (by simpa [Nat.lt_succ_iff] using hl))
  unfold Poly.wnorm
  rw [ENNReal.toReal_sum hl]
  refine Finset.sum_congr rfl fun l hmem => ?_
  have hf : ∀ es : Fin l → Link ℤ, ENNReal.ofReal (Real.exp (ν * tupleRadius es)) *
      (‖P.coef l es‖₊ : ℝ≥0∞) ≠ ⊤ := fun es => ENNReal.ne_top_of_tsum_ne_top (hl l hmem) es
  rw [ENNReal.tsum_toReal_eq hf]
  refine tsum_congr fun es => ?_
  rw [wnorm_term_eq, ENNReal.toReal_ofReal (by positivity)]

theorem wnorm_zero_ne_top (P : Poly N d) {ν : ℝ} (hν : 0 ≤ ν) (h : P.wnorm ν ≠ ⊤) :
    P.wnorm 0 ≠ ⊤ := by
  refine ne_top_of_le_ne_top h ?_
  unfold Poly.wnorm
  refine Finset.sum_le_sum fun l _ => ENNReal.tsum_le_tsum fun es => ?_
  gcongr

end YMFlow.M1.GaussCompare
