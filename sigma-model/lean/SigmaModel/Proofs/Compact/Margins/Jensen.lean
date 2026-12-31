module

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.MeanInequalities

/-! Finite weighted power bounds used in P2:L1156–1158. -/

public section

namespace SigmaModel.CompactMargins

/-- The power of a weighted sum with bounded total mass. -/
theorem weighted_rpow {ι : Type*} [Fintype ι] (w t : ι → ℝ)
    {A r : ℝ} (hr : 1 ≤ r)
    (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, w i ≤ A) :
    (∑ i, w i * t i) ^ r ≤ A ^ (r - 1) * ∑ i, w i * t i ^ r := by
  let W := ∑ i, w i
  have hW : 0 ≤ W := Finset.sum_nonneg fun i _ => hw i
  have hr0 : 0 < r := by linarith
  by_cases hzero : W = 0
  · have h : ∀ i, w i = 0 := by
      intro i
      have hle : w i ≤ W := Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i)
      linarith [hw i]
    simp [h, Real.zero_rpow hr0.ne']
  · have hWp : 0 < W := lt_of_le_of_ne hW (Ne.symm hzero)
    have hh := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
      (fun i => w i / W) t (fun i _ => div_nonneg (hw i) hW)
      (by rw [← Finset.sum_div]; exact div_self hzero) (fun i _ => ht i) hr
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div,
      Real.div_rpow (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (ht i)) hW] at hh
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hWp r)] at hh
    have hh' : (∑ i, w i * t i) ^ r ≤ W ^ (r - 1) * ∑ i, w i * t i ^ r := by
      convert hh using 1
      rw [Real.rpow_sub hWp, Real.rpow_one]
      ring
    refine hh'.trans ?_
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hW hs (by linarith))
      (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Real.rpow_nonneg (ht i) _))

/-- The power of a sum of three nonnegative quantities. -/
theorem three_rpow {a b c r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hr : 1 ≤ r) :
    (a + b + c) ^ r ≤ (3 : ℝ) ^ (r - 1) * (a ^ r + b ^ r + c ^ r) := by
  let t : Fin 3 → ℝ := ![a,b,c]
  have ht : ∀ i, 0 ≤ t i := by intro i; fin_cases i <;> assumption
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Finset.univ hr
    (f := t) (fun i _ => ht i)
  simpa [t, Fin.sum_univ_succ, add_assoc] using h

end SigmaModel.CompactMargins
