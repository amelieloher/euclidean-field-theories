module

public import SigmaModel.Statements.Pred.Forms
import Mathlib.Analysis.SpecificLimits.Normed

/-! One-dimensional exponential sums for strip sparsity, P2:L2392–2396. -/

public section

namespace SigmaModel.Pred.Poincare

theorem axis_exp_sum {R : ℕ} [NeZero R] {a : ℝ} (ha : 0 < a) :
    (∑ x : ZMod R, Real.exp (-a * x.valMinAbs.natAbs)) ≤ 2 * (1 + 1 / a) := by
  classical
  let q := Real.exp (-a)
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by dsimp [q]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun n : ℕ => q ^ n) := summable_geometric_of_lt_one hq hq1
  have hterm (x : ZMod R) : Real.exp (-a * x.valMinAbs.natAbs) =
      q ^ x.valMinAbs.natAbs := by rw [← Real.exp_nat_mul]; congr 1; ring
  simp_rw [hterm]
  let s := (Finset.univ : Finset (ZMod R)).filter (fun x => 0 ≤ x.valMinAbs)
  let t := (Finset.univ : Finset (ZMod R)).filter (fun x => x.valMinAbs < 0)
  have hs : (∑ x ∈ s, q ^ x.valMinAbs.natAbs) ≤ ∑' n : ℕ, q ^ n := by
    rw [← Finset.sum_image]
    · exact hgeom.sum_le_tsum _ (fun n _ => pow_nonneg hq n)
    · intro x hx y hy he
      apply ZMod.injective_valMinAbs
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      change x.valMinAbs.natAbs = y.valMinAbs.natAbs at he
      omega
  have ht : (∑ x ∈ t, q ^ x.valMinAbs.natAbs) ≤ ∑' n : ℕ, q ^ n := by
    rw [← Finset.sum_image]
    · exact hgeom.sum_le_tsum _ (fun n _ => pow_nonneg hq n)
    · intro x hx y hy he
      apply ZMod.injective_valMinAbs
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      change x.valMinAbs.natAbs = y.valMinAbs.natAbs at he
      omega
  have hpart : (∑ x : ZMod R, q ^ x.valMinAbs.natAbs) =
      (∑ x ∈ s, q ^ x.valMinAbs.natAbs) + ∑ x ∈ t, q ^ x.valMinAbs.natAbs := by
    simpa [s, t, not_le] using
      (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (ZMod R)))
        (p := fun x => 0 ≤ x.valMinAbs) (f := fun x => q ^ x.valMinAbs.natAbs)).symm
  have hden : 0 < 1 - q := sub_pos.mpr hq1
  have hqle : q * (1 + a) ≤ 1 := by
    have he := Real.add_one_le_exp a
    have hmul := mul_le_mul_of_nonneg_left he hq
    rw [show q * Real.exp a = 1 by dsimp [q]; rw [← Real.exp_add]; simp] at hmul
    simpa [add_comm] using hmul
  have hinv : (1 - q)⁻¹ ≤ 1 + 1 / a := by
    rw [← one_div, div_le_iff₀ hden]
    have hh : (1 + 1 / a) * (1 - q) * a = (1 + a) * (1 - q) := by
      field_simp
      ring
    apply le_of_mul_le_mul_right ?_ ha
    rw [one_mul, hh]
    nlinarith
  rw [hpart]
  rw [tsum_geometric_of_lt_one hq hq1] at hs ht
  linarith

end SigmaModel.Pred.Poincare



