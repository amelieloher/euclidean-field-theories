module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Normed
public import SigmaModel.Defs.Spins

/-!
# Exponential sums on square tori

A general bound used for `TiltCumulantSum` (P2:L5255–5259): for a positive rate, the sum of
`exp (-c * siteDist x y)` over a square torus is bounded uniformly in the period.
-/

public section

open Finset

namespace SigmaModel.TiltCumulantSum

/-- The sum of exponential weights over a square torus is bounded uniformly in its period. -/
theorem sum_exp_siteDist_le {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ (m : ℕ) [NeZero m] (x : Site m m),
      ∑ y : Site m m, Real.exp (-c * (siteDist x y : ℝ)) ≤ K := by
  let f (z : ℤ) : ℝ := Real.exp (-c * |(z : ℝ)|)
  have hnat : Summable fun k : ℕ => Real.exp (k * -c) :=
    Real.summable_exp_nat_mul_iff.2 (neg_lt_zero.2 hc)
  have hf : Summable f := by
    refine Summable.of_nat_of_neg (hnat.congr fun k => ?_) (hnat.congr fun k => ?_)
    · simp [f, mul_comm]
    · simp [f, mul_comm]
  have hpos : 0 < ∑' z, f z := hf.tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  refine ⟨(∑' z, f z) * ∑' z, f z, mul_pos hpos hpos, fun m _ x => ?_⟩
  have haxis : ∑ a : ZMod m, f a.valMinAbs ≤ ∑' z, f z := by
    have hinj : Function.Injective (ZMod.valMinAbs : ZMod m → ℤ) := ZMod.injective_valMinAbs
    rw [← sum_image (f := f) (g := ZMod.valMinAbs) hinj.injOn]
    exact hf.sum_le_tsum _ fun _ _ => (Real.exp_pos _).le
  have haxis0 : 0 ≤ ∑ a : ZMod m, f a.valMinAbs := sum_nonneg fun _ _ => (Real.exp_pos _).le
  have hsplit : ∑ y : Site m m, Real.exp (-c * (siteDist x y : ℝ)) =
      (∑ a : ZMod m, f a.valMinAbs) * ∑ a : ZMod m, f a.valMinAbs := by
    rw [sum_mul_sum, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y => ?_
    simp only [siteDist, f, Equiv.subLeft_apply, Prod.fst_sub, Prod.snd_sub, Nat.cast_add,
      Nat.cast_natAbs, Int.cast_abs, mul_add, Real.exp_add]
  rw [hsplit]
  exact mul_le_mul haxis haxis haxis0 hpos.le

end SigmaModel.TiltCumulantSum
