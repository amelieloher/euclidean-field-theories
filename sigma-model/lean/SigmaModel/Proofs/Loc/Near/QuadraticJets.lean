module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Data.Nat.Choose.Sum

/-! Uniform positive-order jets of an affine quadratic form for the kinetic terms
of `LocDerivativeNear` (L3002 and L3008). -/

public section

namespace SigmaModel.LocNear

open ContinuousLinearMap

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem affine_norm_sq_smooth (L : E →L[ℝ] V) (v : V) :
    ContDiff ℝ (⊤ : ℕ∞) fun x => ‖L x + v‖ ^ 2 := by
  simp_rw [← real_inner_self_eq_norm_sq]
  exact (L.contDiff.add contDiff_const).inner ℝ (L.contDiff.add contDiff_const)

theorem affine_norm_sq_jet (L : E →L[ℝ] V) (v : V) (x : E) {D : ℝ}
    (hL : ‖L‖ ≤ D) (hx : ‖L x + v‖ ≤ D) (j : ℕ) (hj : 1 ≤ j) :
    ‖iteratedFDeriv ℝ j (fun x => ‖L x + v‖ ^ 2) x‖ ≤ (2 : ℝ) ^ j * D * ‖L‖ := by
  let f := fun x => L x + v
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := L.contDiff.add contDiff_const
  have hg (k : ℕ) (hk : 1 ≤ k) : ‖iteratedFDeriv ℝ k f x‖ ≤ ‖L‖ := by
    rcases k with _ | k
    · omega
    rw [← norm_iteratedFDeriv_fderiv]
    have hd : fderiv ℝ f = fun _ => L :=
      funext fun x => (L.hasFDerivAt.add_const v).fderiv
    rw [hd]
    cases k with
    | zero => simp only [norm_iteratedFDeriv_zero, le_rfl]
    | succ k => simp [iteratedFDeriv_succ_const]
  have hg' (k : ℕ) : ‖iteratedFDeriv ℝ k f x‖ ≤ D := by
    by_cases hk : k = 0
    · subst k
      rwa [norm_iteratedFDeriv_zero]
    · exact (hg k (by omega)).trans hL
  simp_rw [← real_inner_self_eq_norm_sq]
  apply ((innerSL ℝ).norm_iteratedFDeriv_le_of_bilinear_of_le_one hf hf x (n := j)
    (by simp) (norm_innerSL_le ℝ)).trans
  rw [← show ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) = 2 ^ j by
    exact_mod_cast Nat.sum_range_choose j, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i he => ?_
  have hc : (0 : ℝ) ≤ j.choose i := by positivity
  by_cases hi : i = 0
  · subst i
    rw [Nat.sub_zero]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hg' 0) hc) (hg j hj)
      (norm_nonneg _) (mul_nonneg hc ((norm_nonneg _).trans (hg' 0)))
  · have h := mul_le_mul (mul_le_mul_of_nonneg_left (hg i (by omega)) hc)
      (hg' (j - i)) (norm_nonneg _) (by positivity)
    exact h.trans_eq (by ring)

end SigmaModel.LocNear
