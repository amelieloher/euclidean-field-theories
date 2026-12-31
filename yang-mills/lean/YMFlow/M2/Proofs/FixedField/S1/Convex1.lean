module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import YMFlow.Lib.Taylor.Taylor10

/-!
# l.fixedfield, Step 1: `h'' ≥ m` on `[0,1]` and `h'(0) = 0` give `h(1) ≥ h(0) + m/2`
-/

@[expose] public section

noncomputable section

open Set

open YMFlow.Lib.Taylor (monotoneOn_Icc_of_hasDerivAt)

namespace YMFlow.M2.Proofs.FixedField.S1

theorem convex_lb {h h' h'' : ℝ → ℝ} {m : ℝ} (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt h (h' t) t)
    (hd' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt h' (h'' t) t) (h0 : h' 0 = 0)
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, m ≤ h'' t) : h 0 + m / 2 ≤ h 1 := by
  have m1 : MonotoneOn (fun t => h' t - m * t) (Icc 0 1) := by
    refine monotoneOn_Icc_of_hasDerivAt (g' := fun t => h'' t - m * 1)
      (fun t ht => (hd' t ht).sub ((hasDerivAt_id t).const_mul m)) fun t ht => ?_
    have := hpos t ht; simp only [mul_one]; linarith
  have hg' : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ h' t - m * t := by
    intro t ht
    have := m1 ⟨le_refl 0, zero_le_one⟩ ht ht.1
    simp only [h0, mul_zero, sub_zero] at this
    exact this
  have m2 : MonotoneOn (fun t => h t - m / 2 * t ^ 2) (Icc 0 1) := by
    refine monotoneOn_Icc_of_hasDerivAt (g' := fun t => h' t - m / 2 * (2 * t ^ 1))
      (fun t ht => (hd t ht).sub (((hasDerivAt_pow 2 t)).const_mul (m / 2))) fun t ht => ?_
    have := hg' t ht; simp only [pow_one]; linarith
  have := m2 ⟨le_refl 0, zero_le_one⟩ ⟨zero_le_one, le_refl 1⟩ zero_le_one
  simp only [one_pow, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    sub_zero] at this
  linarith

end YMFlow.M2.Proofs.FixedField.S1
