module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Finite convolution for the balanced splits

The sums of independent copies in Step 2 of the proof of Lemma 9.13 are represented by
finitely supported probability weights. Convolution preserves total weight and the upper bound on
an individual weight.
-/

public section

namespace KPZ.LongFlat

/-- The possible sums of two elements of the support. -/
@[expose] def sumSupport (S : Finset ℕ) : Finset ℕ :=
  (S ×ˢ S).image fun p => p.1 + p.2

/-- The weight of a given total under independent draws from the same weighted support. -/
@[expose] noncomputable def sumWeight (S : Finset ℕ) (p : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ pair ∈ (S ×ˢ S).filter (fun xy => xy.1 + xy.2 = t), p pair.1 * p pair.2

/-- Averaging a function of the sum is averaging it over the two independent draws. -/
theorem sumWeightTest (S : Finset ℕ) (p f : ℕ → ℝ) :
    (∑ t ∈ sumSupport S, sumWeight S p t * f t) =
      ∑ pair ∈ S ×ˢ S, p pair.1 * p pair.2 * f (pair.1 + pair.2) := by
  classical
  calc
    _ = ∑ t ∈ sumSupport S, ∑ pair ∈ (S ×ˢ S).filter (fun xy => xy.1 + xy.2 = t),
        p pair.1 * p pair.2 * f (pair.1 + pair.2) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      unfold sumWeight
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun pair hp => by rw [(Finset.mem_filter.1 hp).2]
    _ = _ := Finset.sum_fiberwise_of_maps_to
      (fun pair hp => Finset.mem_image_of_mem (fun xy : ℕ × ℕ => xy.1 + xy.2) hp) _

/-- The total mass of a probability weight remains one after convolution. -/
theorem sumWeightTotal {S : Finset ℕ} {p : ℕ → ℝ} (hp : ∑ t ∈ S, p t = 1) :
    ∑ t ∈ sumSupport S, sumWeight S p t = 1 := by
  have h := sumWeightTest S p (fun _ => 1)
  simp only [mul_one] at h
  rw [h, Finset.sum_product, ← Finset.sum_mul_sum, hp, mul_one]

theorem sumWeightNonneg {S : Finset ℕ} {p : ℕ → ℝ} (hp : ∀ t ∈ S, 0 ≤ p t) (t : ℕ) :
    0 ≤ sumWeight S p t := by
  refine Finset.sum_nonneg fun pair hpair => ?_
  have h := Finset.mem_product.1 (Finset.mem_filter.1 hpair).1
  exact mul_nonneg (hp _ h.1) (hp _ h.2)

/-- Convolution with a probability weight preserves the uniform bound on the individual weights. -/
theorem sumWeightBound {S : Finset ℕ} {p : ℕ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hP : ∑ x ∈ S, p x = 1)
    (hp : ∀ x ∈ S, 0 ≤ p x) (hbound : ∀ x ∈ S, p x ≤ M) (t : ℕ) :
    sumWeight S p t ≤ M := by
  classical
  simp only [sumWeight, Finset.sum_filter, Finset.sum_product]
  have hrow (x : ℕ) (hx : x ∈ S) :
      (∑ y ∈ S, if x + y = t then p x * p y else 0) ≤ p x * M := by
    by_cases h : ∃ y ∈ S, x + y = t
    · obtain ⟨y, hy, hxy⟩ := h
      rw [Finset.sum_eq_single_of_mem y hy]
      · simp only [hxy, ↓reduceIte]
        exact mul_le_mul_of_nonneg_left (hbound y hy) (hp x hx)
      · intro w hw hwy
        have hn : x + w ≠ t := fun hh => hwy (Nat.add_left_cancel (hh.trans hxy.symm))
        simp [hn]
    · have hzero : (∑ y ∈ S, if x + y = t then p x * p y else 0) = 0 :=
        Finset.sum_eq_zero fun y hy => by
          have hn : x + y ≠ t := fun hh => h ⟨y, hy, hh⟩
          simp [hn]
      rw [hzero]
      exact mul_nonneg (hp x hx) hM
  exact (Finset.sum_le_sum hrow).trans_eq (by rw [← Finset.sum_mul, hP, one_mul])

/-- The average of the two deficits before merging is twice the one-piece average. -/
theorem sumWeightTwoInputs {S : Finset ℕ} {p : ℕ → ℝ} (hP : ∑ x ∈ S, p x = 1) (f : ℕ → ℝ) :
    (∑ pair ∈ S ×ˢ S, p pair.1 * p pair.2 * (f pair.1 + f pair.2)) =
      2 * ∑ x ∈ S, p x * f x := by
  have h₁ : ∑ pair ∈ S ×ˢ S, p pair.1 * p pair.2 * f pair.1 = ∑ x ∈ S, p x * f x := by
    simp only [Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    calc
      _ = ∑ y ∈ S, (p x * f x) * p y := Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [← Finset.mul_sum, hP, mul_one]
  have h₂ : ∑ pair ∈ S ×ˢ S, p pair.1 * p pair.2 * f pair.2 = ∑ x ∈ S, p x * f x := by
    simp only [Finset.sum_product, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hP, one_mul]
  simp only [mul_add, Finset.sum_add_distrib, h₁, h₂, two_mul]

end KPZ.LongFlat
