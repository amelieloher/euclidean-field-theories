module

public import YMFlow.M1.Proofs.Lift.Mn

/-!
# Lift: bounds on `|h(k)|²` (helper of Lift)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Lift

open YMFlow Matrix

theorem normSq_hvec_nsmul (c : ℕ) (k : Dir → ℝ) (i : Dir) :
    Complex.normSq (hvec ((c : ℝ) • k) i) ≤ (c : ℝ) ^ 2 * Complex.normSq (hvec k i) := by
  have hx : Complex.exp (Complex.I * (((c : ℝ) • k) i : ℝ)) =
      (Complex.exp (Complex.I * (k i : ℝ))) ^ c := by
    rw [← Complex.exp_nat_mul]
    congr 1
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast; ring
  have h1 : hvec ((c : ℝ) • k) i = (∑ s ∈ Finset.range c, (Complex.exp (Complex.I * (k i : ℝ))) ^ s) *
      hvec k i := by
    unfold hvec
    rw [hx, geom_sum_mul]
  rw [h1, map_mul, mul_comm]
  have h2 : Complex.normSq (∑ s ∈ Finset.range c, (Complex.exp (Complex.I * (k i : ℝ))) ^ s) ≤
      (c : ℝ) ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    have : ‖∑ s ∈ Finset.range c, (Complex.exp (Complex.I * (k i : ℝ))) ^ s‖ ≤ c := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ s ∈ Finset.range c, ‖(Complex.exp (Complex.I * (k i : ℝ))) ^ s‖ ≤
          ∑ _s ∈ Finset.range c, (1 : ℝ) := Finset.sum_le_sum fun s _ => by
            rw [norm_pow, show Complex.I * (k i : ℂ) = (k i : ℂ) * Complex.I by ring,
              Complex.norm_exp_ofReal_mul_I, one_pow]
        _ = c := by simp
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  rw [mul_comm ((c : ℝ) ^ 2)]
  exact mul_le_mul_of_nonneg_left h2 (Complex.normSq_nonneg _)

theorem hsq_nsmul_le (c : ℕ) (k : Dir → ℝ) : hsq ((c : ℝ) • k) ≤ (c : ℝ) ^ 2 * hsq k := by
  unfold hsq
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => normSq_hvec_nsmul c k i

end YMFlow.M1.Lift

end
