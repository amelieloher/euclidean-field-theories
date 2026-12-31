import Prescribed

/-!
A quantitative statement of the passage from the inverse squared
coupling to the coupling. The estimate includes the full fifth-order
coefficient for a discrete step of any fixed logarithmic size.
-/
set_option autoImplicit false
noncomputable section

namespace YM.HS

private lemma sqrt_error {r u : ℝ} (hr : 0 < r) (hs : r^2 = 1-u)
    (hu : 0 ≤ u) (hv : u ≤ 1/2) :
    |r⁻¹-1-u/2-3*u^2/8| ≤ 5*u^3 := by
  have hr' : r ≤ 1 := by nlinarith
  have hr'' : 1/2 ≤ r := by nlinarith
  have hur : 1-r ≤ u := by nlinarith
  have hi : 0 ≤ 1-r := by linarith
  have id : r⁻¹-1-u/2-3*u^2/8 = (1-r)^3*((3*r^2+9*r+8)/(8*r)) := by
    rw [show u = 1-r^2 by linarith]
    field_simp
    ring
  have h : (3*r^2+9*r+8)/(8*r) ≤ 5 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  rw [id,abs_of_nonneg (by positivity),mul_comm]
  exact mul_le_mul h (pow_le_pow_left₀ hi hur 3) (by positivity) (by norm_num)

def stepBound (d b A : ℝ) : ℝ := 5*(2*d)^3 + A/2 + 9*d*(|b|+A)/8

/-- Error about the cubic plus quintic terms at the fine running coupling. -/
theorem quintic {x y d b A : ℝ} (hd : 0 < d) (ha : 0 ≤ A) (hy : 1 ≤ y)
    (hy' : 4*d ≤ y) (hlo : d/2 ≤ y-x) (hhi : y-x ≤ 2*d)
    (estimate : |x-y+d-b/y| ≤ A/y^2) :
    |g x - g y - d/2*g y^3 - (3*d^2/8-b/2)*g y^5| ≤ stepBound d b A*g y^7 := by
  have hp : 0 < y := by linarith
  have hx : 0 < x := by linarith
  let u := (y-x)/y
  let r := Real.sqrt (x/y)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr' : r^2 = 1-u := by
    rw [show r^2 = x/y from Real.sq_sqrt (by positivity)]
    unfold u
    field_simp
    ring
  have hu : 0 ≤ u := div_nonneg (by linarith) hp.le
  have ub : u ≤ 2*d/y := div_le_div_of_nonneg_right hhi hp.le
  have hv : u ≤ 1/2 := ub.trans ((div_le_iff₀ hp).mpr (by linarith))
  have U₁ : |u-d/y+b/y^2| ≤ A/y^3 := by
    rw [show u-d/y+b/y^2 = -(x-y+d-b/y)/y by unfold u; field_simp; ring,
        abs_div, abs_neg, abs_of_pos hp, show A/y^3 = A/y^2/y by ring]
    exact div_le_div_of_nonneg_right estimate hp.le
  have U₂ : |u-d/y| ≤ (|b|+A)/y^2 := by
    have e : A/y^3 ≤ A/y^2 := by
      exact div_le_div_of_nonneg_left ha (by positivity) (by nlinarith [mul_le_mul_of_nonneg_left hy (sq_nonneg y)])
    have a := (abs_sub (u-d/y+b/y^2) (b/y^2)).trans (add_le_add_left (U₁.trans e) _)
    rw [add_sub_cancel_right, abs_div, abs_of_pos (sq_pos_of_pos hp), ← add_div, add_comm A] at a
    exact a
  have U₃ : |u^2-d^2/y^2| ≤ 3*d*(|b|+A)/y^3 := by
    have hv' : u+d/y ≤ 3*d/y := by linarith [show 2*d/y+d/y=3*d/y by ring]
    rw [← div_pow, sq_sub_sq, abs_mul, abs_of_nonneg (show 0 ≤ u+d/y by positivity)]
    exact (mul_le_mul hv' U₂ (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have U₄ : |r⁻¹-1-u/2-3*u^2/8| ≤ 5*(2*d)^3/y^3 := by
    apply (sqrt_error hr hr' hu hv).trans
    rw [mul_div_assoc, ← div_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu ub _) (by norm_num)
  have U : |r⁻¹-1-d/2/y-(3*d^2/8-b/2)/y^2| ≤ stepBound d b A/y^3 := by
    obtain ⟨l₁,h₁⟩ := abs_le.mp U₁
    obtain ⟨l₃,h₃⟩ := abs_le.mp U₃
    obtain ⟨l₄,h₄⟩ := abs_le.mp U₄
    unfold stepBound
    rw [abs_le]
    constructor
    · linear_combination l₁ / 2 + 3 * l₃ / 8 + l₄
    · linear_combination h₁ / 2 + 3 * h₃ / 8 + h₄
  have gp : 0 < g y := inv_pos.mpr (Real.sqrt_pos.mpr hp)
  have gs : g y ^2 = y⁻¹ := by rw [g, inv_pow, Real.sq_sqrt hp.le]
  have gg : g x = r⁻¹ * g y := by
    unfold g r
    rw [Real.sqrt_div hx.le, inv_div]
    have := Real.sqrt_pos.mpr hx
    have := Real.sqrt_pos.mpr hp
    field_simp
  have id (a : ℝ) (i : ℕ) : a*g y^(2*i+1) = a/y^i * g y := by
    rw [pow_succ, pow_mul, gs, inv_pow, div_eq_mul_inv, mul_assoc]
  rw [gg, id (d/2) 1, id (3*d^2/8-b/2) 2, id (stepBound d b A) 3, pow_one]
  rw [show r⁻¹*g y-g y-d/2/y*g y-(3*d^2/8-b/2)/y^2*g y =
    (r⁻¹-1-d/2/y-(3*d^2/8-b/2)/y^2)*g y by ring, abs_mul, abs_of_pos gp]
  exact mul_le_mul_of_nonneg_right U gp.le

#print axioms quintic

end YM.HS
