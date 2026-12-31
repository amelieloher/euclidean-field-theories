module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# The arithmetic of `TiltLargeComponents` (P2:L5707–5710)

The count of the sets against the failure probability, the sum over the offsets of a path
square, the average over the anchors, and the total of the errors.
-/

public section

open scoped ENNReal

namespace SigmaModel.TiltLargeComponents

/-- The arithmetic of one term: the count of the sets against the failure probability. -/
private theorem count_mul_exp_le (M m : ℕ) (hM : 1 ≤ M) (c b q : ℝ) (hc : 0 ≤ c)
    (hb : 0 ≤ b) (hlog : Real.log (2*(M:ℝ)^2) ≤ c*b/2) (hq : q ≤ b) :
    (((2*M^2)^(m+1) : ℕ) : ℝ) * Real.exp (-c * (b * (m+1))) ≤ Real.exp (-(c/2) * q * m) := by
  have hM' : (0:ℝ) < 2*(M:ℝ)^2 := by
    have : (1:ℝ) ≤ M := by exact_mod_cast hM
    positivity
  have h1 : (((2*M^2)^(m+1) : ℕ) : ℝ) = Real.exp ((m+1) * Real.log (2*(M:ℝ)^2)) := by
    push_cast
    rw [← Nat.cast_add_one m, Real.exp_nat_mul, Real.exp_log hM']
  rw [h1, ← Real.exp_add, Real.exp_le_exp]
  have h2 : (m+1 : ℝ) * Real.log (2*(M:ℝ)^2) ≤ (m+1) * (c*b/2) :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  have h3 : c*q*m ≤ c*b*(m+1) := by
    have h4 : c*q ≤ c*b := mul_le_mul_of_nonneg_left hq hc
    have h5 := mul_le_mul_of_nonneg_right h4 (show (0:ℝ) ≤ m by positivity)
    have h6 : 0 ≤ c*b := mul_nonneg hc hb
    linarith
  linarith

/-- At a strength `b` of the range, the count of the exceptional sets is at most its value at
the top of the range, and it is beaten by the failure probability. -/
theorem step_numbers (C' : ℝ) (hC' : 1 ≤ C') (P' : ℕ) (c b₀ : ℝ) (hc : 0 < c)
    (hsmall : ∀ b ≥ b₀, Real.log (2 * (⌈C' * (1+Real.log b)^P'⌉₊ : ℝ)^2) ≤ c*b/2)
    (b q U : ℝ) (hb : 1 ≤ b) (hbb : b₀ ≤ b) (hq : q ≤ b) (hU : b ≤ U) (m : ℕ) :
    ⌈C' * (1+Real.log b)^P'⌉₊ ≤ ⌈C' * (1+Real.log (max 1 U))^P'⌉₊ ∧
      (((2*⌈C' * (1+Real.log b)^P'⌉₊^2)^(m+1) : ℕ) : ℝ) * Real.exp (-c * (b * (m+1))) ≤
        Real.exp (-(c/2) * q * m) := by
  have hlog : 0 ≤ Real.log b := Real.log_nonneg hb
  have h1 : 1 ≤ ⌈C' * (1+Real.log b)^P'⌉₊ := Nat.ceil_pos.mpr
    (mul_pos (zero_lt_one.trans_le hC') (pow_pos (by linarith) _))
  refine ⟨Nat.ceil_mono ?_,
    count_mul_exp_le _ m h1 c b q hc.le (by linarith) (hsmall _ hbb) hq⟩
  have h2 : Real.log b ≤ Real.log (max 1 U) :=
    Real.log_le_log (by linarith) (hU.trans (le_max_right _ _))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _) (by linarith)

/-- A tolerance for the entropy which makes the error of one family small. -/
theorem exists_tolerance (δ W : ℝ) (hδ : 0 < δ) (hW : 0 ≤ W) (d : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ Real.sqrt ((1+(d:ℝ))*ε) = δ/(W+1) := by
  have h1 : 0 < δ/(W+1) := div_pos hδ (by linarith)
  have h2 : 0 < 1+(d:ℝ) := add_pos_of_pos_of_nonneg one_pos (Nat.cast_nonneg _)
  refine ⟨(δ/(W+1))^2/(1+(d:ℝ)), div_pos (pow_pos h1 2) h2, ?_⟩
  rw [mul_div_cancel₀ _ h2.ne', Real.sqrt_sq h1.le]

/-- The sum over the offsets of one path square. -/
theorem offsets_le {α : Type*} (box : Finset α) (S : α → ℝ≥0∞) (Gc N Nmax F m : ℕ)
    (E e err : ℝ) (hS : ∀ a ∈ box, S a ≤ ENNReal.ofReal ((N : ℝ) * ((Gc : ℝ) * (E + err))))
    (hbox : box.card ≤ (2*(F*(1+m))+1)^2) (hNN : N ≤ Nmax) (hmain : (N : ℝ) * E ≤ e)
    (hE : 0 ≤ E) (herr : 0 ≤ err) :
    ∑ a ∈ box, S a ≤ ENNReal.ofReal ((Gc : ℝ) *
      ((2*(F:ℝ)+1)^2 * (1+(m:ℝ))^2 * e + ((2*(F*(1+m))+1)^2 : ℕ) * (Nmax : ℝ) * err)) := by
  refine (Finset.sum_le_sum hS).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hbox2 : (box.card : ℝ) ≤ (2*(F:ℝ)+1)^2 * (1+(m:ℝ))^2 := by
    have h1 : (2*(F*(1+m))+1)^2 ≤ (2*F+1)^2 * (1+m)^2 := by
      rw [← mul_pow]
      gcongr
      nlinarith
    exact_mod_cast hbox.trans h1
  have h1 : (box.card : ℝ) * (N * E) ≤ (2*(F:ℝ)+1)^2 * (1+(m:ℝ))^2 * e :=
    mul_le_mul hbox2 hmain (mul_nonneg (Nat.cast_nonneg _) hE) (by positivity)
  have h2 : (box.card : ℝ) * (N * err) ≤ ((2*(F*(1+m))+1)^2 : ℕ) * (Nmax : ℝ) * err := by
    rw [mul_assoc]
    exact mul_le_mul (Nat.cast_le.mpr hbox)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hNN) herr)
      (mul_nonneg (Nat.cast_nonneg _) herr) (Nat.cast_nonneg _)
  calc (box.card : ℝ) * (N * ((Gc : ℝ) * (E + err)))
      = Gc * ((box.card : ℝ) * (N * E) + (box.card : ℝ) * (N * err)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (Nat.cast_nonneg _)

/-- The average over the anchors of a union bound over at most `i` steps. -/
theorem average_le {α ι : Type*} [Fintype α] (S : Finset ι) (i Gc : ℕ) (hS : S.card ≤ i)
    (hGc : 0 < Gc) (bad : α → ℝ≥0∞) (term : α → ι → ℝ≥0∞)
    (hbad : ∀ x, bad x ≤ ∑ l ∈ S, term x l) (T : ℝ) (hT : 0 ≤ T)
    (hterm : ∀ l ∈ S, ∑ x, term x l ≤ ENNReal.ofReal ((Gc : ℝ) * T)) :
    (∑ x, bad x) / (Gc : ℝ≥0∞) ≤ ENNReal.ofReal (i * T) := by
  have hsum : ∑ x, bad x ≤ ENNReal.ofReal ((Gc : ℝ) * (i * T)) := by
    refine (Finset.sum_le_sum fun x _ => hbad x).trans ?_
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_left_comm (Gc : ℝ)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_
      (mul_nonneg (Nat.cast_nonneg _) hT))
    exact Nat.cast_le.mpr hS
  refine (ENNReal.div_le_div_right hsum _).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_comm,
    ENNReal.mul_div_cancel_right (Nat.cast_ne_zero.mpr hGc.ne') (ENNReal.natCast_ne_top _)]

/-- The total of the main terms and of the errors. -/
theorem total_le (i F m : ℕ) (e δ Z : ℝ) (he : 0 ≤ e) (hδ : 0 < δ) (hZ : 0 ≤ Z) :
    (i:ℝ) * ((2*(F:ℝ)+1)^2 * (1+(m:ℝ))^2 * e + Z * (δ/(i*Z+1))) ≤
      ((i:ℝ)*(2*(F:ℝ)+1)^2 + 1) * (1+(m:ℝ))^2 * e + δ := by
  have hW : 0 ≤ (i:ℝ)*Z := mul_nonneg (Nat.cast_nonneg _) hZ
  have h1 : ((i:ℝ)*Z) * (δ/(i*Z+1)) ≤ δ := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  have h3 : 0 ≤ (1+(m:ℝ))^2 * e := mul_nonneg (sq_nonneg _) he
  linarith

end SigmaModel.TiltLargeComponents
