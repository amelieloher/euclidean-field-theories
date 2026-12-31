module

public import SigmaModel.Proofs.Moves.TerminalSelectors.Setting

/-!
# CompactTerminalSelectors: the constants of the scale `b`

Target: `SigmaModel.CompactTerminalSelectors.Stmt` (P2:L1510-1536). The radius of the computed
increments grows like `log b`, the two small numbers of the computed tests are powers of `1 / b`
and the jets of the weights are polynomial in `b` (P2:L1656-1662, L1716-1725).
-/

public section

namespace SigmaModel.CompactTerminalSelectors

/-- The number of steps of the computed increment at the scale `b`. -/
@[expose] noncomputable def stage (s₀ : ℕ) (agr b : ℝ) : ℕ :=
  max s₀ ⌈3 / agr * (1 + Real.log b)⌉₊

/-- The constants of the computed tests at the scale `b`. -/
@[expose] noncomputable def scalePar (k rOrd l : ℕ) (tOrd tHigh hOrd κ amin Λ S : ℝ)
    (κi s₀ : ℕ) (agr b : ℝ) : Par where
  k := k
  rOrd := rOrd
  l := l
  tOrd := tOrd
  tHigh := tHigh
  hOrd := hOrd
  κ := κ
  amin := amin
  Λ := Λ
  S := S
  r := κi * (stage s₀ agr b + k + 1)
  w := Real.exp (-agr * stage s₀ agr b) /
    (16 * ((((2 * (4 * k + κi * (stage s₀ agr b + k + 1) + 2) + 1) ^ 2 : ℕ) : ℝ) + 1) ^ 3)
  h := Real.exp (-agr * stage s₀ agr b / 3)
  b := b

theorem one_add_log_le {b : ℝ} (hb : 1 ≤ b) : 1 + Real.log b ≤ b := by
  have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < b)
  linarith

theorem one_le_one_add_log {b : ℝ} (hb : 1 ≤ b) : 1 ≤ 1 + Real.log b :=
  le_add_of_nonneg_right (Real.log_nonneg hb)

section

variable {s₀ : ℕ} {agr b : ℝ} (hagr : 0 < agr) (hb : 1 ≤ b)

include hagr hb

theorem stage_le_add : (stage s₀ agr b : ℝ) ≤ s₀ + 3 / agr * (1 + Real.log b) + 1 := by
  have h0 : 0 ≤ 3 / agr * (1 + Real.log b) :=
    mul_nonneg (div_nonneg (by norm_num) hagr.le)
      (zero_le_one.trans (one_le_one_add_log hb))
  have h1 := (Nat.ceil_lt_add_one h0).le
  have h2 : (0 : ℝ) ≤ s₀ := Nat.cast_nonneg _
  unfold stage
  rw [Nat.cast_max]
  exact max_le (by linarith) (by linarith)

theorem stage_le_mul : (stage s₀ agr b : ℝ) ≤ (s₀ + 3 / agr + 1) * (1 + Real.log b) := by
  have h := stage_le_add (s₀ := s₀) hagr hb
  have h1 := one_le_one_add_log hb
  have h2 : (s₀ : ℝ) ≤ s₀ * (1 + Real.log b) := le_mul_of_one_le_right (Nat.cast_nonneg _) h1
  nlinarith

theorem exp_stage_le : Real.exp (-agr * stage s₀ agr b / 3) ≤ 1 / b := by
  have h1 : 3 / agr * (1 + Real.log b) ≤ stage s₀ agr b := by
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast le_max_right s₀ _
  have h2 := mul_le_mul_of_nonneg_left h1 hagr.le
  have h3 : agr * (3 / agr * (1 + Real.log b)) = 3 * (1 + Real.log b) := by
    field_simp
  have hb0 : (0 : ℝ) < b := by linarith
  rw [one_div, ← Real.exp_log (inv_pos.mpr hb0), Real.log_inv]
  exact Real.exp_le_exp.mpr (by linarith)

theorem exp_agr_stage_le :
    Real.exp (agr * stage s₀ agr b) ≤ Real.exp (agr * (s₀ + 1) + 3) * b ^ 3 := by
  have h1 := mul_le_mul_of_nonneg_left (stage_le_add (s₀ := s₀) hagr hb) hagr.le
  have h3 : agr * (s₀ + 3 / agr * (1 + Real.log b) + 1) =
      agr * (s₀ + 1) + 3 + 3 * Real.log b := by
    field_simp
    ring
  have hb0 : (0 : ℝ) < b := by linarith
  have h4 : Real.exp (3 * Real.log b) = b ^ 3 := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log hb0]
  rw [← h4, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

variable {κi k : ℕ}

theorem radius_le_mul : ((κi * (stage s₀ agr b + k + 1) : ℕ) : ℝ) ≤
    κi * (s₀ + 3 / agr + k + 2) * (1 + Real.log b) := by
  have h := stage_le_mul (s₀ := s₀) hagr hb
  have h1 := one_le_one_add_log hb
  have h2 : (k : ℝ) + 1 ≤ (k + 1) * (1 + Real.log b) :=
    le_mul_of_one_le_right (by positivity) h1
  push_cast
  rw [mul_assoc (κi : ℝ)]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)

end

/-! ### The jets of the weights -/

/-- The bound of the number of sites read by the tests is at most this times `b ^ 2`. -/
@[expose] noncomputable def readConst (k κi s₀ : ℕ) (agr : ℝ) : ℝ :=
  (8 * k + 2 * (κi * (s₀ + 3 / agr + k + 2)) + 5) ^ 2

/-- The inverse of the smoothing radius is at most this times `b ^ 9`. -/
@[expose] noncomputable def radiusConst (k κi s₀ : ℕ) (agr : ℝ) : ℝ :=
  16 * (readConst k κi s₀ agr + 1) ^ 3 * Real.exp (agr * (s₀ + 1) + 3)

theorem readConst_nonneg (k κi s₀ : ℕ) (agr : ℝ) : 0 ≤ readConst k κi s₀ agr := sq_nonneg _

theorem radiusConst_pos (k κi s₀ : ℕ) (agr : ℝ) : 0 < radiusConst k κi s₀ agr := by
  have := readConst_nonneg k κi s₀ agr
  unfold radiusConst
  positivity

section

variable {k rOrd l κi s₀ : ℕ} {tOrd tHigh hOrd κ amin Λ S agr b : ℝ} (hagr : 0 < agr)
  (hb : 1 ≤ b)

include hagr hb

theorem read_le : (((2 * (4 * k + κi * (stage s₀ agr b + k + 1) + 2) + 1) ^ 2 : ℕ) : ℝ) ≤
    readConst k κi s₀ agr * b ^ 2 := by
  have h := radius_le_mul (s₀ := s₀) (κi := κi) (k := k) hagr hb
  have h1 := one_add_log_le hb
  have hK : (0 : ℝ) ≤ κi * (s₀ + 3 / agr + k + 2) := by
    have : 0 ≤ 3 / agr := div_nonneg (by norm_num) hagr.le
    positivity
  have h2 := h.trans (mul_le_mul_of_nonneg_left h1 hK)
  have hkb : (k : ℝ) ≤ k * b := le_mul_of_one_le_right (Nat.cast_nonneg _) hb
  unfold readConst
  rw [← mul_pow, Nat.cast_pow]
  refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 2
  set r : ℕ := κi * (stage s₀ agr b + k + 1)
  push_cast
  nlinarith

theorem inv_w_le : 1 / (scalePar k rOrd l tOrd tHigh hOrd κ amin Λ S κi s₀ agr b).w ≤
    radiusConst k κi s₀ agr * b ^ 9 := by
  have h1 := read_le (k := k) (κi := κi) (s₀ := s₀) hagr hb
  have h2 := exp_agr_stage_le (s₀ := s₀) hagr hb
  have hb2 : (1 : ℝ) ≤ b ^ 2 := one_le_pow₀ hb
  have h3 : (((2 * (4 * k + κi * (stage s₀ agr b + k + 1) + 2) + 1) ^ 2 : ℕ) : ℝ) + 1 ≤
      (readConst k κi s₀ agr + 1) * b ^ 2 := by
    rw [add_mul, one_mul]
    exact add_le_add h1 hb2
  have h4 := pow_le_pow_left₀ (by positivity) h3 3
  change 1 / (Real.exp (-agr * stage s₀ agr b) / _) ≤ _
  rw [one_div_div, neg_mul, Real.exp_neg, div_inv_eq_mul]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h4 (by norm_num)) h2 (Real.exp_nonneg _)
    ?_).trans (le_of_eq ?_)
  · have := readConst_nonneg k κi s₀ agr
    positivity
  · unfold radiusConst
    ring

omit hagr hb in
theorem w_pos : 0 < (scalePar k rOrd l tOrd tHigh hOrd κ amin Λ S κi s₀ agr b).w :=
  div_pos (Real.exp_pos _) (by positivity)

omit hagr hb in
theorem w_exp : 16 * ((((2 * (4 * k + κi * (stage s₀ agr b + k + 1) + 2) + 1) ^ 2 : ℕ) : ℝ) +
      1) ^ 3 * (scalePar k rOrd l tOrd tHigh hOrd κ amin Λ S κi s₀ agr b).w ≤
    Real.exp (-agr * stage s₀ agr b) := by
  refine le_of_eq ?_
  refine mul_div_cancel₀ _ (ne_of_gt ?_)
  positivity

omit hb in
theorem w_le_h : (scalePar k rOrd l tOrd tHigh hOrd κ amin Λ S κi s₀ agr b).w ≤
    (scalePar k rOrd l tOrd tHigh hOrd κ amin Λ S κi s₀ agr b).h := by
  have h1 : Real.exp (-agr * stage s₀ agr b) ≤ Real.exp (-agr * stage s₀ agr b / 3) := by
    refine Real.exp_le_exp.mpr ?_
    have : 0 ≤ agr * (stage s₀ agr b : ℝ) := mul_nonneg hagr.le (Nat.cast_nonneg _)
    linarith
  refine le_trans (div_le_self (Real.exp_nonneg _) ?_) h1
  have h2 : (1 : ℝ) ≤
      ((((2 * (4 * k + κi * (stage s₀ agr b + k + 1) + 2) + 1) ^ 2 : ℕ) : ℝ) + 1) ^ 3 :=
    one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
  linarith

/-- The jets of the weights are polynomial in `b`. -/
theorem weight_le (m n a c Ms : ℕ) {E : ℝ} (hE : 1 ≤ E)
    (ha : a ≤ (2 * (4 * k + κi * (stage s₀ agr b + k + 1) + 2) + 1) ^ 2) (hc : c ≤ Ms) :
    2 ^ m * (((a : ℝ) + 1) *
        (E / (scalePar k rOrd l tOrd tHigh hOrd κ amin Λ S κi s₀ agr b).w ^ (n + 2))) ^ m *
      (((c : ℝ) + 1) *
        (E / (scalePar k rOrd l tOrd tHigh hOrd κ amin Λ S κi s₀ agr b).w ^ (n + 2))) ^ m ≤
    2 ^ m * ((readConst k κi s₀ agr + 1) * (E * radiusConst k κi s₀ agr ^ (n + 2))) ^ m *
        (((Ms : ℝ) + 1) * (E * radiusConst k κi s₀ agr ^ (n + 2))) ^ m *
      b ^ (m * (2 + 18 * (n + 2))) := by
  set w := (scalePar k rOrd l tOrd tHigh hOrd κ amin Λ S κi s₀ agr b).w with hw
  have hw0 : 0 < w := w_pos
  have hb0 : (0 : ℝ) ≤ b := zero_le_one.trans hb
  set Kw := radiusConst k κi s₀ agr with hKw
  have hKw0 : 0 < Kw := radiusConst_pos _ _ _ _
  set KN := readConst k κi s₀ agr with hKN
  have hKN0 : 0 ≤ KN := readConst_nonneg _ _ _ _
  have h1 : E / w ^ (n + 2) ≤ E * Kw ^ (n + 2) * b ^ (9 * (n + 2)) := by
    have h := inv_w_le (rOrd := rOrd) (l := l) (tOrd := tOrd) (tHigh := tHigh) (hOrd := hOrd)
      (κ := κ) (amin := amin) (Λ := Λ) (S := S) (k := k) (κi := κi) (s₀ := s₀) hagr hb
    rw [← hw, ← hKw] at h
    have h' := pow_le_pow_left₀ (one_div_nonneg.mpr hw0.le) h (n + 2)
    rw [mul_pow, ← pow_mul, one_div_pow] at h'
    rw [div_eq_mul_one_div, mul_assoc]
    exact mul_le_mul_of_nonneg_left h' (zero_le_one.trans hE)
  have h2 : (a : ℝ) + 1 ≤ (KN + 1) * b ^ 2 := by
    rw [add_mul, one_mul]
    refine add_le_add ?_ (one_le_pow₀ hb)
    exact (Nat.cast_le.mpr ha).trans (read_le hagr hb)
  have h3 : (c : ℝ) + 1 ≤ (Ms : ℝ) + 1 := add_le_add (Nat.cast_le.mpr hc) le_rfl
  have h0 : 0 ≤ E / w ^ (n + 2) := div_nonneg (zero_le_one.trans hE) (pow_nonneg hw0.le _)
  have hX := mul_le_mul h2 h1 h0 (by positivity)
  have hY := mul_le_mul h3 h1 h0 (by positivity)
  have hXm := pow_le_pow_left₀ (mul_nonneg (by positivity) h0) hX m
  have hYm := pow_le_pow_left₀ (mul_nonneg (by positivity) h0) hY m
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hXm (by positivity)) hYm
    (pow_nonneg (mul_nonneg (by positivity) h0) _) ?_).trans (le_of_eq ?_)
  · have hE0 : 0 ≤ E := zero_le_one.trans hE
    positivity
  · have e1 : (KN + 1) * b ^ 2 * (E * Kw ^ (n + 2) * b ^ (9 * (n + 2))) =
        (KN + 1) * (E * Kw ^ (n + 2)) * b ^ (2 + 9 * (n + 2)) := by
      rw [pow_add b 2]
      ring
    have e2 : ((Ms : ℝ) + 1) * (E * Kw ^ (n + 2) * b ^ (9 * (n + 2))) =
        ((Ms : ℝ) + 1) * (E * Kw ^ (n + 2)) * b ^ (9 * (n + 2)) := by ring
    have e3 : b ^ (m * (2 + 18 * (n + 2))) =
        (b ^ (2 + 9 * (n + 2))) ^ m * (b ^ (9 * (n + 2))) ^ m := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      ring
    rw [e1, e2, mul_pow _ (b ^ (2 + 9 * (n + 2))), mul_pow _ (b ^ (9 * (n + 2))), e3]
    ring

end

end SigmaModel.CompactTerminalSelectors
