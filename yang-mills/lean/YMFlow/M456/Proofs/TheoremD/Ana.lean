module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
import YMFlow.Lib.Gaussian.Gaussian05

/-!
# Theorem D: the scalar estimates (13:59, 13:68, 13:70, 13:74)

`α = β_m` and `a = ā_m` with `|a - α| ≤ C₀`; `B = log (1 + C₀)`, so that `log a` and `log α` differ by at
most `B`. No lower bound on `α` beyond `3` is needed.
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.TheoremD

/-- `log a ≤ log α + log (1 + C₀)` and conversely (13:59, "comparable"). -/
theorem log_le_of_abs_sub_le {a α C₀ : ℝ} (ha : 3 ≤ a) (hα : 3 ≤ α) (hC : 0 ≤ C₀) (h : |a - α| ≤ C₀) :
    a ≤ (1 + C₀) * α ∧ Real.log a ≤ Real.log α + Real.log (1 + C₀) := by
  have h1 : a ≤ (1 + C₀) * α := by nlinarith [(abs_le.1 h).2]
  refine ⟨h1, ?_⟩
  have := Real.log_le_log (by linarith) h1
  rwa [Real.log_mul (by linarith) (by linarith), add_comm] at this

/-- The exponent of (e.tail) at `t = α^{-1/2} log α` (13:68): `c α min{t², τt} ≥ c min{1, c_K/e} (log α)²`. -/
theorem tail_exponent {α τ cT cK : ℝ} (hα : 3 ≤ α) (hcT : 0 ≤ cT) (hcK : 0 ≤ cK)
    (hτ : cK ≤ τ * α ^ (1 / 2 : ℝ) * Real.exp (-(Real.log (Real.log α) ^ 2))) :
    cT * min 1 (cK * Real.exp (-1)) * Real.log α ^ 2 ≤
      cT * α * min ((Real.log α / Real.sqrt α) ^ 2) (τ * (Real.log α / Real.sqrt α)) := by
  have hα0 : 0 < α := by linarith
  set lam := Real.log α with hlam
  have hl : 1 ≤ lam := Lib.Gaussian.one_le_log hα
  set r := Real.sqrt α with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hα0
  have hrr : r * r = α := Real.mul_self_sqrt hα0.le
  rw [← Real.sqrt_eq_rpow] at hτ
  have h1 : cK * Real.exp (Real.log lam ^ 2) ≤ τ * r := by
    have := mul_le_mul_of_nonneg_right hτ (Real.exp_pos (Real.log lam ^ 2)).le
    rwa [mul_assoc (τ * r), ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
  have h2 : Real.exp (-1) * lam ≤ Real.exp (Real.log lam ^ 2) := by
    calc Real.exp (-1) * lam = Real.exp (-1 + Real.log lam) := by
          rw [Real.exp_add, Real.exp_log (by linarith)]
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith [sq_nonneg (Real.log lam - 1 / 2)])
  have h3 : cK * Real.exp (-1) * lam ≤ τ * r := by
    refine le_trans ?_ h1
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 hcK
  have e1 : α * (lam / r) ^ 2 = lam ^ 2 := by
    rw [← hrr]; field_simp
  have e2 : α * (τ * (lam / r)) = τ * r * lam := by
    rw [← hrr]; field_simp
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hcT
  rw [mul_min_of_nonneg _ _ hα0.le, e1, e2]
  refine le_min ?_ ?_
  · exact mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _)
  · calc _ ≤ cK * Real.exp (-1) * lam ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      _ = cK * Real.exp (-1) * lam * lam := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by linarith)

/-- Polynomial factors against `exp(-c (log α)²)`. -/
theorem exp_gauss {k c l lam B : ℝ} (hc : 0 < c) (hl : 0 ≤ l) (h : l ≤ lam + B) :
    Real.exp (k * l) * Real.exp (-(c * lam ^ 2)) ≤
      Real.exp (c * B ^ 2 + k ^ 2 / c) * Real.exp (-(c / 4 * l ^ 2)) := by
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : l ^ 2 ≤ 2 * lam ^ 2 + 2 * B ^ 2 := by nlinarith [sq_nonneg (lam - B)]
  have h2 : k * l ≤ c / 4 * l ^ 2 + k ^ 2 / c := by
    have h3 : 0 ≤ (c / 2 * l - k) ^ 2 / c := by positivity
    have e : (c / 2 * l - k) ^ 2 / c = c / 4 * l ^ 2 + k ^ 2 / c - k * l := by field_simp; ring
    linarith
  nlinarith

/-- The probability of `𝒜₁` (13:68). -/
theorem prob_A1_le {s l lam B D S CT q : ℝ} (hs0 : 0 ≤ s) (hs : s + 1 ≤ 2 * Real.exp (D * l))
    (hS : 0 ≤ S) (hq : 0 < q) (hl : 0 ≤ l) (h1 : l ≤ lam + B) (h2 : lam ≤ l + B) (hlam : 0 ≤ lam) :
    (s + 1) ^ 4 * (S * Real.exp lam * (Real.exp (CT * lam) * Real.exp (-(q * lam ^ 2)))) ≤
      16 * S * Real.exp ((1 + |CT|) * B) *
        Real.exp (q * B ^ 2 + (4 * D + 1 + |CT|) ^ 2 / q) * Real.exp (-(q / 4 * l ^ 2)) := by
  have e1 : (s + 1) ^ 4 ≤ 16 * Real.exp (4 * D * l) := by
    calc (s + 1) ^ 4 ≤ (2 * Real.exp (D * l)) ^ 4 := pow_le_pow_left₀ (by linarith) hs 4
      _ = 16 * Real.exp (4 * D * l) := by
        rw [mul_pow, ← Real.exp_nat_mul]; norm_num; ring_nf
  have e2 : Real.exp lam * Real.exp (CT * lam) ≤
      Real.exp ((1 + |CT|) * B) * Real.exp ((1 + |CT|) * l) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right (le_abs_self CT) hlam
    have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 + |CT|)
    linarith
  calc _ = (s + 1) ^ 4 * S * (Real.exp lam * Real.exp (CT * lam)) * Real.exp (-(q * lam ^ 2)) := by ring
    _ ≤ 16 * Real.exp (4 * D * l) * S * (Real.exp ((1 + |CT|) * B) * Real.exp ((1 + |CT|) * l)) *
        Real.exp (-(q * lam ^ 2)) := by gcongr
    _ = 16 * S * Real.exp ((1 + |CT|) * B) *
        (Real.exp ((4 * D + 1 + |CT|) * l) * Real.exp (-(q * lam ^ 2))) := by
        rw [show (4 * D + 1 + |CT|) * l = 4 * D * l + (1 + |CT|) * l by ring, Real.exp_add]; ring
    _ ≤ 16 * S * Real.exp ((1 + |CT|) * B) *
        (Real.exp (q * B ^ 2 + (4 * D + 1 + |CT|) ^ 2 / q) * Real.exp (-(q / 4 * l ^ 2))) := by
        refine mul_le_mul_of_nonneg_left (exp_gauss hq hl h1) (by positivity)
    _ = _ := by ring

/-- The probability of `𝒜₂` (13:70), with the threshold `1/(ν+1)`, `ν = 4n(s+1)⁴`. -/
theorem prob_A2_le {s l lam B D n C4 q : ℝ} (hs0 : 0 ≤ s) (hs : s + 1 ≤ 2 * Real.exp (D * l))
    (hn : 0 ≤ n) (hq : 0 < q) (hq1 : q ≤ 1) (hl : 0 ≤ l) (h1 : l ≤ lam + B) (hlam : 1 ≤ lam) :
    (s + 1) ^ 4 * 4 * n * ((s + 1) ^ 4 * 4 * n *
        ((((s + 1) ^ 4 * 4 * n + 1)⁻¹)⁻¹ ^ 4 * (|C4| * Real.exp (-(lam ^ (4 : ℝ)))) ^ 4)) ≤
      (16 * (4 * n + 1)) ^ 6 * |C4| ^ 4 *
        Real.exp (q * B ^ 2 + (24 * D) ^ 2 / q) * Real.exp (-(q / 4 * l ^ 2)) := by
  set v := (s + 1) ^ 4 * 4 * n with hv
  have hv0 : 0 ≤ v := by positivity
  have h1s : 1 ≤ (s + 1) ^ 4 := one_le_pow₀ (by linarith)
  have e1 : v + 1 ≤ 16 * (4 * n + 1) * Real.exp (4 * D * l) := by
    have : (s + 1) ^ 4 ≤ 16 * Real.exp (4 * D * l) := by
      calc (s + 1) ^ 4 ≤ (2 * Real.exp (D * l)) ^ 4 := pow_le_pow_left₀ (by linarith) hs 4
        _ = 16 * Real.exp (4 * D * l) := by
          rw [mul_pow, ← Real.exp_nat_mul]; norm_num; ring_nf
    calc v + 1 ≤ (4 * n + 1) * (s + 1) ^ 4 := by rw [hv]; nlinarith
      _ ≤ (4 * n + 1) * (16 * Real.exp (4 * D * l)) := by gcongr
      _ = _ := by ring
  have e2 : Real.exp (-(lam ^ (4 : ℝ))) ^ 4 ≤ Real.exp (-(q * lam ^ 2)) := by
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have h4 : lam ^ 2 ≤ lam ^ (4 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le hlam (by norm_num : (2 : ℝ) ≤ 4)
      simpa using this
    have h5 : q * lam ^ 2 ≤ lam ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hq1
    have h6 := sq_nonneg lam
    push_cast
    linarith
  rw [inv_inv]
  calc v * (v * ((v + 1) ^ 4 * (|C4| * Real.exp (-(lam ^ (4 : ℝ)))) ^ 4))
      ≤ (v + 1) * ((v + 1) * ((v + 1) ^ 4 * (|C4| * Real.exp (-(lam ^ (4 : ℝ)))) ^ 4)) := by
        gcongr <;> linarith
    _ = (v + 1) ^ 6 * |C4| ^ 4 * Real.exp (-(lam ^ (4 : ℝ))) ^ 4 := by ring
    _ ≤ (16 * (4 * n + 1) * Real.exp (4 * D * l)) ^ 6 * |C4| ^ 4 * Real.exp (-(q * lam ^ 2)) := by
        gcongr
    _ = (16 * (4 * n + 1)) ^ 6 * |C4| ^ 4 *
        (Real.exp (24 * D * l) * Real.exp (-(q * lam ^ 2))) := by
        rw [mul_pow _ (Real.exp _) 6, ← Real.exp_nat_mul,
          show ((6 : ℕ) : ℝ) * (4 * D * l) = 24 * D * l by push_cast; ring]
        ring
    _ ≤ (16 * (4 * n + 1)) ^ 6 * |C4| ^ 4 *
        (Real.exp (q * B ^ 2 + (24 * D) ^ 2 / q) * Real.exp (-(q / 4 * l ^ 2))) := by
        refine mul_le_mul_of_nonneg_left (exp_gauss hq hl h1) (by positivity)
    _ = _ := by ring

/-- From the bound `C(1 + √α log α)` of the sums to (13:60-63) divided by `ā_m`. -/
theorem norm_bound {a α C₀ X u v : ℝ} (ha : 3 ≤ a) (hα : 3 ≤ α) (hC : 0 ≤ C₀) (h : |a - α| ≤ C₀)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hX : X ≤ u + v * (Real.sqrt α * Real.log α)) :
    a⁻¹ * X ≤ (u + v * (Real.sqrt (1 + C₀) * (1 + Real.log (1 + C₀)))) * Real.log a / Real.sqrt a := by
  have ha0 : 0 < a := by linarith
  obtain ⟨h1, h2⟩ := log_le_of_abs_sub_le hα ha hC (by rwa [abs_sub_comm])
  have hl := Lib.Gaussian.one_le_log ha
  have hB : 0 ≤ Real.log (1 + C₀) := Real.log_nonneg (by linarith)
  have hr0 : 0 < Real.sqrt a := Real.sqrt_pos.2 ha0
  have hr1 : 1 ≤ Real.sqrt a := Real.one_le_sqrt.2 (by linarith)
  have e1 : Real.sqrt α ≤ Real.sqrt (1 + C₀) * Real.sqrt a := by
    rw [← Real.sqrt_mul (by linarith)]
    exact Real.sqrt_le_sqrt h1
  have e2 : Real.log α ≤ (1 + Real.log (1 + C₀)) * Real.log a := by nlinarith
  have e3 : Real.sqrt α * Real.log α ≤ Real.sqrt (1 + C₀) * Real.sqrt a *
      ((1 + Real.log (1 + C₀)) * Real.log a) :=
    mul_le_mul e1 e2 (by linarith [Lib.Gaussian.one_le_log hα]) (by positivity)
  have e4 : 1 ≤ Real.sqrt a * Real.log a := by nlinarith
  have e5 : X ≤ (u + v * (Real.sqrt (1 + C₀) * (1 + Real.log (1 + C₀)))) *
      (Real.sqrt a * Real.log a) := by
    calc X ≤ u * 1 + v * (Real.sqrt α * Real.log α) := by rwa [mul_one]
      _ ≤ u * (Real.sqrt a * Real.log a) + v * (Real.sqrt (1 + C₀) * Real.sqrt a *
          ((1 + Real.log (1 + C₀)) * Real.log a)) := by gcongr
      _ = _ := by ring
  refine (mul_le_mul_of_nonneg_left e5 (inv_nonneg.2 ha0.le)).trans (le_of_eq ?_)
  have hrr : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha0.le
  rw [eq_div_iff hr0.ne']
  calc _ = a⁻¹ * (Real.sqrt a * Real.sqrt a) *
        ((u + v * (Real.sqrt (1 + C₀) * (1 + Real.log (1 + C₀)))) * Real.log a) := by ring
    _ = _ := by rw [hrr, inv_mul_cancel₀ ha0.ne', one_mul]

end YMFlow.M456.Proofs.TheoremD
