module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Scalar conjugation estimates for Lemma 7.6, paper lines 990–1005. -/

open Real

namespace Phi44.Proofs

/-- `cosh x - 1 ≤ x²/2 · e^{|x|}`. -/
private theorem coercive_cosh_le (x : ℝ) : cosh x - 1 ≤ x ^ 2 / 2 * exp |x| := by
  set t := |x| / 2
  have ht : 0 ≤ t := by positivity
  have hx : |x| = 2 * t := by simp [t]; ring
  have hc : cosh x = (exp (2 * t) + exp (-(2 * t))) / 2 := by
    rw [← cosh_abs, hx, cosh_eq]
  have hsq : cosh x - 1 = (exp t - exp (-t)) ^ 2 / 2 := by
    rw [hc]
    have h1 : exp (2 * t) = exp t ^ 2 := by rw [← exp_nat_mul]; ring_nf
    have h2 : exp (-(2 * t)) = exp (-t) ^ 2 := by rw [← exp_nat_mul]; ring_nf
    have h3 : exp t * exp (-t) = 1 := by rw [← exp_add]; simp
    rw [h1, h2]; nlinarith [h3]
  have hdiff : 0 ≤ exp t - exp (-t) := by
    have := exp_le_exp.2 (by linarith : -t ≤ t); linarith
  have hup : exp t - exp (-t) ≤ 2 * t * exp t := by
    have h := add_one_le_exp (-(2 * t))
    have h3 : exp t * exp (-t) = 1 := by rw [← exp_add]; simp
    have h4 : exp (-(2 * t)) = exp (-t) * exp (-t) := by rw [← exp_add]; ring_nf
    have hpos := exp_pos t
    nlinarith [exp_pos (-t)]
  rw [hsq, hx]
  have : (exp t - exp (-t)) ^ 2 ≤ (2 * t * exp t) ^ 2 := pow_le_pow_left₀ hdiff hup 2
  have h5 : exp (2 * t) = exp t ^ 2 := by rw [← exp_nat_mul]; ring_nf
  have hxx : x ^ 2 = (2 * t) ^ 2 := by rw [← sq_abs, hx]
  rw [hxx, h5]
  nlinarith [this]

private theorem log_sub_le_div {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    log p - log q ≤ (p - q) / q := by
  rw [← log_div hp.ne' hq.ne']
  have := log_le_sub_one_of_pos (div_pos hp hq)
  rw [sub_div, div_self hq.ne']
  exact this

/-- The logarithmic increment of `a = 1 + b/X` between `X = 1 + d_i` and `Y = 1 + d_l`,
with `|X - Y| ≤ N`: `|log a_i - log a_l| ≤ N (1 + N)/X`. -/
private theorem abs_log_a_sub_le {b X Y N : ℝ} (hb : 0 < b) (hX : 1 ≤ X) (hY : 1 ≤ Y)
    (hN : |X - Y| ≤ N) :
    |log (1 + b / X) - log (1 + b / Y)| ≤ N * (1 + N) / X := by
  have hX0 : 0 < X := by linarith
  have hY0 : 0 < Y := by linarith
  have hp : 0 < 1 + b / X := by positivity
  have hq : 0 < 1 + b / Y := by positivity
  have hN0 : 0 ≤ N := (abs_nonneg _).trans hN
  obtain ⟨hN1, hN2⟩ := abs_le.1 hN
  rw [abs_le]
  constructor
  · -- `log q - log p ≤ (q - p)/p ≤ N(1+N)/X`
    have h := log_sub_le_div hq hp
    have : (1 + b / Y - (1 + b / X)) / (1 + b / X) ≤ N * (1 + N) / X := by
      rw [div_le_div_iff₀ hp hX0]
      have e : (1 + b / Y - (1 + b / X)) * X = b * (X - Y) / Y := by field_simp; ring
      have e2 : N * (1 + N) * (1 + b / X) = N * (1 + N) + N * (1 + N) * b / X := by
        field_simp
      rw [e, e2]
      have h1 : b * (X - Y) / Y ≤ b * N / Y := by
        apply div_le_div_of_nonneg_right _ hY0.le; nlinarith
      have h2 : b * N / Y ≤ N * (1 + N) * b / X := by
        rw [div_le_div_iff₀ hY0 hX0]
        have : X ≤ (1 + N) * Y := by nlinarith
        nlinarith [mul_nonneg hb.le hN0]
      have h3 : 0 ≤ N * (1 + N) := by positivity
      linarith
    linarith
  · have h := log_sub_le_div hp hq
    have : (1 + b / X - (1 + b / Y)) / (1 + b / Y) ≤ N * (1 + N) / X := by
      rw [div_le_div_iff₀ hq hX0]
      have e : (1 + b / X - (1 + b / Y)) * X = b * (Y - X) / Y := by field_simp; ring
      rw [e]
      have h1 : b * (Y - X) / Y ≤ b * N / Y := by
        apply div_le_div_of_nonneg_right _ hY0.le; nlinarith
      have h2 : b * N / Y ≤ N * (1 + N) * (1 + b / Y) := by
        have : N * (1 + N) * (1 + b / Y) = N * (1 + N) + N * (1 + N) * b / Y := by field_simp
        rw [this]
        have : b * N / Y ≤ N * (1 + N) * b / Y := by
          apply div_le_div_of_nonneg_right _ hY0.le; nlinarith [mul_nonneg hb.le hN0]
        have : 0 ≤ N * (1 + N) := by positivity
        linarith
      linarith
    linarith

/-- The ratio bound `a_i ≤ (1 + N) a_l` for `a = 1 + b/X`, `|X - Y| ≤ N`. -/
private theorem a_le_mul {b X Y N : ℝ} (hb : 0 < b) (hX : 1 ≤ X) (hY : 1 ≤ Y) (hN : |X - Y| ≤ N) :
    1 + b / X ≤ (1 + N) * (1 + b / Y) := by
  have hX0 : 0 < X := by linarith
  have hY0 : 0 < Y := by linarith
  have hN0 : 0 ≤ N := (abs_nonneg _).trans hN
  have hYX : Y ≤ (1 + N) * X := by have := (abs_le.1 hN).1; nlinarith
  have : b / X ≤ (1 + N) * (b / Y) := by
    rw [mul_div_assoc', div_le_div_iff₀ hX0 hY0]; nlinarith
  nlinarith

/-- The conjugation cost at distance `N`:
`cosh(Δψ + s Δlog a) - 1 ≤ e^{m₁N/b} (1+N)^5 (m₁²/b² + s²/X²)` with `X = 1 + d_i`. -/
public theorem coercive_cost_far {m₁ s b N X Y Δψ : ℝ} (hb : 0 < b) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (hX : 1 ≤ X) (hY : 1 ≤ Y) (hN : |X - Y| ≤ N) (hψ : |Δψ| ≤ m₁ / b * N) :
    cosh (Δψ + s * (log (1 + b / X) - log (1 + b / Y))) - 1 ≤
      exp (m₁ / b * N) * (1 + N) ^ 5 * ((m₁ / b) ^ 2 + s ^ 2 / X ^ 2) := by
  set L := log (1 + b / X) - log (1 + b / Y)
  have hN0 : 0 ≤ N := (abs_nonneg _).trans hN
  have hX0 : 0 < X := by linarith
  have hL : |L| ≤ N * (1 + N) / X := abs_log_a_sub_le hb hX hY hN
  have hp : 0 < 1 + b / X := by positivity
  have hq : 0 < 1 + b / Y := by positivity
  have heL : exp |L| ≤ 1 + N := by
    have r1 := a_le_mul hb hX hY hN
    have r2 := a_le_mul (N := N) hb hY hX (by rw [abs_sub_comm]; exact hN)
    rcases le_total 0 L with h | h
    · rw [abs_of_nonneg h, exp_sub, exp_log hp, exp_log hq, div_le_iff₀ hq]; linarith
    · rw [abs_of_nonpos h, neg_sub, exp_sub, exp_log hp, exp_log hq, div_le_iff₀ hp]; linarith
  set x := Δψ + s * L
  have hx : |x| ≤ m₁ / b * N + |L| := by
    refine (abs_add_le _ _).trans (add_le_add hψ ?_)
    rw [abs_mul, abs_of_nonneg hs0]
    exact mul_le_of_le_one_left (abs_nonneg _) hs1
  have hex : exp |x| ≤ exp (m₁ / b * N) * (1 + N) := by
    calc exp |x| ≤ exp (m₁ / b * N + |L|) := exp_le_exp.2 hx
      _ = exp (m₁ / b * N) * exp |L| := exp_add _ _
      _ ≤ exp (m₁ / b * N) * (1 + N) := by gcongr
  have hx2 : x ^ 2 ≤ 2 * ((m₁ / b) ^ 2 * N ^ 2) + 2 * (s ^ 2 * (N ^ 2 * (1 + N) ^ 2 / X ^ 2)) := by
    have h1 : Δψ ^ 2 ≤ (m₁ / b) ^ 2 * N ^ 2 := by
      rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hψ 2
    have h2 : L ^ 2 ≤ N ^ 2 * (1 + N) ^ 2 / X ^ 2 := by
      rw [← sq_abs, ← mul_pow, ← div_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hL 2
    have h3 : (s * L) ^ 2 ≤ s ^ 2 * (N ^ 2 * (1 + N) ^ 2 / X ^ 2) := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    nlinarith [sq_nonneg (Δψ - s * L)]
  have hc := coercive_cosh_le x
  have hE0 : 0 < exp (m₁ / b * N) := exp_pos _
  have hpow1 : N ^ 2 * (1 + N) ≤ (1 + N) ^ 5 := by
    have : N ^ 2 ≤ (1 + N) ^ 4 := by
      calc N ^ 2 ≤ (1 + N) ^ 2 := by gcongr; linarith
        _ ≤ (1 + N) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc N ^ 2 * (1 + N) ≤ (1 + N) ^ 4 * (1 + N) := by gcongr
      _ = (1 + N) ^ 5 := by ring
  have hpow2 : N ^ 2 * (1 + N) ^ 2 * (1 + N) ≤ (1 + N) ^ 5 := by
    have : N ^ 2 ≤ (1 + N) ^ 2 := by gcongr; linarith
    calc N ^ 2 * (1 + N) ^ 2 * (1 + N) ≤ (1 + N) ^ 2 * (1 + N) ^ 2 * (1 + N) := by gcongr
      _ = (1 + N) ^ 5 := by ring
  calc cosh x - 1 ≤ x ^ 2 / 2 * exp |x| := hc
    _ ≤ ((m₁ / b) ^ 2 * N ^ 2 + s ^ 2 * (N ^ 2 * (1 + N) ^ 2 / X ^ 2)) *
          (exp (m₁ / b * N) * (1 + N)) :=
        mul_le_mul (by linarith) hex (exp_pos _).le (by positivity)
    _ = exp (m₁ / b * N) * ((m₁ / b) ^ 2 * (N ^ 2 * (1 + N)) +
          s ^ 2 / X ^ 2 * (N ^ 2 * (1 + N) ^ 2 * (1 + N))) := by ring
    _ ≤ exp (m₁ / b * N) * ((m₁ / b) ^ 2 * (1 + N) ^ 5 + s ^ 2 / X ^ 2 * (1 + N) ^ 5) := by
        gcongr
    _ = exp (m₁ / b * N) * (1 + N) ^ 5 * ((m₁ / b) ^ 2 + s ^ 2 / X ^ 2) := by ring


/-- An exponential increment controls the difference of the two normalization factors. -/
public theorem coercive_exp_sub_one_abs (x : ℝ) : |exp x - 1| ≤ |x| * exp |x| := by
  by_cases hx : 0 ≤ x
  · have he : 1 ≤ exp x := by simpa using exp_le_exp.mpr hx
    rw [abs_of_nonneg (sub_nonneg.mpr he), abs_of_nonneg hx]
    have hn := add_one_le_exp (-x)
    rw [exp_neg] at hn
    have := mul_le_mul_of_nonneg_right hn (exp_nonneg x)
    rw [add_mul, inv_mul_cancel₀ (exp_ne_zero x)] at this
    linarith
  · have hx' := le_of_not_ge hx
    have he : exp x ≤ 1 := by simpa using exp_le_exp.mpr hx'
    rw [abs_of_nonpos (sub_nonpos.mpr he), abs_of_nonpos hx']
    have h := add_one_le_exp x
    have hp : 1 ≤ exp (-x) := by simpa using exp_le_exp.mpr (neg_nonneg.mpr hx')
    have := mul_le_mul_of_nonneg_left hp (neg_nonneg.mpr hx')
    linarith

/-- On a block, use the value of the exponential factor at its centre for normalization. -/
public theorem coercive_block_err {a p c s : ℝ} (ha : 1 ≤ a)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1 / 2)
    (hp : |p| ≤ c) :
    |exp (p + s * log a) - 1| ≤ 2 * exp 1 * (c + s) * a ∧
    |exp (-(p + s * log a)) - 1| ≤ 2 * exp 1 * (c + s) * a := by
  have ha0 : 0 < a := by linarith
  have hl : 0 ≤ log a := log_nonneg ha
  have hsqrt : 1 ≤ sqrt a := by simpa using sqrt_le_sqrt ha
  have hsqrt0 : 0 ≤ sqrt a := sqrt_nonneg a
  have hsqsqrt : sqrt a ^ 2 = a := sq_sqrt ha0.le
  have hehalf : exp (log a / 2) = sqrt a := by
    rw [← log_sqrt ha0.le, exp_log (sqrt_pos.2 ha0)]
  have hlog : log a ≤ 2 * sqrt a := by
    have h := log_le_sub_one_of_pos (sqrt_pos.2 ha0)
    rw [log_sqrt ha0.le] at h
    linarith
  have habs : |p + s * log a| ≤ c + s * log a := by
    refine (abs_add_le ..).trans ?_
    rw [abs_of_nonneg (mul_nonneg hs hl)]
    exact add_le_add_left hp _
  have hlin : |p + s * log a| ≤ 2 * (c + s) * sqrt a := by
    calc
      _ ≤ c + s * log a := habs
      _ ≤ c * sqrt a + s * (2 * sqrt a) :=
        add_le_add (le_mul_of_one_le_right hc hsqrt) (mul_le_mul_of_nonneg_left hlog hs)
      _ ≤ _ := by nlinarith only [mul_nonneg hc hsqrt0]
  have he : exp |p + s * log a| ≤ exp 1 * sqrt a := by
    rw [← hehalf, ← exp_add]
    apply exp_le_exp.mpr
    linarith only [habs, hc1, mul_le_mul_of_nonneg_right hs1 hl]
  have hh : |p + s * log a| * exp |p + s * log a| ≤
      2 * exp 1 * (c + s) * a := by
    calc
      _ ≤ (2 * (c + s) * sqrt a) * (exp 1 * sqrt a) :=
        mul_le_mul hlin he (exp_nonneg _) (by positivity)
      _ = _ := by linear_combination 2 * exp 1 * (c + s) * hsqsqrt
  refine ⟨(coercive_exp_sub_one_abs _).trans hh, (coercive_exp_sub_one_abs _).trans ?_⟩
  rwa [abs_neg]

end Phi44.Proofs
