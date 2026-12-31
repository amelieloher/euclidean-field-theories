module

public import SigmaModel.Statements.Obs.Scales
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Scalar large-scale estimates for the raw-tail log inputs (L1016–L1030, L7062–L7071). -/

public section

namespace SigmaModel.CountRawTail

open Filter

/-- Eventual domination of a logarithmic power by a positive power. -/
private theorem log_power (r a ε : ℝ) (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in atTop, Real.log h ^ r ≤ ε * h ^ a := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop r ha).def hε,
    eventually_gt_atTop (1 : ℝ)] with h hh h1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg h1.le) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans h1.le) _)] at hh
  exact hh

private theorem ceil_bounds {l : ℝ} (hl : 1 ≤ l) :
    l ^ 2 ≤ (⌈l ^ 2⌉₊ : ℝ) ∧ (⌈l ^ 2⌉₊ : ℝ) ≤ 2 * l ^ 2 := by
  exact ⟨Nat.le_ceil _, by linarith [Nat.ceil_lt_add_one (sq_nonneg l), sq_nonneg (l - 1)]⟩

/-- The three adjacent-scale comparisons, for a nonnegative increment. -/
private theorem ratio_bounds (K P γ : ℝ) (hK : 1 ≤ K) (hP : 0 ≤ P) (hγ : 0 ≤ γ) :
    ∀ᶠ h : ℝ in atTop,
      h + γ ≤ (1 + K⁻¹) * h ∧
      (⌈Real.log h ^ 2⌉₊ : ℝ) ≤ ⌈Real.log (h + γ) ^ 2⌉₊ ∧
      (⌈Real.log (h + γ) ^ 2⌉₊ : ℝ) ≤ (1 + K⁻¹) * ⌈Real.log h ^ 2⌉₊ ∧
      Real.log (h + γ) ^ P / √(h + γ) ≤ Real.log h ^ P / √h ∧
      Real.log h ^ P / √h ≤ (1 + K⁻¹) * (Real.log (h + γ) ^ P / √(h + γ)) := by
  filter_upwards [eventually_ge_atTop (max 2 (K * γ)),
    Real.tendsto_log_atTop.eventually_ge_atTop (max (4 * K) (2 * P))] with h hh hl
  have hK0 : 0 < K := by linarith
  have hh0 : 0 < h := by linarith [(le_max_left _ _).trans hh]
  have hh' : 0 < h + γ := by linarith
  have hratio : h + γ ≤ (1 + K⁻¹) * h := by
    have h : γ ≤ K⁻¹ * h := by
      apply (le_inv_mul_iff₀ hK0).2
      exact (le_max_right _ _).trans hh
    linarith
  let l := Real.log h
  let l' := Real.log (h + γ)
  have hlK : 4 * K ≤ l := (le_max_left _ _).trans hl
  have hlP : 2 * P ≤ l := (le_max_right _ _).trans hl
  have hl1 : 1 ≤ l := by linarith
  have hl0 : 0 < l := by linarith
  have hll : l ≤ l' := Real.log_le_log hh0 (by linarith)
  have hl'0 : 0 < l' := hl0.trans_le hll
  have hδ : l' - l ≤ γ / h := by
    have hx := Real.log_le_sub_one_of_pos (div_pos hh' hh0)
    rw [Real.log_div hh'.ne' hh0.ne'] at hx
    change l' - l ≤ γ / h
    convert hx using 1
    field_simp
    ring
  have hδ1 : γ / h ≤ 1 := by
    apply (div_le_one hh0).2
    exact (le_mul_of_one_le_left hγ hK).trans ((le_max_right _ _).trans hh)
  have hm : (⌈l ^ 2⌉₊ : ℝ) ≤ ⌈l' ^ 2⌉₊ := by
    exact_mod_cast Nat.ceil_mono (pow_le_pow_left₀ hl0.le hll 2)
  have hm' : (⌈l' ^ 2⌉₊ : ℝ) ≤ (1 + K⁻¹) * ⌈l ^ 2⌉₊ := by
    have h1 : l' ≤ l + 1 := by linarith
    have h2 : l' ^ 2 ≤ (l + 1) ^ 2 := pow_le_pow_left₀ hl'0.le h1 2
    have h3 : 4 * l ≤ K⁻¹ * l ^ 2 := by
      apply (le_inv_mul_iff₀ hK0).2
      nlinarith [mul_le_mul_of_nonneg_right hlK hl0.le]
    calc
      _ ≤ l' ^ 2 + 1 := (Nat.ceil_lt_add_one (sq_nonneg l')).le
      _ ≤ (l + 1) ^ 2 + 1 := by linarith
      _ ≤ l ^ 2 + 4 * l := by nlinarith
      _ ≤ (1 + K⁻¹) * l ^ 2 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
  have hu : l' ^ P / √(h + γ) ≤ l ^ P / √h := by
    have hlog : Real.log l' - Real.log l ≤ (l' - l) / l := by
      have hx := Real.log_le_sub_one_of_pos (div_pos hl'0 hl0)
      rw [Real.log_div hl'0.ne' hl0.ne'] at hx
      convert hx using 1
      field_simp
    have hprod : P * (Real.log l' - Real.log l) ≤ (l' - l) / 2 := by
      refine (mul_le_mul_of_nonneg_left hlog hP).trans ?_
      have h₁ : P / l ≤ 1 / 2 := (div_le_iff₀ hl0).2 (by linarith)
      calc P * ((l' - l) / l) = (P / l) * (l' - l) := by ring
        _ ≤ (1 / 2) * (l' - l) := mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hll)
        _ = _ := by ring
    apply (Real.log_le_log_iff (by positivity : 0 < l' ^ P / √(h + γ))
      (by positivity : 0 < l ^ P / √h)).1
    rw [Real.log_div (Real.rpow_pos_of_pos hl'0 _).ne' (Real.sqrt_pos.2 hh').ne',
      Real.log_div (Real.rpow_pos_of_pos hl0 _).ne' (Real.sqrt_pos.2 hh0).ne',
      Real.log_rpow hl'0, Real.log_rpow hl0, Real.log_sqrt hh'.le, Real.log_sqrt hh0.le]
    change P * Real.log l' - l' / 2 ≤ P * Real.log l - l / 2
    linarith
  have hu' : l ^ P / √h ≤ (1 + K⁻¹) * (l' ^ P / √(h + γ)) := by
    have hcoef : 1 ≤ 1 + K⁻¹ := le_add_of_nonneg_right (inv_nonneg.mpr hK0.le)
    have hroot : √(h + γ) ≤ (1 + K⁻¹) * √h := by
      apply (Real.sqrt_le_iff).2
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hh0.le]
      exact hratio.trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (K⁻¹ : ℝ)]) hh0.le)
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (Real.sqrt_pos.2 hh')).2
    rw [div_mul_eq_mul_div, div_le_iff₀ (Real.sqrt_pos.2 hh0)]
    calc l ^ P * √(h + γ) ≤ l' ^ P * ((1 + K⁻¹) * √h) :=
          mul_le_mul (Real.rpow_le_rpow hl0.le hll hP) hroot (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  exact ⟨hratio, hm, hm', hu, hu'⟩

/-- The two polynomial factors used in the scalar scale tests. -/
private theorem factor_bounds (l P K : ℝ) (s : ℕ) (hl : 1 ≤ l) (hK : 0 ≤ K) :
    let M : ℝ := ⌈l ^ 2⌉₊
    K * M ^ s ≤ (K * 2 ^ s) * l ^ (2 * (s : ℝ)) ∧
    K * M ^ s * (l ^ P) ^ s ≤ (K * 2 ^ s) * l ^ ((2 + P) * (s : ℝ)) := by
  intro M
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  have hM : M ≤ 2 * l ^ 2 := (ceil_bounds hl).2
  have hm : K * M ^ s ≤ (K * 2 ^ s) * l ^ (2 * (s : ℝ)) := calc
    _ ≤ K * (2 * l ^ 2) ^ s :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hM _) hK
    _ = _ := by
      rw [mul_pow, Real.rpow_mul hl0.le (2 : ℝ) (s : ℝ), Real.rpow_two,
        Real.rpow_natCast]
      ring
  refine ⟨hm, ?_⟩
  calc
    _ ≤ (K * 2 ^ s) * l ^ (2 * (s : ℝ)) * (l ^ P) ^ s :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast (l ^ P) s, ← Real.rpow_mul hl0.le,
        mul_assoc, ← Real.rpow_add hl0]
      congr 2
      ring

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

private theorem scalar_tails {h l M p K : ℝ} {s : ℕ} {P : ℝ}
    (hh : 0 < h) (hl : l = Real.log h) (hl1 : 1 ≤ l) (hK : 1 ≤ K)
    (hM : l ^ 2 ≤ M) (hM' : M ≤ 2 * l ^ 2) (hp : p = l ^ P) (hP : 8 ≤ P)
    (hlog : K * (s + K) ≤ l) (hlK : K ≤ l) (hlS : 4 * (s : ℝ) + 1 ≤ l) :
    Real.exp (-M / K) * K * h ^ s ≤ 1 ∧
    Real.exp (-p ^ (1 / 4 : ℝ)) * K * M ^ s * h ^ s ≤ 1 := by
  have hK0 : 0 < K := by linarith
  have hl0 : 0 < l := by linarith
  have hM0 : 0 < M := by nlinarith
  have hlogK : Real.log K ≤ K := Real.log_le_self hK0.le
  have hlogM : Real.log M ≤ 3 * l := calc
    _ ≤ Real.log (2 * l ^ 2) := Real.log_le_log hM0 hM'
    _ = Real.log 2 + 2 * Real.log l := by
      rw [Real.log_mul (by norm_num) (pow_ne_zero _ hl0.ne'), Real.log_pow]
      norm_num
    _ ≤ _ := by linarith [log_two_le_one, Real.log_le_self hl0.le]
  have hpow : l ^ 2 ≤ p ^ (1 / 4 : ℝ) := by
    rw [hp, ← Real.rpow_mul hl0.le, ← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hl1 (by linarith)
  have h1 : -(M / K) + Real.log K + s * l ≤ 0 := by
    have h2 : (s + K) * l ≤ M / K := by
      apply (le_div_iff₀ hK0).2
      nlinarith [mul_le_mul_of_nonneg_right hlog hl0.le]
    nlinarith [mul_le_mul_of_nonneg_left hl1 hK0.le]
  have h2 : -(p ^ (1 / 4 : ℝ)) + Real.log K + s * Real.log M + s * l ≤ 0 := by
    nlinarith [mul_le_mul_of_nonneg_left hlogM (Nat.cast_nonneg (α := ℝ) s),
      mul_le_mul_of_nonneg_right hlS hl0.le]
  constructor
  · have hpos : 0 < Real.exp (-M / K) * K * h ^ s := by positivity
    have h := (Real.log_le_iff_le_exp hpos).1 (show
        Real.log (Real.exp (-M / K) * K * h ^ s) ≤ 0 by
      rw [Real.log_mul (mul_ne_zero (Real.exp_ne_zero _) hK0.ne') (pow_ne_zero _ hh.ne'),
        Real.log_mul (Real.exp_ne_zero _) hK0.ne', Real.log_exp, Real.log_pow, ← hl, neg_div]
      exact h1)
    simpa only [Real.exp_zero] using h
  · have hpos : 0 < Real.exp (-p ^ (1 / 4 : ℝ)) * K * M ^ s * h ^ s := by positivity
    have h := (Real.log_le_iff_le_exp hpos).1 (show
        Real.log (Real.exp (-p ^ (1 / 4 : ℝ)) * K * M ^ s * h ^ s) ≤ 0 by
      rw [Real.log_mul (mul_ne_zero (mul_ne_zero (Real.exp_ne_zero _) hK0.ne')
          (pow_ne_zero _ hM0.ne')) (pow_ne_zero _ hh.ne'),
        Real.log_mul (mul_ne_zero (Real.exp_ne_zero _) hK0.ne') (pow_ne_zero _ hM0.ne'),
        Real.log_mul (Real.exp_ne_zero _) hK0.ne', Real.log_exp, Real.log_pow, Real.log_pow, ← hl]
      exact h2)
    simpa only [Real.exp_zero] using h

/-- The scalar tests at one height, uniformly once the height is large. -/
private theorem scalar_bounds (s : ℕ) (P D K : ℝ) (hK : 1 ≤ K)
    (hP : max 8 (2 * (s : ℝ) + 1) ≤ P) (hD : (2 + P) * s + 1 ≤ D) :
    ∀ᶠ h : ℝ in atTop,
      let l := Real.log h
      let M : ℝ := ⌈l ^ 2⌉₊
      let p := l ^ P
      let u := p / √h
      let δ := l ^ D / h ^ 3
      K ≤ h ∧ K ≤ l ∧ K * M ^ s ≤ p ∧ K * M ^ s * p ^ s * u ≤ 1 ∧
      K * Real.log (2 / u) ≤ M ∧ Real.exp (-M / K) * K * h ^ s ≤ 1 ∧
      Real.exp (-p ^ (1 / 4 : ℝ)) * K * M ^ s * h ^ s ≤ 1 ∧
      K * (Real.log M + 1) + K * p ^ (1 / 4 : ℝ) ≤ p ∧
      K * M ^ s * p ^ s * (h ^ 3)⁻¹ ≤ δ ∧ K * M ^ s * p ^ s * δ * h ^ 2 ≤ 1 := by
  let C := K * 2 ^ s
  let R := (2 + P) * (s : ℝ)
  have hK0 : 0 < K := by linarith
  have hC0 : 0 < C := by dsimp [C]; positivity
  have hP8 : 8 ≤ P := (le_max_left _ _).trans hP
  have hPs : 2 * (s : ℝ) + 1 ≤ P := (le_max_right _ _).trans hP
  filter_upwards [eventually_ge_atTop K,
    Real.tendsto_log_atTop.eventually_ge_atTop
      (8 * K + K * (s + K) + 4 * s + C + 10),
    log_power (R + P) (1 / 2) C⁻¹ (by norm_num) (inv_pos.mpr hC0),
    log_power (R + D) 1 C⁻¹ one_pos (inv_pos.mpr hC0)] with h hh hl hs hd
  intro l M p u δ
  have hl0 : 0 < l := by change 0 < Real.log h; nlinarith
  have hl1 : 1 ≤ l := by change 1 ≤ Real.log h; nlinarith
  have hlC : C ≤ l := by change C ≤ Real.log h; nlinarith
  have hlK : K ≤ l := by change K ≤ Real.log h; nlinarith
  have hl8 : 8 * K ≤ l := by change 8 * K ≤ Real.log h; nlinarith
  have hlT : K * (s + K) ≤ l := by change _ ≤ Real.log h; nlinarith
  have hlS : 4 * (s : ℝ) + 1 ≤ l := by change _ ≤ Real.log h; nlinarith
  have hh0 : 0 < h := hK0.trans_le hh
  have hp1 : 1 ≤ p := Real.one_le_rpow hl1 (by linarith)
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hu0 : 0 < u := div_pos hp0 (Real.sqrt_pos.2 hh0)
  obtain ⟨hM, hM'⟩ := ceil_bounds hl1
  have hM0 : 0 < M := by change 0 < (⌈l ^ 2⌉₊ : ℝ); nlinarith
  obtain ⟨hfac, hfac'⟩ := factor_bounds l P K s hl1 hK0.le
  change K * M ^ s ≤ C * l ^ (2 * (s : ℝ)) at hfac
  change K * M ^ s * p ^ s ≤ C * l ^ R at hfac'
  have hwin : K * M ^ s ≤ p := calc
    _ ≤ C * l ^ (2 * (s : ℝ)) := hfac
    _ ≤ l * l ^ (2 * (s : ℝ)) := mul_le_mul_of_nonneg_right hlC (by positivity)
    _ = l ^ (2 * (s : ℝ) + 1) := by rw [Real.rpow_add hl0, Real.rpow_one]; ring
    _ ≤ p := Real.rpow_le_rpow_of_exponent_le hl1 hPs
  have hsmall : K * M ^ s * p ^ s * u ≤ 1 := by
    change l ^ (R + P) ≤ C⁻¹ * h ^ (1 / 2 : ℝ) at hs
    change K * M ^ s * p ^ s * (p / √h) ≤ 1
    rw [← mul_div_assoc, div_le_one (Real.sqrt_pos.2 hh0)]
    calc
      _ ≤ C * l ^ R * p := mul_le_mul_of_nonneg_right hfac' hp0.le
      _ = C * l ^ (R + P) := by
        rw [Real.rpow_add hl0]
        change C * l ^ R * l ^ P = C * (l ^ R * l ^ P)
        ring
      _ ≤ C * (C⁻¹ * h ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hs hC0.le
      _ = √h := by rw [← mul_assoc, mul_inv_cancel₀ hC0.ne', one_mul, Real.sqrt_eq_rpow]
  have hmask : K * Real.log (2 / u) ≤ M := by
    have hlogu : Real.log (2 / u) ≤ 1 + l / 2 := by
      change Real.log (2 / (p / √h)) ≤ _
      rw [Real.log_div (by norm_num) hu0.ne', Real.log_div hp0.ne'
        (Real.sqrt_pos.2 hh0).ne', Real.log_sqrt hh0.le]
      linarith [log_two_le_one, Real.log_nonneg hp1]
    exact (mul_le_mul_of_nonneg_left hlogu hK0.le).trans (by
      change K * (1 + l / 2) ≤ M
      nlinarith [mul_le_mul_of_nonneg_right hlK hl0.le])
  obtain ⟨htail, hweight⟩ := scalar_tails hh0 (show l = Real.log h from rfl)
    hl1 hK hM hM' (show p = l ^ P from rfl) hP8 hlT hlK hlS
  have hcost : K * (Real.log M + 1) + K * p ^ (1 / 4 : ℝ) ≤ p := by
    have hlogM : Real.log M ≤ 3 * l := calc
      _ ≤ Real.log (2 * l ^ 2) := Real.log_le_log hM0 hM'
      _ = Real.log 2 + 2 * Real.log l := by
        rw [Real.log_mul (by norm_num) (pow_ne_zero _ hl0.ne'), Real.log_pow]
        norm_num
      _ ≤ _ := by linarith [log_two_le_one, Real.log_le_self hl0.le]
    have h₂ : l ^ 2 ≤ p := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hl1 (by linarith)
    have h₃ : p ^ (1 / 4 : ℝ) ≤ l ^ (P - 1) := by
      change (l ^ P) ^ (1 / 4 : ℝ) ≤ _
      rw [← Real.rpow_mul hl0.le]
      exact Real.rpow_le_rpow_of_exponent_le hl1 (by linarith)
    have h₄ : K * (Real.log M + 1) ≤ p / 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hlogM hK0.le,
        mul_le_mul_of_nonneg_right hl8 hl0.le]
    have h₅ : K * p ^ (1 / 4 : ℝ) ≤ p / 2 := by
      calc
        _ ≤ K * l ^ (P - 1) := mul_le_mul_of_nonneg_left h₃ hK0.le
        _ ≤ (l / 2) * l ^ (P - 1) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = p / 2 := by
          have he : l * l ^ (P - 1) = p := by
            calc l * l ^ (P - 1) = l ^ (1 : ℝ) * l ^ (P - 1) := by
                  rw [Real.rpow_one]
              _ = p := by
                change l ^ (1 : ℝ) * l ^ (P - 1) = l ^ P
                rw [← Real.rpow_add hl0, show 1 + (P - 1) = P by ring]
          rw [div_mul_eq_mul_div, he]
    linarith
  have herr : K * M ^ s * p ^ s * (h ^ 3)⁻¹ ≤ δ := by
    have hbound : K * M ^ s * p ^ s ≤ l ^ D := calc
      _ ≤ C * l ^ R := hfac'
      _ ≤ l * l ^ R := mul_le_mul_of_nonneg_right hlC (by positivity)
      _ = l ^ (R + 1) := by rw [Real.rpow_add hl0, Real.rpow_one]; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hl1 hD
    exact (mul_le_mul_of_nonneg_right hbound (by positivity)).trans_eq (div_eq_mul_inv _ _).symm
  have hdelta : K * M ^ s * p ^ s * δ * h ^ 2 ≤ 1 := by
    change l ^ (R + D) ≤ C⁻¹ * h ^ (1 : ℝ) at hd
    rw [Real.rpow_one] at hd
    have hprod : K * M ^ s * p ^ s * l ^ D ≤ h := calc
      _ ≤ C * l ^ R * l ^ D := mul_le_mul_of_nonneg_right hfac' (by positivity)
      _ = C * l ^ (R + D) := by rw [Real.rpow_add hl0]; ring
      _ ≤ C * (C⁻¹ * h) := mul_le_mul_of_nonneg_left hd hC0.le
      _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hC0.ne', one_mul]
    change K * M ^ s * p ^ s * (l ^ D / h ^ 3) * h ^ 2 ≤ 1
    rw [show K * M ^ s * p ^ s * (l ^ D / h ^ 3) * h ^ 2 =
      (K * M ^ s * p ^ s * l ^ D) / h by field_simp]
    exact (div_le_one hh0).2 hprod
  exact ⟨hh, hlK, hwin, hsmall, hmask, htail, hweight, hcost, herr, hdelta⟩

/-- The common scale estimate, L1016–L1030. This suffices for the open log inputs. -/
theorem scaleInput : LargeScales.Stmt := by
  intro s
  refine ⟨max 8 (2 * (s : ℝ) + 1), fun P hP => ⟨(2 + P) * s + 1, ?_⟩⟩
  intro D hD n L hn hL K hK
  have hγ : 0 ≤ stiffGamma n L := by
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hl : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
    unfold stiffGamma
    exact div_nonneg (mul_nonneg (by linarith) hl) (by positivity)
  have hP0 : 0 ≤ P := by linarith [(le_max_left _ _).trans hP]
  obtain ⟨H₀, hH₀⟩ := eventually_atTop.1
    ((ratio_bounds K P (stiffGamma n L) hK hP0 hγ).and (scalar_bounds s P D K hK hP hD))
  refine ⟨max H₀ K, fun H hH => ?_⟩
  have hbase : K ≤ H := (le_max_right _ _).trans hH
  have h : ∀ k, H₀ ≤ stepH n L H k := by
    intro k
    unfold stepH
    linarith [(le_max_left _ _).trans hH, mul_nonneg hγ (Nat.cast_nonneg (α := ℝ) k)]
  have hshift (k : ℕ) : stepH n L H (k + 1) = stepH n L H k + stiffGamma n L := by
    unfold stepH
    push_cast
    ring
  refine ⟨hbase, fun k => (hH₀ _ (h k)).2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    simpa only [hshift] using (hH₀ _ (h k)).1.1
  · intro k
    simpa only [stepM, hshift] using
      ⟨(hH₀ _ (h k)).1.2.1, (hH₀ _ (h k)).1.2.2.1⟩
  · intro k
    simpa only [stepU, stepP, hshift] using (hH₀ _ (h k)).1.2.2.2
  all_goals
    intro k
    dsimp [stepM, stepP, stepU, stepW, stepDelta]
    obtain ⟨_, _, hw, hs, hm, ht, hweight, hc, he, hd⟩ := (hH₀ _ (h k)).2
    first | exact hw | exact hs | exact hm | exact ht | exact hweight | exact hc | exact he |
      exact hd

end SigmaModel.CountRawTail

