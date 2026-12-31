module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The two integrals in the proof of Theorem E

Paper `paper/phi44eps.tex`, lines 5426–5442. The responses `θ` are bounded by powers `(R/r)^{1/ν ∓ η}` (e.therm.growth).

* `exit_timing`: the bounds inserted in e.magn.timing, which compare `|t|` with a power of the exit length `R_t`.
* `heat_integral`: the bounds inserted in the integral of Proposition 14.5.
-/

public section

open MeasureTheory Set
open scoped Interval

namespace Phi44Eps.Proofs.Exponents

/-- An integral over `[0,t]`, `t` of either sign, of a function with a lower bound. -/
private theorem le_abs_integral {f : ℝ → ℝ} {t m : ℝ} (hf : ∀ s ∈ uIcc 0 t, m ≤ f s) (hi : IntervalIntegrable f volume 0 t) :
    |t| * m ≤ |∫ s in (0 : ℝ)..t, f s| := by
  rcases le_total 0 t with h | h
  · rw [uIcc_of_le h] at hf
    have h1 := intervalIntegral.integral_mono_on h intervalIntegrable_const hi hf
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
    rw [abs_of_nonneg h]
    exact h1.trans (le_abs_self _)
  · rw [uIcc_of_ge h] at hf
    have h1 := intervalIntegral.integral_mono_on h intervalIntegrable_const hi.symm hf
    rw [intervalIntegral.integral_const, zero_sub, smul_eq_mul] at h1
    rw [abs_of_nonpos h, intervalIntegral.integral_symm, abs_neg]
    exact h1.trans (le_abs_self _)

/-- The growth of the responses inserted in e.magn.timing (lines 5429–5432). -/
theorem exit_timing {θ : ℝ → ℝ → ℝ} {r R t a η c C B : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hη : 0 < η) (ha : 0 < a) (hB : 0 < B)
    (hθ : ∀ s ∈ uIcc 0 t, ∀ r' ∈ Icc r R, B⁻¹ * (R / r') ^ (a - η) ≤ θ s r' ∧ θ s r' ≤ B * (R / r') ^ (a + η))
    (i1 : IntervalIntegrable (fun s => θ s r) volume 0 t) (i2 : ∀ s ∈ uIcc 0 t, IntervalIntegrable (fun r' => θ s r' / r') volume r R)
    (h1 : |∫ s in (0 : ℝ)..t, θ s r| ≤ C) (h2 : c ≤ |∫ s in (0 : ℝ)..t, (θ s r + ∫ r' in r..R, θ s r' / r')|) :
    |t| * (B⁻¹ * (R / r) ^ (a - η)) ≤ C ∧ c ≤ |t| * (B * (1 + 1 / η) * (R / r) ^ (a + 2 * η)) := by
  have hR : 0 < R := hr.trans_le hrR
  have hq : 1 ≤ R / r := (one_le_div hr).2 hrR
  have hq0 : 0 < R / r := one_pos.trans_le hq
  have hrr : r ∈ Icc r R := ⟨le_rfl, hrR⟩
  refine ⟨(le_abs_integral (fun s hs => (hθ s hs r hrr).1) i1).trans h1, h2.trans ?_⟩
  have key : ∀ s ∈ Ι (0 : ℝ) t, ‖θ s r + ∫ r' in r..R, θ s r' / r'‖ ≤ B * (1 + 1 / η) * (R / r) ^ (a + 2 * η) := by
    intro s hs'
    have hs := uIoc_subset_uIcc hs'
    have hpos : ∀ r' ∈ Icc r R, 0 ≤ θ s r' := fun r' hr' => by
      have : 0 < r' := hr.trans_le hr'.1
      exact le_trans (by positivity) (hθ s hs r' hr').1
    have hI0 : 0 ≤ ∫ r' in r..R, θ s r' / r' := intervalIntegral.integral_nonneg hrR fun r' hr' => div_nonneg (hpos r' hr') (hr.le.trans hr'.1)
    have hinv : IntervalIntegrable (fun r' : ℝ => B * (R / r) ^ (a + η) * (1 / r')) volume r R := by
      refine (ContinuousOn.intervalIntegrable ?_).const_mul _
      rw [uIcc_of_le hrR]
      exact continuousOn_const.div continuousOn_id fun x hx => (hr.trans_le hx.1).ne'
    have hI : ∫ r' in r..R, θ s r' / r' ≤ B * (R / r) ^ (a + η) * Real.log (R / r) := by
      rw [← integral_one_div_of_pos hr hR, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hrR (i2 s hs) hinv fun r' hr' => ?_
      have h0 : 0 < r' := hr.trans_le hr'.1
      rw [div_eq_mul_one_div]
      refine mul_le_mul_of_nonneg_right ((hθ s hs r' hr').2.trans ?_) (by positivity)
      gcongr
      exact hr'.1
    have hlog : Real.log (R / r) ≤ (R / r) ^ η / η := Real.log_le_rpow_div hq0.le hη
    have e1 : (R / r) ^ (a + 2 * η) = (R / r) ^ (a + η) * (R / r) ^ η := by rw [← Real.rpow_add hq0]; ring_nf
    have hge : 1 ≤ (R / r) ^ η := Real.one_le_rpow hq hη.le
    have hp : 0 < (R / r) ^ (a + η) := Real.rpow_pos_of_pos hq0 _
    rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (hpos r hrr) hI0)]
    calc θ s r + ∫ r' in r..R, θ s r' / r' ≤ B * (R / r) ^ (a + η) + B * (R / r) ^ (a + η) * ((R / r) ^ η / η) :=
          add_le_add (hθ s hs r hrr).2 (hI.trans (mul_le_mul_of_nonneg_left hlog (by positivity)))
      _ ≤ B * (R / r) ^ (a + η) * (R / r) ^ η + B * (R / r) ^ (a + η) * ((R / r) ^ η / η) := by
          exact add_le_add (le_mul_of_one_le_right (by positivity) hge) le_rfl
      _ = B * (1 + 1 / η) * (R / r) ^ (a + 2 * η) := by rw [e1]; ring
  have h3 := intervalIntegral.norm_integral_le_of_norm_le_const key
  rw [Real.norm_eq_abs, sub_zero] at h3
  linarith

/-- The growth of the responses inserted in the integral of the specific heat (lines 5436–5440), for `2a - 3 > 2η`. -/
theorem heat_integral {r a η B : ℝ} (hr : 0 < r) (hη : 0 < η) (ha : 0 < 2 * a - 3 - 2 * η) (hB : 0 < B) :
    ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ (θ : ℝ → ℝ) (T : ℝ), 2 * r ≤ T →
      (∀ ρ ∈ Icc r T, B⁻¹ * (ρ / r) ^ (a - η) ≤ θ ρ ∧ θ ρ ≤ B * (ρ / r) ^ (a + η)) →
      IntervalIntegrable (fun ρ => ρ ^ (-(3 : ℝ)) * θ ρ ^ 2 / ρ) volume r T →
      c * T ^ (2 * a - 3 - 2 * η) ≤ ∫ ρ in r..T, ρ ^ (-(3 : ℝ)) * θ ρ ^ 2 / ρ ∧
      ∫ ρ in r..T, ρ ^ (-(3 : ℝ)) * θ ρ ^ 2 / ρ ≤ C * T ^ (2 * a - 3 + 2 * η) := by
  -- the square of the bound of `θ`, with the factor `ρ^{-4}`
  have hpow (A b : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : ρ ^ (-(3 : ℝ)) * (A * (ρ / r) ^ b) ^ 2 / ρ = (A * r ^ (-b)) ^ 2 * ρ ^ (2 * b - 4) := by
    have e1 : ρ ^ (2 * b - 4) = ρ ^ b * ρ ^ b * ρ ^ (-(3 : ℝ)) * ρ⁻¹ := by
      rw [← Real.rpow_neg_one ρ, ← Real.rpow_add hρ, ← Real.rpow_add hρ, ← Real.rpow_add hρ]
      ring_nf
    rw [e1, Real.div_rpow hρ.le hr.le, Real.rpow_neg hr.le]
    ring
  have hint {q T : ℝ} (hrT : r ≤ T) : IntervalIntegrable (fun ρ : ℝ => ρ ^ q) volume r T := by
    refine intervalIntegral.intervalIntegrable_rpow (Or.inr ?_)
    rw [uIcc_of_le hrT]
    exact fun h => absurd h.1 (not_le.2 hr)
  have hval {p T : ℝ} (hp : 0 < p) : ∫ ρ in r..T, ρ ^ (p - 1) = (T ^ p - r ^ p) / p := by
    rw [integral_rpow (Or.inl (by linarith)), sub_add_cancel]
  set p := 2 * a - 3 - 2 * η with hp
  set p' := 2 * a - 3 + 2 * η with hp'
  have hp'0 : 0 < p' := by linarith
  have h2 : (0 : ℝ) < 1 - (1 / 2) ^ p := sub_pos.2 (Real.rpow_lt_one (by norm_num) (by norm_num) ha)
  refine ⟨(B⁻¹ * r ^ (-(a - η))) ^ 2 * ((1 - (1 / 2) ^ p) / p), by positivity, (B * r ^ (-(a + η))) ^ 2 * (1 / p'), fun θ T hT hθ hi => ?_⟩
  have hrT : r ≤ T := by linarith
  have hT0 : 0 < T := hr.trans_le hrT
  constructor
  · have hr2 : r ^ p ≤ (1 / 2) ^ p * T ^ p := by
      rw [← Real.mul_rpow (by norm_num) hT0.le]
      exact Real.rpow_le_rpow hr.le (by linarith) ha.le
    calc (B⁻¹ * r ^ (-(a - η))) ^ 2 * ((1 - (1 / 2) ^ p) / p) * T ^ p
        = (B⁻¹ * r ^ (-(a - η))) ^ 2 * ((T ^ p - (1 / 2) ^ p * T ^ p) / p) := by ring
      _ ≤ (B⁻¹ * r ^ (-(a - η))) ^ 2 * ((T ^ p - r ^ p) / p) := by gcongr
      _ = ∫ ρ in r..T, (B⁻¹ * r ^ (-(a - η))) ^ 2 * ρ ^ (p - 1) := by rw [intervalIntegral.integral_const_mul, hval ha]
      _ ≤ _ := by
        refine intervalIntegral.integral_mono_on hrT ((hint hrT).const_mul _) hi fun ρ hρ => ?_
        have h0 : 0 < ρ := hr.trans_le hρ.1
        have e : p - 1 = 2 * (a - η) - 4 := by rw [hp]; ring
        rw [e, ← hpow _ _ h0]
        have := (hθ ρ hρ).1
        gcongr
  · calc _ ≤ ∫ ρ in r..T, (B * r ^ (-(a + η))) ^ 2 * ρ ^ (p' - 1) := by
          refine intervalIntegral.integral_mono_on hrT hi ((hint hrT).const_mul _) fun ρ hρ => ?_
          have h0 : 0 < ρ := hr.trans_le hρ.1
          have e : p' - 1 = 2 * (a + η) - 4 := by rw [hp']; ring
          rw [e, ← hpow _ _ h0]
          have h3 : 0 ≤ θ ρ := le_trans (by positivity) (hθ ρ hρ).1
          have := (hθ ρ hρ).2
          gcongr
      _ = (B * r ^ (-(a + η))) ^ 2 * ((T ^ p' - r ^ p') / p') := by rw [intervalIntegral.integral_const_mul, hval hp'0]
      _ ≤ (B * r ^ (-(a + η))) ^ 2 * (T ^ p' / p') := by
          have := Real.rpow_nonneg hr.le p'
          gcongr
          linarith
      _ = _ := by ring

end Phi44Eps.Proofs.Exponents
