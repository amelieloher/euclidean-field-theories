module

public import Phi44.Proofs.S7.Ref.ComplexFactor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The scaled complex dispersion and the noncentral alias denominators

Paper line 665. The positivity of the real dispersion persists in a fixed
complex neighborhood after the fine momentum is scaled by the block width.
-/

open scoped BigOperators
open Complex

namespace Phi44.Proofs

/-- Fine momentum in the alias with signed integer label `k`. -/
@[expose] public noncomputable def complexAliasMomentum (s : ℕ) (q : Fin 4 → ℂ) (k : Site) :
    Fin 4 → ℂ := fun j => (q j + (k j : ℂ) * (2 * Real.pi)) / s

/-- The complex extension of `s² ω(p_k)`. -/
@[expose] public noncomputable def complexScaledOmega (s : ℕ) (q : Fin 4 → ℂ) (k : Site) : ℂ :=
  ∑ j, 4 * ((s : ℂ) * sin (complexAliasMomentum s q k j / 2)) ^ 2

/-- The numerator of `A_k` after multiplying by the smoothing symbol. -/
@[expose] public noncomputable def complexAliasDenominator (s : ℕ) (ν t : ℂ)
    (q : Fin 4 → ℂ) (k : Site) : ℂ :=
  (ν - t / (64 * (s : ℂ) ^ 2)) * complexScaledOmega s q k + t

private theorem exp_shift_le (x : ℝ) (z : ℂ) (h : ‖z - (x : ℂ)‖ ≤ 1) :
    ‖exp (z * I) - exp ((x : ℂ) * I)‖ ≤ 2 * ‖z - (x : ℂ)‖ := by
  have he : z * I = (x : ℂ) * I + (z - x) * I := by ring
  rw [he, exp_add, ← mul_sub_one, norm_mul, norm_exp_ofReal_mul_I, one_mul]
  have hh : ‖(z - (x : ℂ)) * I‖ ≤ 1 := by simpa using h
  simpa using norm_exp_sub_one_le hh

private theorem exp_neg_shift_le (x : ℝ) (z : ℂ) (h : ‖z - (x : ℂ)‖ ≤ 1) :
    ‖exp (-z * I) - exp (-(x : ℂ) * I)‖ ≤ 2 * ‖z - (x : ℂ)‖ := by
  have he : -z - ((-x : ℝ) : ℂ) = -(z - (x : ℂ)) := by push_cast; ring
  have hh : ‖-z - ((-x : ℝ) : ℂ)‖ ≤ 1 := by rwa [he, norm_neg]
  have ht := exp_shift_le (-x) (-z) hh
  rw [he, norm_neg, ofReal_neg] at ht
  exact ht

private theorem complex_sin_shift_le (x : ℝ) (z : ℂ) (h : ‖z - (x : ℂ)‖ ≤ 1) :
    ‖sin z - (Real.sin x : ℂ)‖ ≤ 2 * ‖z - (x : ℂ)‖ := by
  have he : (2 : ℂ) * (sin z - (Real.sin x : ℂ)) =
      ((exp (-z * I) - exp (-(x : ℂ) * I)) - (exp (z * I) - exp ((x : ℂ) * I))) * I := by
    rw [ofReal_sin, mul_sub, two_sin, two_sin]
    ring
  have hn := congrArg (fun w : ℂ => ‖w‖) he
  simp only [norm_mul, Complex.norm_ofNat, norm_I, mul_one] at hn
  have hb := (norm_sub_le _ _).trans (add_le_add (exp_neg_shift_le x z h) (exp_shift_le x z h))
  linarith only [hn, hb]

private noncomputable def realScaledSine (s : ℕ) (x : Fin 4 → ℝ) (k : Site) (j : Fin 4) : ℝ :=
  (s : ℝ) * Real.sin ((x j + (k j : ℝ) * (2 * Real.pi)) / s / 2)

private theorem scaled_sine_shift {s : ℕ} [NeZero s] {q : Fin 4 → ℂ} {x : Fin 4 → ℝ}
    (k : Site) (j : Fin 4) (h : ‖q j - (x j : ℂ)‖ ≤ 1) :
    ‖(s : ℂ) * sin (complexAliasMomentum s q k j / 2) - (realScaledSine s x k j : ℂ)‖ ≤
      ‖q j - (x j : ℂ)‖ := by
  let z := complexAliasMomentum s q k j / 2
  let u := (x j + (k j : ℝ) * (2 * Real.pi)) / s / 2
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  have hs₁ : (1 : ℝ) ≤ s := Nat.one_le_cast_iff_ne_zero.mpr (NeZero.ne s)
  have he : z - (u : ℂ) = (q j - (x j : ℂ)) / (s : ℂ) / 2 := by
    simp only [z, u, complexAliasMomentum, ofReal_div, ofReal_add, ofReal_mul, ofReal_ofNat,
      ofReal_intCast, ofReal_natCast, ← sub_div, add_sub_add_right_eq_sub]
  have hn : ‖z - (u : ℂ)‖ = ‖q j - (x j : ℂ)‖ / (s : ℝ) / 2 := by
    rw [he, norm_div, norm_div, Complex.norm_natCast, Complex.norm_ofNat]
  have hb : ‖z - (u : ℂ)‖ ≤ 1 := by
    rw [hn, div_div]
    refine (div_le_one (by positivity)).mpr ?_
    linarith only [h, hs₁]
  change ‖(s : ℂ) * sin z - ((s : ℝ) * Real.sin u : ℝ)‖ ≤ _
  rw [ofReal_mul, ofReal_natCast, ← mul_sub, norm_mul, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (complex_sin_shift_le u z hb) hs.le).trans_eq ?_
  rw [hn]
  field_simp [hs.ne']

private theorem real_scaled_sine_lower {s : ℕ} [NeZero s] {x : Fin 4 → ℝ} {k : Site}
    (hx : ∀ i, |x i| ≤ Real.pi) (hk : ∀ i, 2 * (k i).natAbs + 1 ≤ s) (j : Fin 4) :
    |(k j : ℝ)| ≤ |realScaledSine s x k j| := by
  let a := (x j + (k j : ℝ) * (2 * Real.pi)) / s
  have hs : 0 < (s : ℝ) := Nat.cast_pos.mpr (NeZero.pos s)
  have hkj : 2 * |(k j : ℝ)| + 1 ≤ s := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast hk j
  have ha : |a| ≤ Real.pi := by
    dsimp only [a]
    rw [abs_div, abs_of_pos hs]
    apply (div_le_iff₀ hs).mpr
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    nlinarith only [hx j, mul_le_mul_of_nonneg_right hkj Real.pi_pos.le]
  have ha2 : |a / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right ha (by norm_num)
  change |(k j : ℝ)| ≤ |(s : ℝ) * Real.sin (a / 2)|
  rw [abs_mul, abs_of_pos hs]
  by_cases hz : k j = 0
  · rw [hz, Int.cast_zero, abs_zero]
    positivity
  have h₁ : (1 : ℝ) ≤ |(k j : ℝ)| := by exact_mod_cast Int.one_le_abs hz
  have hh := abs_sub_abs_le_abs_sub ((k j : ℝ) * (2 * Real.pi)) (-x j)
  rw [abs_neg, sub_neg_eq_add, add_comm, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)] at hh
  have hR : Real.pi * |(k j : ℝ)| ≤ |x j + (k j : ℝ) * (2 * Real.pi)| := by
    nlinarith only [hh, hx j, mul_le_mul_of_nonneg_left h₁ Real.pi_pos.le]
  have he : |x j + (k j : ℝ) * (2 * Real.pi)| = (s : ℝ) * |a| := by
    dsimp only [a]
    rw [abs_div, abs_of_pos hs, mul_div_cancel₀ _ hs.ne']
  rw [he] at hR
  have hS := Real.mul_abs_le_abs_sin ha2
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hS
  have hS' := mul_le_mul_of_nonneg_left hS (mul_nonneg hs.le Real.pi_pos.le)
  have ht : (s : ℝ) * Real.pi * (2 / Real.pi * (|a| / 2)) = (s : ℝ) * |a| := by
    field_simp [Real.pi_ne_zero]
  rw [ht] at hS'
  exact (mul_le_mul_iff_right₀ Real.pi_pos).mp (by nlinarith only [hR, hS'])

private theorem scaled_omega_shift {s : ℕ} [NeZero s] {q : Fin 4 → ℂ} {x : Fin 4 → ℝ}
    (k : Site) {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hq : ∀ j, ‖q j - (x j : ℂ)‖ ≤ δ) :
    ‖complexScaledOmega s q k - ((4 * ∑ j, realScaledSine s x k j ^ 2 : ℝ) : ℂ)‖ ≤
      4 * δ * (2 * ∑ j, |realScaledSine s x k j|) + 16 * δ ^ 2 := by
  let H (j : Fin 4) := (s : ℂ) * sin (complexAliasMomentum s q k j / 2)
  let a := realScaledSine s x k
  have hterm (j : Fin 4) : ‖4 * H j ^ 2 - 4 * (a j : ℂ) ^ 2‖ ≤ 4 * δ * (2 * |a j| + δ) := by
    have hh := (scaled_sine_shift (s := s) k j ((hq j).trans hδ₁)).trans (hq j)
    change ‖H j - (a j : ℂ)‖ ≤ δ at hh
    have hsum : ‖H j + (a j : ℂ)‖ ≤ 2 * |a j| + δ := by
      rw [show H j + (a j : ℂ) = (H j - (a j : ℂ)) + 2 * a j by ring]
      exact (norm_add_le ..).trans (by
        rw [norm_mul, Complex.norm_ofNat, norm_real, Real.norm_eq_abs]
        linarith only [hh])
    rw [show 4 * H j ^ 2 - 4 * (a j : ℂ) ^ 2 =
        4 * ((H j - a j) * (H j + a j)) by ring, norm_mul, Complex.norm_ofNat, norm_mul]
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left (mul_le_mul hh hsum (norm_nonneg _) hδ) (by norm_num : (0 : ℝ) ≤ 4)
  change ‖∑ j, 4 * H j ^ 2 - ((4 * ∑ j, a j ^ 2 : ℝ) : ℂ)‖ ≤ _
  simp only [ofReal_mul, ofReal_ofNat, ofReal_sum, ofReal_pow, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j, ‖4 * H j ^ 2 - 4 * (a j : ℂ) ^ 2‖ := norm_sum_le _ _
    _ ≤ ∑ j, 4 * δ * (2 * |a j| + δ) := Finset.sum_le_sum fun j _ => hterm j
    _ = _ := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      ring

/-- A nonzero centered alias has a uniformly nonvanishing denominator in
a neighborhood of every point in the real coarse momentum and parameter box. -/
public theorem complexAliasDenominator_re_ge {s : ℕ} [NeZero s] {q : Fin 4 → ℂ} {x : Fin 4 → ℝ}
    (hx : ∀ j, |x j| ≤ Real.pi) (hq : ∀ j, ‖q j - (x j : ℂ)‖ ≤ 1 / 256)
    {k : Site} (hk : ∀ j, 2 * (k j).natAbs + 1 ≤ s) (hk0 : k ≠ 0)
    {ν t : ℂ} {ν₀ t₀ : ℝ} (hν₀ : ν₀ ∈ Set.Icc (1 / 2 : ℝ) 2) (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1)
    (hν : ‖ν - (ν₀ : ℂ)‖ ≤ 1 / 256) (ht : ‖t - (t₀ : ℂ)‖ ≤ 1 / 256) :
    ∑ j, (k j : ℝ) ^ 2 ≤ (complexAliasDenominator s ν t q k).re := by
  let S := (∑ j, realScaledSine s x k j ^ 2)
  let W := (∑ j, (k j : ℝ) ^ 2)
  let Ω := complexScaledOmega s q k
  let d : ℝ := 1 / 256
  let stiff : ℂ := ν - t / (64 * (s : ℂ) ^ 2)
  let stiff₀ : ℝ := ν₀ - t₀ / (64 * (s : ℝ) ^ 2)
  have hW : W ≤ S := Finset.sum_le_sum fun j _ => sq_le_sq.mpr
    (real_scaled_sine_lower hx hk j)
  have hW1 : 1 ≤ W := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hk0
    have h₁ : 1 ≤ |(k j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
    have hsquare := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h₁ 2
    rw [one_pow, sq_abs] at hsquare
    exact hsquare.trans (Finset.single_le_sum (f := fun i => (k i : ℝ) ^ 2)
      (fun i _ => sq_nonneg (k i : ℝ)) (Finset.mem_univ j))
  have hS : 1 ≤ S := hW1.trans hW
  have hsum : (∑ j, |realScaledSine s x k j|) ≤ 5 * S := by
    have hterm (j : Fin 4) : |realScaledSine s x k j| ≤ 1 + realScaledSine s x k j ^ 2 := by
      nlinarith only [sq_nonneg (|realScaledSine s x k j| - 1), sq_abs (realScaledSine s x k j)]
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hterm j)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat, mul_one] at hh
    exact hh.trans (by change 4 + S ≤ _; linarith only [hS])
  have hΩdiff : ‖Ω - ((4 * S : ℝ) : ℂ)‖ ≤ 56 * d * S := by
    have hh := scaled_omega_shift (s := s) k (δ := d) (by norm_num [d]) (by norm_num [d]) hq
    have hmul := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 8 * d by norm_num [d])
    exact hh.trans (by
      change _ ≤ (56 * d) * S
      norm_num [d] at hmul ⊢
      linarith only [hmul, hS])
  have hΩ : ‖Ω‖ ≤ 5 * S := by
    have hh := norm_le_norm_sub_add Ω ((4 * S : ℝ) : ℂ)
    rw [norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ 4 * S)] at hh
    rw [ofReal_mul, ofReal_ofNat] at hh
    exact hh.trans (by norm_num [d] at hΩdiff; linarith only [hΩdiff, hS])
  have hs1 : (1 : ℝ) ≤ s := Nat.one_le_cast_iff_ne_zero.mpr (NeZero.ne s)
  have hden : 64 ≤ 64 * (s : ℝ) ^ 2 := by
    nlinarith only [hs1, sq_nonneg ((s : ℝ) - 1)]
  have hden0 : (0 : ℝ) < 64 * (s : ℝ) ^ 2 := lt_of_lt_of_le (by norm_num) hden
  have hstifflo : 31 / 64 ≤ stiff₀ := by
    have htdiv : t₀ / (64 * (s : ℝ) ^ 2) ≤ 1 / 64 :=
      div_le_div_of_nonneg_right ht₀.2 hden0.le |>.trans
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden)
    dsimp only [stiff₀]
    linarith only [hν₀.1, htdiv]
  have hstiffhi : stiff₀ ≤ 2 := sub_le_self _ (div_nonneg ht₀.1 hden0.le) |>.trans hν₀.2
  have hstiffdiff : ‖stiff - (stiff₀ : ℂ)‖ ≤ 2 * d := by
    have he : stiff - (stiff₀ : ℂ) = (ν - (ν₀ : ℂ)) - (t - (t₀ : ℂ)) / (64 * (s : ℂ) ^ 2) := by
      simp only [stiff, stiff₀, ofReal_sub, ofReal_div, ofReal_mul, ofReal_ofNat, ofReal_pow,
        ofReal_natCast, sub_div]
      ring
    rw [he]
    apply (norm_sub_le ..).trans
    rw [norm_div, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_natCast]
    have htt : ‖t - (t₀ : ℂ)‖ / (64 * (s : ℝ) ^ 2) ≤ d := by
      apply (div_le_iff₀ hden0).mpr
      exact ht.trans (by norm_num [d]; linarith only [hden])
    linarith only [hν, htt]
  let Q₀ := stiff₀ * (4 * S) + t₀
  have hQ : ‖complexAliasDenominator s ν t q k - (Q₀ : ℂ)‖ ≤ 123 * d * S := by
    have he : complexAliasDenominator s ν t q k - (Q₀ : ℂ) =
        (stiff - (stiff₀ : ℂ)) * Ω + (stiff₀ : ℂ) * (Ω - ((4 * S : ℝ) : ℂ)) + (t - (t₀ : ℂ)) := by
      simp only [complexAliasDenominator, Q₀, ofReal_add, ofReal_mul, ofReal_ofNat, Ω, stiff]
      ring
    rw [he]
    have hh₁ := mul_le_mul hstiffdiff hΩ (norm_nonneg _) (by norm_num [d])
    have hh₂ := mul_le_mul (show ‖(stiff₀ : ℂ)‖ ≤ 2 by
      rw [norm_real, Real.norm_of_nonneg (by linarith only [hstifflo])]
      exact hstiffhi) hΩdiff (norm_nonneg _) (by norm_num)
    refine (norm_add_le ..).trans ((add_le_add (norm_add_le ..) le_rfl).trans ?_)
    rw [norm_mul, norm_mul]
    norm_num [d] at hh₁ hh₂ ⊢
    norm_num [d] at ht ⊢
    linarith only [hh₁, hh₂, ht, hS]
  have hQreal : 31 / 16 * S ≤ Q₀ := by
    dsimp only [Q₀]
    nlinarith only [mul_le_mul_of_nonneg_right hstifflo (show 0 ≤ 4 * S by linarith), ht₀.1]
  have hRe := neg_le_abs (complexAliasDenominator s ν t q k - (Q₀ : ℂ)).re
  have hReNorm := abs_re_le_norm (complexAliasDenominator s ν t q k - (Q₀ : ℂ))
  rw [sub_re, ofReal_re] at hRe hReNorm
  change W ≤ _
  norm_num [d] at hQ
  linarith only [hW, hQ, hQreal, hRe, hReNorm, hS]

/-- On the fixed complex neighborhood, each one-dimensional factor is
controlled by the inverse size of its alias label. -/
public theorem complexAliasFactor_alias_norm_le {s : ℕ} [NeZero s] (hs : Odd s)
    {q : Fin 4 → ℂ} {x : Fin 4 → ℝ} (hx : ∀ j, |x j| ≤ Real.pi)
    (hq : ∀ j, ‖q j - (x j : ℂ)‖ ≤ 1 / 256)
    {k : Site} (hk : ∀ j, 2 * (k j).natAbs + 1 ≤ s) (j : Fin 4) :
    ‖complexAliasFactor s (complexAliasMomentum s q k j)‖ ≤
      (4 + Real.exp 1) / max 1 |(k j : ℝ)| := by
  let z := complexAliasMomentum s q k j
  let u := (x j + (k j : ℝ) * (2 * Real.pi)) / s
  have hspos : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  have hsc : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  have he : z - (u : ℂ) = (q j - (x j : ℂ)) / (s : ℂ) := by
    simp only [z, u, complexAliasMomentum, ofReal_add, ofReal_mul, ofReal_div, ofReal_ofNat,
      ofReal_intCast, ofReal_natCast, ← sub_div, add_sub_add_right_eq_sub]
  by_cases hkj : k j = 0
  · have him := abs_im_le_norm (z - (u : ℂ))
    rw [sub_im, ofReal_im, sub_zero, he, norm_div, Complex.norm_natCast] at him
    have hh : |z.im| ≤ (s : ℝ)⁻¹ := him.trans (by
      rw [← one_div]
      exact div_le_div_of_nonneg_right ((hq j).trans (by norm_num)) hspos.le)
    rw [hkj, Int.cast_zero, abs_zero, max_eq_left zero_le_one, div_one]
    exact (complexAliasFactor_norm_le hh).trans (le_add_of_nonneg_left (by norm_num))
  · have h₁ : (1 : ℝ) ≤ |(k j : ℝ)| := by exact_mod_cast Int.one_le_abs hkj
    have hshift := (scaled_sine_shift (s := s) k j ((hq j).trans (by norm_num))).trans (hq j)
    change ‖(s : ℂ) * sin (z / 2) - (realScaledSine s x k j : ℂ)‖ ≤ 1 / 256 at hshift
    have hbase := real_scaled_sine_lower hx hk j
    have htri := norm_le_norm_sub_add (realScaledSine s x k j : ℂ) ((s : ℂ) * sin (z / 2))
    rw [norm_real, Real.norm_eq_abs, norm_sub_rev] at htri
    have hden : |(k j : ℝ)| / 2 ≤ ‖(s : ℂ) * sin (z / 2)‖ := by
      linarith only [hbase, htri, hshift, h₁]
    have hkp : 0 < |(k j : ℝ)| := zero_lt_one.trans_le h₁
    have hsin : sin (z / 2) ≠ 0 := by
      intro hh
      rw [hh, mul_zero, norm_zero] at hden
      exact (half_pos hkp).not_ge hden
    have harg : ((s : ℂ) * z / 2) - (((s : ℝ) * u / 2 : ℝ) : ℂ) =
        (q j - (x j : ℂ)) / 2 := by
      simp only [ofReal_div, ofReal_mul, ofReal_ofNat, ofReal_natCast, ← sub_div, ← mul_sub]
      rw [he, mul_div_cancel₀ _ hsc]
    have hdist : ‖((s : ℂ) * z / 2) - (((s : ℝ) * u / 2 : ℝ) : ℂ)‖ ≤ 1 / 512 := by
      rw [harg, norm_div, Complex.norm_ofNat]
      exact (div_le_div_of_nonneg_right (hq j) (by norm_num)).trans_eq (by norm_num)
    have hnum := (complex_sin_shift_le ((s : ℝ) * u / 2) ((s : ℂ) * z / 2)
      (hdist.trans (by norm_num))).trans (mul_le_mul_of_nonneg_left hdist (by norm_num))
    have hnum' : ‖sin ((s : ℂ) * z / 2)‖ ≤ 2 := by
      have hh := norm_le_norm_sub_add (sin ((s : ℂ) * z / 2)) (Real.sin ((s : ℝ) * u / 2) : ℂ)
      rw [norm_real, Real.norm_eq_abs] at hh
      exact hh.trans (by linarith only [hnum, Real.abs_sin_le_one (x := (s : ℝ) * u / 2)])
    change ‖complexAliasFactor s z‖ ≤ _
    rw [complexAliasFactor_eq_sin_div s hs hsin, norm_div, max_eq_right h₁]
    calc
      _ ≤ 2 / (|(k j : ℝ)| / 2) := div_le_div₀ (by norm_num) hnum' (half_pos hkp) hden
      _ = 4 / |(k j : ℝ)| := by rw [div_div_eq_mul_div, show (2 : ℝ) * 2 = 4 by norm_num]
      _ ≤ _ := div_le_div_of_nonneg_right (le_add_of_nonneg_right (Real.exp_pos _).le) hkp.le

/-- A bound for the smoothing symbol throughout the fixed complex neighborhood. -/
public theorem complexAlias_smoothing_norm_le {s : ℕ} [NeZero s] {q : Fin 4 → ℂ} {x : Fin 4 → ℝ}
    (hq : ∀ j, ‖q j - (x j : ℂ)‖ ≤ 1 / 256) (k : Site) :
    ‖1 - complexScaledOmega s q k / (64 * (s : ℂ) ^ 2)‖ ≤ 2 := by
  have hs : (1 : ℝ) ≤ s := Nat.one_le_cast_iff_ne_zero.mpr (NeZero.ne s)
  have hH (j : Fin 4) : ‖(s : ℂ) * sin (complexAliasMomentum s q k j / 2)‖ ≤ 2 * (s : ℝ) := by
    have hdiff := (scaled_sine_shift (s := s) k j ((hq j).trans (by norm_num))).trans (hq j)
    have hh := norm_le_norm_sub_add ((s : ℂ) * sin (complexAliasMomentum s q k j / 2))
      (realScaledSine s x k j : ℂ)
    rw [norm_real, Real.norm_eq_abs, realScaledSine, abs_mul, abs_of_nonneg (Nat.cast_nonneg s)] at hh
    dsimp only [realScaledSine] at hdiff
    have habs := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (x :=
      (x j + (k j : ℝ) * (2 * Real.pi)) / s / 2)) (Nat.cast_nonneg (α := ℝ) s)
    exact hh.trans (by linarith only [hdiff, habs, hs])
  have hΩ : ‖complexScaledOmega s q k‖ ≤ 64 * (s : ℝ) ^ 2 := by
    unfold complexScaledOmega
    refine (norm_sum_le _ _).trans ?_
    have hterm (j : Fin 4) :
        ‖4 * ((s : ℂ) * sin (complexAliasMomentum s q k j / 2)) ^ 2‖ ≤ 16 * (s : ℝ) ^ 2 := by
      rw [norm_mul, Complex.norm_ofNat, norm_pow]
      have h := pow_le_pow_left₀ (norm_nonneg _) (hH j) 2
      nlinarith only [h]
    exact (Finset.sum_le_sum fun j _ => hterm j).trans_eq (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      ring)
  refine (norm_sub_le ..).trans ?_
  rw [norm_one, norm_div, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_natCast]
  have hdiv : ‖complexScaledOmega s q k‖ / (64 * (s : ℝ) ^ 2) ≤ 1 := by
    apply (div_le_one _).mpr hΩ
    exact mul_pos (by norm_num) (pow_pos (lt_of_lt_of_le zero_lt_one hs) _)
  linarith only [hdiv]

/-- The central scaled dispersion stays bounded as the block side grows. -/
public theorem complexScaledOmega_zero_norm_le {s : ℕ} [NeZero s] {q : Fin 4 → ℂ}
    {x : Fin 4 → ℝ} (hx : ∀ i, |x i| ≤ Real.pi)
    (hq : ∀ j, ‖q j - (x j : ℂ)‖ ≤ 1 / 256) :
    ‖complexScaledOmega s q 0‖ ≤ 144 := by
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  have hH (j : Fin 4) : ‖(s : ℂ) * sin (complexAliasMomentum s q 0 j / 2)‖ ≤ 3 := by
    have hdiff := (scaled_sine_shift (s := s) 0 j ((hq j).trans (by norm_num))).trans (hq j)
    have hh := norm_le_norm_sub_add ((s : ℂ) * sin (complexAliasMomentum s q 0 j / 2))
      (realScaledSine s x 0 j : ℂ)
    have ha : |realScaledSine s x 0 j| ≤ 2 := by
      simp only [realScaledSine, Pi.zero_apply, Int.cast_zero, zero_mul, add_zero, abs_mul,
        abs_of_pos hs]
      calc
        _ ≤ (s : ℝ) * |x j / s / 2| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs hs.le
        _ = |x j| / 2 := by
          rw [div_right_comm, abs_div, abs_of_pos hs, mul_div_cancel₀ _ hs.ne',
            abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ _ := by linarith only [hx j, Real.pi_le_four]
    rw [norm_real, Real.norm_eq_abs] at hh
    exact hh.trans (by linarith only [hdiff, ha])
  unfold complexScaledOmega
  refine (norm_sum_le _ _).trans ?_
  have hterm (j : Fin 4) :
      ‖4 * ((s : ℂ) * sin (complexAliasMomentum s q 0 j / 2)) ^ 2‖ ≤ 36 := by
    rw [norm_mul, Complex.norm_ofNat, norm_pow]
    have h := pow_le_pow_left₀ (norm_nonneg _) (hH j) 2
    linarith only [h]
  exact (Finset.sum_le_sum fun j _ => hterm j).trans_eq (by norm_num)

/-- Identification of the scaled dispersion on a real chart. -/
public theorem complexScaledOmega_ofReal (s : ℕ) (x : Fin 4 → ℝ) (k : Site) :
    complexScaledOmega s (fun j => (x j : ℂ)) k =
      (((s : ℝ) ^ 2 * omegaSymbol (fun j => (x j + (k j : ℝ) * (2 * Real.pi)) / s) : ℝ) : ℂ) := by
  simp only [complexScaledOmega, complexAliasMomentum, omegaSymbol, ofReal_mul, ofReal_pow,
    ofReal_natCast, ofReal_sum, ofReal_ofNat, ofReal_sub, ofReal_one, ofReal_cos, ofReal_div,
    ofReal_add, ofReal_intCast, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  let a := ((x j : ℂ) + (k j : ℂ) * (2 * Real.pi)) / s
  change 4 * ((s : ℂ) * sin (a / 2)) ^ 2 = (s : ℂ) ^ 2 * (2 * (1 - cos a))
  have h := Complex.cos_two_mul (a / 2)
  rw [show 2 * (a / 2) = a by ring] at h
  linear_combination ((s : ℂ) ^ 2 * 2) * h +
    ((s : ℂ) ^ 2 * 4) * Complex.sin_sq_add_cos_sq (a / 2)

end Phi44.Proofs
