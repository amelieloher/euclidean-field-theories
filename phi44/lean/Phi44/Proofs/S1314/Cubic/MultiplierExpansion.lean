module

public import Phi44.Proofs.S1314.Cubic.SourceFourier
import Phi44.Proofs.S7.Ref.ProfileDistance

/-!
# Low-momentum expansion of the source profile

After the same recentering in all three profile factors, the
translation phases cancel on the momentum-zero sector. The normalized
average consequently has the small-momentum error of line 4851.
-/

open Matrix Finset Complex
open scoped Matrix ComplexConjugate

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

private theorem wave_sector (p q r x : TorusSite N) (h : p + q + r = 0) :
    formWave p x * formWave q x * formWave r x = 1 := by
  have he (v w : TorusSite N) : formWave (v + w) x = formWave v x * formWave w x := by
    simp only [formWave_char, Pi.add_apply, add_mul, sum_add_distrib, AddChar.map_add_eq_mul]
  rw [← he, ← he, h]
  simp [formWave, wavePhase]

private theorem cubic_product_error (a b c d : ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ‖b‖ ≤ B) (hc : ‖c‖ ≤ B) (hd : ‖d‖ ≤ B) :
    ‖a * b * c - d ^ 3‖ ≤ B ^ 2 * (‖a - d‖ + ‖b - d‖ + ‖c - d‖) := by
  have he : a * b * c - d ^ 3 = (a - d) * (b * c) + d * (b - d) * c + d * d * (c - d) := by ring
  rw [he]
  refine (norm_add_le ..).trans ((add_le_add (norm_add_le ..) le_rfl).trans ?_)
  simp only [norm_mul]
  have h₁ := mul_le_mul hb hc (norm_nonneg _) hB
  have h₂ := mul_le_mul hd hc (norm_nonneg _) hB
  have h₃ := mul_le_mul hd hd (norm_nonneg _) hB
  calc
    _ = ‖a - d‖ * (‖b‖ * ‖c‖) + ‖b - d‖ * (‖d‖ * ‖c‖) + ‖c - d‖ * (‖d‖ * ‖d‖) := by ring
    _ ≤ ‖a - d‖ * (B * B) + ‖b - d‖ * (B * B) + ‖c - d‖ * (B * B) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))
        (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))) (mul_le_mul_of_nonneg_left h₃ (norm_nonneg _))
    _ = _ := by ring

/-- The profile multiplier is one up to a uniform linear momentum
error and a uniform error of the order of the finite-volume mass. -/
public theorem cubic_referenceMultiplier_near_one {b : ℕ} [NeZero b] (hb : 3 ≤ b) (m : ℕ)
    {ν t c K : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hrow : (condMean b 0 m N ν t *ᵥ fun _ => 1) =
      fun _ => ((b : ℝ) ^ m)⁻¹ * (1 + tau b m * t)⁻¹)
    (hJ : ∀ (x : TorusSite (b ^ m * N)) y, |condMean b 0 m N ν t x y| ≤
      K / ((b : ℝ) ^ m) * Real.exp (-c * torusDist x (scaleSite (b ^ m) y) / (b : ℝ) ^ m))
    (p q r : TorusSite N) (hp : p + q + r = 0) :
    let B := max 1 (K * Real.exp (2 * c) * coerciveExpMass (c / 2))
    let D := K * Real.exp (2 * c) * (4 / c) * coerciveExpMass (c / 4)
    ‖cubicReferenceMultiplier b m N ν t (p, q, r) - 1‖ ≤
      B ^ 2 * D * (2 * Real.pi * ((cubicGridRadius p : ℝ) + cubicGridRadius q + cubicGridRadius r) / N) + 8 * t := by
  intro B D
  let s := b ^ m
  let J : Matrix (TorusSite (s * N)) (TorusSite N) ℝ := condMean b 0 m N ν t
  let α : ℝ := (1 + tau b m * t)⁻¹
  let U (x : TorusSite (s * N)) := cubicProfileRow J x p * cubicProfileRow J x q * cubicProfileRow J x r
  let d (v : TorusSite N) := 2 * Real.pi * (cubicGridRadius v : ℝ) / N
  let E := B ^ 2 * D * (d p + d q + d r)
  have : NeZero s := ⟨pow_ne_zero _ (NeZero.ne b)⟩
  have hτ := tau_mem_Icc hb m
  have h₁ : 1 ≤ 1 + tau b m * t := le_add_of_nonneg_right (mul_nonneg hτ.1 ht)
  have hα₀ : 0 ≤ α := inv_nonneg.mpr (zero_le_one.trans h₁)
  have hα₁ : α ≤ 1 := inv_le_one_of_one_le₀ h₁
  have hB : 0 ≤ B := zero_le_one.trans (le_max_left ..)
  have hU (x : TorusSite (s * N)) : ‖U x - (α : ℂ) ^ 3‖ ≤ E := by
    obtain ⟨a, _, _, _, ha⟩ := profileOffset_exists x
    let V (v : TorusSite N) := cubicProfileRow J x v * formWave v a
    have hV (v : TorusSite N) : ‖V v‖ ≤ B ∧ ‖V v - (α : ℂ)‖ ≤ D * d v := by
      have hh := cubic_profileRow_bound (s := s) hc hK J
        (by simpa only [s, J, Nat.cast_pow] using hJ) x a ha v
      have hrw : (s : ℝ) * (J *ᵥ fun _ => 1) x = α := by
        change (s : ℝ) * (condMean b 0 m N ν t *ᵥ fun _ => 1) x = _
        rw [hrow, ← Nat.cast_pow]
        change (s : ℝ) * ((s : ℝ)⁻¹ * α) = α
        rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne s)), one_mul]
      refine ⟨?_, ?_⟩
      · simp only [V, norm_mul, cubic_formWave_norm, mul_one]
        exact hh.1.trans (le_max_right ..)
      · rw [hrw] at hh
        exact hh.2
    have hrepr : U x = V p * V q * V r := by
      have hh : V p * V q * V r = U x * (formWave p a * formWave q a * formWave r a) := by dsimp [V, U]; ring
      rw [hh, wave_sector p q r a hp, mul_one]
    rw [hrepr]
    refine (cubic_product_error (V p) (V q) (V r) (α : ℂ) hB (hV q).1 (hV r).1 ?_).trans ?_
    · rw [Complex.norm_real, Real.norm_of_nonneg hα₀]
      exact hα₁.trans (le_max_left ..)
    · exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hV p).2 (hV q).2) (hV r).2)
        (sq_nonneg _)).trans_eq (by dsimp only [E]; ring)
  have hcard : (Fintype.card (TorusSite (s * N)) : ℂ) = ((s : ℂ) * (N : ℂ)) ^ 4 := by
    simp only [TorusSite, Fintype.card_pi, ZMod.card, prod_const,
      Finset.card_fin, Nat.cast_pow, Nat.cast_mul]
  have hcardR : (Fintype.card (TorusSite (s * N)) : ℝ) = ((s : ℝ) * (N : ℝ)) ^ 4 := by
    exact_mod_cast hcard
  have hsn : ((s : ℂ) * (N : ℂ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne s)) (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have hsR : ((s : ℝ) * (N : ℝ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne s)) (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have hnear : ‖cubicReferenceMultiplier b m N ν t (p, q, r) - (α : ℂ) ^ 4‖ ≤ E := by
    rw [cubic_referenceMultiplier_average m hrow]
    rw [← Complex.ofReal_inv]
    change ‖(α : ℂ) * ((s : ℂ) * (N : ℂ))⁻¹ ^ 4 * (∑ x, U x) - (α : ℂ) ^ 4‖ ≤ E
    have he : (α : ℂ) ^ 4 = (α : ℂ) * ((s : ℂ) * (N : ℂ))⁻¹ ^ 4 *
        ∑ _ : TorusSite (s * N), (α : ℂ) ^ 3 := by
      rw [sum_const, card_univ, nsmul_eq_mul, hcard]
      field_simp [hsn]
      rw [mul_assoc, mul_div_cancel_right₀ _ hsn]
    rw [he, ← mul_sub, ← sum_sub_distrib, norm_mul]
    have hm : ‖∑ x, (U x - (α : ℂ) ^ 3)‖ ≤ (((s : ℝ) * (N : ℝ)) ^ 4) * E := by
      exact (norm_sum_le _ _).trans ((sum_le_sum fun x _ => hU x).trans_eq (by
        rw [sum_const, card_univ, nsmul_eq_mul, hcardR]))
    refine (mul_le_mul_of_nonneg_left hm (norm_nonneg _)).trans ?_
    simp only [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hα₀]
    rw [inv_pow]
    have hc' : α * (((s : ℝ) * (N : ℝ)) ^ 4)⁻¹ * (((s : ℝ) * (N : ℝ)) ^ 4 * E) = α * E := by
      field_simp [hsR]
      rw [mul_right_comm (α * (s : ℝ)) (N : ℝ) E, mul_assoc (α * (s : ℝ)) E (N : ℝ)]
      rw [show α * (s : ℝ) * (E * (N : ℝ)) = (α * E) * ((s : ℝ) * (N : ℝ)) by ring,
        mul_div_cancel_right₀ _ hsR]
    rw [hc']
    exact mul_le_of_le_one_left (by dsimp [E, d, D]; unfold coerciveExpMass; positivity) hα₁
  have ha : 1 - α ≤ 2 * t := by
    calc
      _ = tau b m * t * α := by dsimp [α]; field_simp [show 1 + tau b m * t ≠ 0 by linarith]; ring
      _ ≤ tau b m * t := mul_le_of_le_one_right (mul_nonneg hτ.1 ht) hα₁
      _ ≤ 2 * t := mul_le_mul_of_nonneg_right hτ.2 ht
  have ha₄ : ‖(α : ℂ) ^ 4 - 1‖ ≤ 8 * t := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (pow_le_one₀ hα₀ hα₁))]
    calc
      _ = (1 - α) * (1 + α + α ^ 2 + α ^ 3) := by ring
      _ ≤ (2 * t) * 4 := by
        have h : 1 + α + α ^ 2 + α ^ 3 ≤ 4 :=
          by linarith only [hα₁, pow_le_one₀ hα₀ hα₁ (n := 2), pow_le_one₀ hα₀ hα₁ (n := 3)]
        exact mul_le_mul ha h (by positivity) (by positivity)
      _ = _ := by ring
  rw [← sub_add_sub_cancel (cubicReferenceMultiplier b m N ν t (p, q, r)) ((α : ℂ) ^ 4) 1]
  exact (norm_add_le ..).trans ((add_le_add hnear ha₄).trans_eq (by dsimp [E, d]; ring))

end Phi44.Proofs
