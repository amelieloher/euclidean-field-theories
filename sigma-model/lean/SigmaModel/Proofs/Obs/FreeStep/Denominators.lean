module

public import SigmaModel.Proofs.Obs.FreeStep.Taylor
public import Mathlib.Algebra.Order.ToIntervalMod

/-! Uniform lower bounds for the scaled fine denominators of `FreeStep` (L827, L849–L852,
L6683–L6686). Near zero use the normalized quadratic part. On the complement use input ellipticity
and increase the side threshold to pay for the input strip bound. -/

public section

namespace SigmaModel.FreeStep

private theorem norm_sq_le_coord_sq (p : Fin 2 → ℝ) : ‖p‖ ^ 2 ≤ ∑ i, p i ^ 2 := by
  have hp : ‖p‖ ≤ Real.sqrt (∑ i, p i ^ 2) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    have hsum : 0 ≤ ∑ j, p j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg (p j)
    rw [Real.norm_eq_abs, Real.le_sqrt (abs_nonneg _) hsum, sq_abs]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (p j)) (Finset.mem_univ i)
  exact (pow_le_pow_left₀ (norm_nonneg _) hp 2).trans_eq
    (Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg (p j)))

theorem norm_realMomentum_eq (p : Fin 2 → ℝ) : ‖realMomentum p‖ = ‖p‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg p)).mpr (fun i => by
      simpa [realMomentum] using norm_le_pi_norm p i)
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg (realMomentum p))).mpr (fun i => by
      simpa [realMomentum] using norm_le_pi_norm (realMomentum p) i)

private theorem square_re_of_tilt (q : Fin 2 → ℝ) (v : Fin 2 → ℂ) (hv : ∀ i, (v i).re = 0)
    (h : ‖v‖ ≤ ‖q‖ / 4) :
    7 / 8 * ‖q‖ ^ 2 ≤ (momentumSquare (realMomentum q + v)).re := by
  have he : (momentumSquare (realMomentum q + v)).re =
      (∑ i, q i ^ 2) - ∑ i, (v i).im ^ 2 := by
    simp [momentumSquare, pow_two, Complex.mul_re, realMomentum, hv]
    ring
  rw [he]
  have hh (i : Fin 2) : (v i).im ^ 2 ≤ (‖q‖ / 4) ^ 2 := by
    rw [← sq_abs (v i).im]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((Complex.abs_im_le_norm _).trans ((norm_le_pi_norm v i).trans h)) 2
  have hv2 := add_le_add (hh 0) (hh 1)
  simp only [Fin.sum_univ_two]
  have hq2 := norm_sq_le_coord_sq q
  rw [Fin.sum_univ_two] at hq2
  nlinarith only [hv2, hq2]

/-- Fine momentum reduced to the real cube, with a small imaginary tilt. -/
theorem scaled_denominator_lower (F : FormClass) :
    ∃ N : ℕ, ∀ (ℓ : ℕ), N ≤ ℓ → 0 < ℓ → ∀ κ, IsForm F κ →
      ∀ (q : Fin 2 → ℝ) (v : Fin 2 → ℂ), (∀ i, |q i| ≤ Real.pi) →
        (∀ i, (v i).re = 0) → ‖v‖ ≤ 1 / (8 * (ℓ : ℝ)) →
        1 / 2 ≤ (ℓ : ℝ) * ‖q‖ →
        1 / 8 ≤ (ℓ : ℝ) ^ 2 * ‖waveSymbol κ (realMomentum q + v)‖ := by
  let B := 24 / (F.rate / 4) ^ 4 * max F.upper 0
  have hr := F.rate_pos
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let r := min (F.rate / 8) (1 / (64 * (1 + B)))
  have hr0 : 0 < r := lt_min (by positivity) (by positivity)
  let d := F.lower * (4 / Real.pi ^ 2) * r ^ 2
  have hF := F.lower_pos
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt
    (max (1 / F.rate) (max (1 / d) (2 * max F.upper 0 / (F.rate * d))))
  refine ⟨N, ?_⟩
  intro ℓ hℓ hℓ0 κ hκ q v hq hv hvb hql
  have hs : (0 : ℝ) < ℓ := by exact_mod_cast hℓ0
  have hNℓ : (N : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hL := hN.le.trans hNℓ
  have hU : 0 ≤ F.upper := by simpa using hκ.decay ∅
  have huv : ‖v‖ ≤ ‖q‖ / 4 := by
    have h := (le_div_iff₀ (show 0 < 8 * (ℓ : ℝ) by positivity)).mp hvb
    apply le_of_mul_le_mul_right _ hs
    linarith only [h, hql]
  let z := realMomentum q + v
  by_cases hqr : ‖q‖ ≤ r
  · have hz : ‖z‖ ≤ 2 * ‖q‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_realMomentum_eq]
      linarith [norm_nonneg q]
    have hz' : ‖z‖ ≤ F.rate / 4 := by
      linarith [hz, hqr, min_le_left (F.rate / 8) (1 / (64 * (1 + B)))]
    have hR := waveSymbol_quartic hκ hz'
    have hR' : ‖waveSymbol κ z - momentumSquare z‖ ≤ (1 / 4) * ‖q‖ ^ 2 := by
      have hsmall := (le_div_iff₀ (show 0 < 64 * (1 + B) by positivity)).mp
        (hqr.trans (min_le_right (F.rate / 8) (1 / (64 * (1 + B)))))
      have hq1 : ‖q‖ ≤ 1 := by nlinarith only [hsmall, mul_nonneg hB (norm_nonneg q)]
      have hm : 16 * B * ‖q‖ ^ 2 ≤ 1 / 4 := by
        have ht := mul_le_mul_of_nonneg_left hq1
          (mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (16 : ℝ)) hB) (norm_nonneg q))
        nlinarith only [ht, hsmall, norm_nonneg q]
      calc
        _ ≤ B * (2 * ‖q‖) ^ 4 := by
          refine hR.trans ?_
          simpa only [B, max_eq_left hU] using
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz 4) hB
        _ = (16 * B * ‖q‖ ^ 2) * ‖q‖ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hm (sq_nonneg _)
    have hRe := (Complex.abs_re_le_norm (waveSymbol κ z - momentumSquare z)).trans hR'
    rw [Complex.sub_re] at hRe
    have hsRe : 7 / 8 * ‖q‖ ^ 2 ≤ (momentumSquare z).re := square_re_of_tilt q v hv huv
    have hl : 1 / 2 * ‖q‖ ^ 2 ≤ ‖waveSymbol κ z‖ := by
      linarith only [(abs_le.mp hRe).1, hsRe, sq_nonneg ‖q‖, Complex.re_le_norm (waveSymbol κ z)]
    have hql2 := pow_le_pow_left₀ (by norm_num : 0 ≤ (1 / 2 : ℝ)) hql 2
    refine (show 1 / 8 ≤ (ℓ : ℝ) ^ 2 * (1 / 2 * ‖q‖ ^ 2) by
      rw [mul_pow] at hql2
      linarith only [hql2]).trans (mul_le_mul_of_nonneg_left hl (sq_nonneg _))
  · have hds : 1 / d ≤ (ℓ : ℝ) :=
      (le_max_left (1 / d) _).trans ((le_max_right (1 / F.rate) _).trans hL)
    have hvs : ‖v‖ ≤ F.rate / 8 := by
      have hrℓ := (div_le_iff₀ hr).mp ((le_max_left (1 / F.rate) _).trans hL)
      refine hvb.trans ((div_le_iff₀ (show 0 < 8 * (ℓ : ℝ) by positivity)).mpr ?_)
      linarith only [hrℓ]
    have hT := waveSymbol_tilt hκ q hvs
    rw [waveSymbol_real (even_of_turn hκ.turn)
      (summable_abs_of_decay hr.le hκ.decay)] at hT
    have hK : d ≤ formSymbol κ q := by
      refine le_trans ?_ (hκ.elliptic q hq).1
      have hsq := pow_le_pow_left₀ hr0.le (le_of_not_ge hqr) 2
      calc
        d ≤ F.lower * (4 / Real.pi ^ 2) * ‖q‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_left (norm_sq_le_coord_sq q) (by positivity)).trans
              (latticeSymbol_ge_square q hq)) hF.le
    have hrate : 2 * max F.upper 0 / (F.rate * d) ≤ (ℓ : ℝ) :=
      (le_max_right (1 / d) _).trans ((le_max_right (1 / F.rate) _).trans hL)
    have hT' : ‖waveSymbol κ z - (formSymbol κ q : ℂ)‖ ≤ d / 2 := by
      have h := (div_le_iff₀ (mul_pos hr hd)).mp hrate
      refine hT.trans ((mul_le_mul_of_nonneg_left hvb (by positivity)).trans ?_)
      have hrd := mul_pos hr hs
      rw [show 8 * F.upper / F.rate * (1 / (8 * (ℓ : ℝ))) =
        F.upper / (F.rate * (ℓ : ℝ)) by ring]
      rw [div_le_iff₀ hrd]
      rw [max_eq_left hU] at h
      nlinarith only [h]
    have hRe := (Complex.abs_re_le_norm (waveSymbol κ z - (formSymbol κ q : ℂ))).trans hT'
    simp only [Complex.sub_re, Complex.ofReal_re] at hRe
    have hKl : d / 2 ≤ ‖waveSymbol κ z‖ := by
      linarith [(abs_le.mp hRe).1, Complex.re_le_norm (waveSymbol κ z)]
    have hld := (div_le_iff₀ hd).mp hds
    have hs1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ0
    have hsq : 1 ≤ (ℓ : ℝ) ^ 2 * d := by
      exact hld.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hs1, sq_nonneg ((ℓ : ℝ) - 1)])
        hd.le)
    exact (show 1 / 8 ≤ (ℓ : ℝ) ^ 2 * (d / 2) by linarith only [hsq]).trans
      (mul_le_mul_of_nonneg_left hKl (sq_nonneg _))

end SigmaModel.FreeStep
