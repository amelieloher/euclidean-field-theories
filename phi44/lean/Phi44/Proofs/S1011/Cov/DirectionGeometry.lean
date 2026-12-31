module

public import Phi44.Proofs.S1011.Cov.Directions
public import Phi44.Proofs.S1011.Cov.MomentumGeometry
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A common choice of small balls and line lengths for all dilates of the
annulus. This is the geometric separation in paper lines 3181–3184 and
3215–3217. -/

namespace Phi44.Proofs

open Finset Metric

private theorem norm_le_two_max (p : Fin 4 → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hp : ∀ i, |p i| ≤ a) : euclidNorm p ≤ 2 * a := by
  unfold euclidNorm
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ _ : Fin 4, a ^ 2 := sum_le_sum fun i _ => by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hp i) 2
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]; ring

private theorem omega_quadratic_wide {t : ℝ} (ht : |t| ≤ 4) :
    t ^ 2 / 16 ≤ covariance_realSliceOmega t := by
  have hh (s : ℝ) (hs : |s| ≤ Real.pi) : s ^ 2 / 4 ≤ covariance_realSliceOmega s := by
    have hc := Real.cos_le_one_sub_mul_cos_sq hs
    have hp : (1 / 8 : ℝ) ≤ 2 / Real.pi ^ 2 := by
      apply (le_div_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr
      have hh := pow_le_pow_left₀ Real.pi_nonneg Real.pi_lt_four.le 2
      linarith only [hh]
    have hprod := mul_le_mul_of_nonneg_right hp (sq_nonneg s)
    unfold covariance_realSliceOmega
    linarith only [hc, hprod]
  by_cases h : |t| ≤ Real.pi
  · have := hh t h
    linarith only [this, sq_nonneg t]
  · let s := 2 * Real.pi - |t|
    have hs : 2 ≤ s := by dsimp only [s]; linarith only [ht, Real.pi_gt_three]
    have hs' : |s| ≤ Real.pi := by
      rw [abs_of_nonneg (by linarith only [hs] : 0 ≤ s)]
      dsimp only [s]
      linarith only [lt_of_not_ge h]
    have he : covariance_realSliceOmega s = covariance_realSliceOmega t := by
      simp only [covariance_realSliceOmega, s, sub_eq_neg_add,
        Real.cos_add_two_pi, Real.cos_neg, Real.cos_abs]
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hs 2
    have hsq' := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs] at hsq'
    linarith only [hsq, hsq', (hh s hs').trans_eq he]

private theorem lattice_quadratic_wide (p : Fin 4 → ℝ) (hp : ∀ i, |p i| ≤ 4) :
    euclidNorm p ^ 2 / 16 ≤ latticeSymbol p := by
  unfold euclidNorm
  rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), sum_div, covariance_latticeSymbol_eq, omegaSymbol]
  apply sum_le_sum
  intro i _
  have h := omega_quadratic_wide (hp i)
  unfold covariance_realSliceOmega at h
  linarith only [h]

private theorem omega_gap {t : ℝ} (ht : |t| ≤ 5 / 2) :
    1 / 64 ≤ 4 - covariance_realSliceOmega t := by
  let s := Real.pi - |t|
  have hs : 1 / 2 ≤ s := by dsimp only [s]; linarith only [Real.pi_gt_three, ht]
  have hs' : |s| ≤ 4 := by
    rw [abs_of_nonneg (by linarith only [hs] : 0 ≤ s)]
    dsimp only [s]
    linarith only [abs_nonneg t, Real.pi_lt_four]
  have he : covariance_realSliceOmega s = 4 - covariance_realSliceOmega t := by
    dsimp only [s, covariance_realSliceOmega]
    rw [Real.cos_pi_sub, Real.cos_abs]
    ring
  have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hs 2
  linarith only [hsq, (omega_quadratic_wide hs').trans_eq he]

public theorem covariance_direction_coordinate (j i : Fin 4) : |covariance_direction j i| ≤ 1 := by
  unfold covariance_direction
  by_cases hj : j = 0
  · simp only [ite_eq_left hj, momentumUnit, Pi.single_apply]
    split_ifs <;> norm_num
  · simp only [ite_eq_right hj, Pi.add_apply, momentumUnit, Pi.single_apply]
    split_ifs <;> (norm_num at *; try exact hj (by aesop))

private theorem direction_small (c : Fin 4 → ℝ) (hc : 0 < euclidNorm c) :
    ∃ j : Fin 4, euclidNorm c / 8 ≤ |covariance_directionParameter j c| ∧
      (j ≠ 0 → |covariance_directionParameter j c| ≤ 3 / 4 * |c j|) := by
  by_cases h : euclidNorm c / 4 ≤ |c 0|
  · refine ⟨0, ?_, fun h₀ => (h₀ rfl).elim⟩
    change euclidNorm c / 8 ≤ |c 0|
    linarith only [h, hc]
  · obtain ⟨j, _, hj⟩ := exists_max_image (univ : Finset (Fin 4)) (fun j => |c j|) univ_nonempty
    have hnorm := norm_le_two_max c (abs_nonneg _) fun i => hj i (mem_univ i)
    have hj₀ : j ≠ 0 := by
      intro he
      subst j
      linarith only [hnorm, hc, lt_of_not_ge h]
    have hc₀ : |c 0| ≤ |c j| / 2 := by linarith only [hnorm, lt_of_not_ge h]
    have hupper := abs_add_le (c 0) (c j)
    have hlower : |c j| ≤ |c 0 + c j| + |c 0| := by
      have hh := abs_add_le (c 0 + c j) (-c 0)
      rwa [add_neg_cancel_comm, abs_neg] at hh
    refine ⟨j, ?_, ?_⟩ <;> rw [covariance_directionParameter, ite_eq_right hj₀, abs_div,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    · linarith only [hlower, hc₀, hnorm]
    · intro _
      linarith only [hupper, hc₀]

private theorem abs_diff_le (a b : ℝ) : |a| - |b| ≤ |a - b| := by
  have h := abs_add_le (a - b) b
  rw [sub_add_cancel] at h
  linarith only [h]

private theorem coordinate_diff {p q : Fin 4 → ℝ} {a : ℝ} (h : dist p q ≤ a) (i : Fin 4) :
    |p i - q i| ≤ a := by
  exact ((Real.dist_eq (p i) (q i)).le.trans (dist_le_pi_dist p q i)).trans h

/-- All estimates needed for line differentiation on a ball about a dilated
annulus point. At level zero the radius is one and the chart is in a
slightly enlarged Brillouin zone. -/
public theorem covariance_direction_ball {b : ℝ} (hb : 8 ≤ b) (high : Bool)
    (c : Fin 4 → ℝ) (hmin : b⁻¹ ≤ euclidNorm c)
    (hmax : high = true → euclidNorm c ≤ b)
    (hbox : high = false → ∀ i, |c i| ≤ Real.pi + 1 / 8) :
    ∃ j : Fin 4, ∀ {l : ℝ}, 0 < l → l ≤ 1 → (high = true → l ≤ b⁻¹) →
      (high = false → l = 1) →
      ∀ p : Fin 4 → ℝ, dist p (l • c) ≤ (1 / (100 * b)) * l →
      let t := covariance_directionParameter j p
      let S := (1 / (100 * b)) * l
      (1 / (2000 * b ^ 2)) * l ^ 2 ≤ covariance_realSliceOmega t ∧
      (j ≠ 0 → (1 / (2000 * b ^ 2)) * l ^ 2 ≤ 4 - covariance_realSliceOmega t) ∧
      |Real.sin t| ≤ (2 * b + 2) * l ∧
      ∀ w : ℝ, |w| ≤ S →
        let p' := p + w • covariance_direction j
        b⁻¹ ^ 6 < l⁻¹ ^ 2 * latticeSymbol p' ∧
        (high = true → l⁻¹ ^ 2 * latticeSymbol p' < b ^ 4 / 4) ∧
        (1 / (2000 * b ^ 2)) * l ^ 2 ≤ latticeSymbol p' ∧
        latticeSymbol p' ≤ (2 * b + 2) ^ 2 * l ^ 2 := by
  let r := 1 / (100 * b)
  have hb₀ : 0 < b := by linarith only [hb]
  have hr : r = b⁻¹ / 100 := by dsimp only [r]; field_simp [hb₀.ne']
  have hbInv : b⁻¹ ≤ 1 / 8 := by simpa only [one_div] using inv_anti₀ (by norm_num) hb
  have hrsmall : r ≤ 1 / 100 := by rw [hr]; linarith only [hbInv]
  have hc : 0 < euclidNorm c := (inv_pos.mpr hb₀).trans_le hmin
  obtain ⟨j, hj, hj'⟩ := direction_small c hc
  refine ⟨j, ?_⟩
  intro l hl hl₁ hlh hll p hp t S
  have hpcoord (i : Fin 4) : |p i - l * c i| ≤ r * l := coordinate_diff hp i
  have hparameter : |t - l * covariance_directionParameter j c| ≤ r * l := by
    change |covariance_directionParameter j p - l * covariance_directionParameter j c| ≤ _
    unfold covariance_directionParameter
    split_ifs with he
    · exact hpcoord 0
    · have h := (abs_add_le (p 0 - l * c 0) (p j - l * c j)).trans (add_le_add (hpcoord 0) (hpcoord j))
      rw [show (p 0 + p j) / 2 - l * ((c 0 + c j) / 2) =
        ((p 0 - l * c 0) + (p j - l * c j)) / 2 by ring, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith only [h]
  have hlo : (b⁻¹ / 10) * l ≤ |t| := by
    have h := abs_diff_le (l * covariance_directionParameter j c) t
    rw [abs_sub_comm, abs_mul, abs_of_pos hl] at h
    have hlow : b⁻¹ / 8 ≤ |covariance_directionParameter j c| := by linarith only [hmin, hj]
    have hm := mul_le_mul_of_nonneg_left hlow hl.le
    rw [hr] at hparameter
    nlinarith only [hparameter, h, hm, mul_pos (inv_pos.mpr hb₀) hl]
  have hcBound (i : Fin 4) : |c i| ≤ b := by
    cases high with
    | false =>
      have hh := hbox rfl i
      linarith only [hh, Real.pi_lt_four, hb]
    | true => exact (covariance_coordinate_le_norm c i).trans (hmax rfl)
  have hparmax : |covariance_directionParameter j c| ≤ b := by
    unfold covariance_directionParameter
    split_ifs
    · exact hcBound 0
    · rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith only [(abs_add_le (c 0) (c j)).trans (add_le_add (hcBound 0) (hcBound j))]
  have hup : |t| ≤ (b + 1) * l := by
    have hh := abs_diff_le t (l * covariance_directionParameter j c)
    rw [abs_mul, abs_of_pos hl] at hh
    have hr' := mul_le_mul_of_nonneg_right hrsmall hl.le
    have hp' := mul_le_mul_of_nonneg_left hparmax hl.le
    linarith only [hh, hp', hr', hparameter, hl]
  have hupper_diag (hj₀ : j ≠ 0) : |t| ≤ 5 / 2 := by
    cases high with
    | false =>
      have hc' := hj' hj₀
      have hh := abs_diff_le t (l * covariance_directionParameter j c)
      rw [hll rfl, one_mul] at hh hparameter
      linarith only [hh, hparameter, hc', hbox rfl j, hrsmall, Real.pi_lt_d2]
    | true =>
      have hh := mul_le_mul_of_nonneg_left (hlh rfl) (show 0 ≤ b + 1 by linarith only [hb])
      rw [show (b + 1) * b⁻¹ = 1 + b⁻¹ by rw [add_mul, mul_inv_cancel₀ hb₀.ne', one_mul]] at hh
      linarith only [hup, hh, hbInv]
  have hupper : |t| ≤ 4 := by
    by_cases hj₀ : j = 0
    · subst j
      change |p 0| ≤ 4
      have hh := abs_diff_le (p 0) (l * c 0)
      rw [abs_mul, abs_of_pos hl] at hh
      cases high with
      | false =>
        have hp' := hpcoord 0
        simp only [hll rfl, one_mul, mul_one] at hp' hh
        linarith only [hh, hp', hbox rfl 0, hrsmall, Real.pi_lt_d2]
      | true =>
        have hm := (mul_le_mul_of_nonneg_right (hlh rfl) hb₀.le).trans_eq (inv_mul_cancel₀ hb₀.ne')
        have hc' := mul_le_mul_of_nonneg_left (hcBound 0) hl.le
        have hr' := mul_le_of_le_one_right (by rw [hr]; positivity : 0 ≤ r) hl₁
        linarith only [hh, hpcoord 0, hc', hm, hr', hrsmall]
    · exact (hupper_diag hj₀).trans (by norm_num)
  have hsep : (1 / (2000 * b ^ 2)) * l ^ 2 ≤ covariance_realSliceOmega t := by
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ (b⁻¹ / 10) * l) hlo 2
    have he : (1 / (2000 * b ^ 2)) * l ^ 2 ≤ (((b⁻¹ / 10) * l) ^ 2) / 16 := by
      field_simp [hb₀.ne']
      nlinarith only [sq_nonneg l]
    rw [sq_abs] at hh
    exact he.trans ((div_le_div_of_nonneg_right hh (by norm_num)).trans (omega_quadratic_wide hupper))
  refine ⟨hsep, ?_, (Real.abs_sin_le_abs).trans (hup.trans
    (mul_le_mul_of_nonneg_right (by linarith only [hb]) hl.le)), ?_⟩
  · intro hj₀
    have hl' : l ^ 2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hl.le hl₁ 2
    have hcoef : (1 / (2000 * b ^ 2) : ℝ) ≤ 1 / 64 := by
      apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
      have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8) hb 2
      linarith only [hh]
    exact ((mul_le_of_le_one_right (by positivity) hl').trans hcoef).trans (omega_gap (hupper_diag hj₀))
  · intro w hw p'
    let q := l⁻¹ • p'
    have hq (i : Fin 4) : |q i - c i| ≤ 2 * r := by
      have hh : |p' i - l * c i| ≤ (2 * r) * l := by
        change |p i + w * covariance_direction j i - l * c i| ≤ _
        rw [add_sub_right_comm]
        have hprod : |w * covariance_direction j i| ≤ r * l := by
          rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (covariance_direction_coordinate j i)).trans hw
        have hh := (abs_add_le (p i - l * c i) (w * covariance_direction j i)).trans
          (add_le_add (hpcoord i) hprod)
        linarith only [hh]
      change |l⁻¹ * p' i - c i| ≤ _
      rw [show l⁻¹ * p' i - c i = l⁻¹ * (p' i - l * c i) by field_simp [hl.ne'],
        abs_mul, abs_of_pos (inv_pos.mpr hl)]
      exact (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hl.le)).trans_eq (by field_simp [hl.ne'])
    have hpq : p' = l • q := by
      rw [show q = l⁻¹ • p' from rfl, smul_smul, mul_inv_cancel₀ hl.ne', one_smul]
    have hqcoord (i : Fin 4) : |q i| ≤ |c i| + 2 * r := by
      linarith only [abs_diff_le (q i) (c i), hq i]
    have hpwide (i : Fin 4) : |p' i| ≤ 4 := by
      rw [hpq, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hl]
      cases high with
      | false =>
        rw [hll rfl, one_mul]
        linarith only [hqcoord i, hbox rfl i, hrsmall, Real.pi_lt_d2]
      | true =>
        have hqi : |q i| ≤ b + 1 := by linarith only [hqcoord i, hcBound i, hrsmall]
        have hh := (mul_le_mul_of_nonneg_left hqi hl.le).trans
          (mul_le_mul_of_nonneg_right (hlh rfl) (show 0 ≤ b + 1 by linarith only [hb]))
        rw [mul_add, inv_mul_cancel₀ hb₀.ne', mul_one] at hh
        linarith only [hh, hbInv]
    obtain ⟨i, _, hi⟩ := exists_max_image (univ : Finset (Fin 4)) (fun i => |c i|) univ_nonempty
    have hn := norm_le_two_max c (abs_nonneg _) fun k => hi k (mem_univ k)
    have hloq : b⁻¹ / 3 ≤ euclidNorm q := by
      have hh := abs_diff_le (c i) (q i)
      rw [abs_sub_comm] at hh
      have hqi := hq i
      rw [hr] at hqi
      linarith only [hqi, hh, hmin, hn, covariance_coordinate_le_norm q i, inv_pos.mpr hb₀]
    have hhi : euclidNorm q ≤ 2 * b + 2 := by
      have hcoord (i : Fin 4) : |q i| ≤ b + 1 := by linarith only [hqcoord i, hcBound i, hrsmall]
      have h := norm_le_two_max q (by linarith only [hb]) hcoord
      linarith only [h]
    have hnq : euclidNorm p' = l * euclidNorm q := by
      rw [hpq, covariance_euclidNorm_smul, abs_of_pos hl]
    have hωlo : (b⁻¹ / 3 * l) ^ 2 / 16 ≤ latticeSymbol p' := by
      have hp' : b⁻¹ / 3 * l ≤ euclidNorm p' := by
        rw [hnq, mul_comm (b⁻¹ / 3)]
        exact mul_le_mul_of_nonneg_left hloq hl.le
      have hh := pow_le_pow_left₀ (by positivity : 0 ≤ b⁻¹ / 3 * l) hp' 2
      exact (div_le_div_of_nonneg_right hh (by norm_num)).trans (lattice_quadratic_wide p' hpwide)
    have hωhi : latticeSymbol p' ≤ (2 * b + 2) ^ 2 * l ^ 2 := by
      rw [covariance_latticeSymbol_eq]
      refine (covariance_dispersion_upper _).trans ?_
      rw [hnq, mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) hhi 2) (sq_nonneg _)
    have hωscaled : b⁻¹ ^ 2 / 144 ≤ l⁻¹ ^ 2 * latticeSymbol p' := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hωlo (sq_nonneg _))
      field_simp [hb₀.ne', hl.ne']
      norm_num
    have hωsmall : (l⁻¹ ^ 2) * latticeSymbol p' ≤ (2 * b + 2) ^ 2 := by
      refine (mul_le_mul_of_nonneg_left hωhi (sq_nonneg _)).trans_eq ?_
      field_simp [hl.ne']
    refine ⟨?_, ?_, ?_, hωhi⟩
    · apply lt_of_lt_of_le _ hωscaled
      have hpow : (144 : ℝ) < b ^ 4 := by
        have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8) hb 4
        linarith only [h]
      rw [inv_pow, inv_pow]
      field_simp [hb₀.ne']
      nlinarith only [hpow]
    · intro _
      apply hωsmall.trans_lt
      have h₂ : (2 * b + 2) < b ^ 2 / 2 := by
        have h := mul_nonneg (sub_nonneg.mpr hb) (by positivity : 0 ≤ b + 4)
        linarith only [h, hb]
      have hh := pow_lt_pow_left₀ h₂ (by positivity) two_ne_zero
      exact hh.trans_eq (by ring)
    · refine le_trans ?_ hωlo
      field_simp [hb₀.ne']
      nlinarith only [sq_nonneg l]

end Phi44.Proofs
