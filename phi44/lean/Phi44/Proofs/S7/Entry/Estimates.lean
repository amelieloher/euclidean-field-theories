module

public import Phi44.Proofs.S7.Entry.Path
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Curvature and higher derivative estimates for the site potential.
The leading curvature comparison follows the argument of lines 934–940,
using the stationary-point equation as in the archived
`Frontier/W1A/ShootComparison.lean`. -/

open MeasureTheory
open scoped ContDiff

namespace Phi44.Proofs.Entry

@[expose] public noncomputable def leadingCurvature (p : Parameters) (u : ℝ) : ℝ :=
  64 - 4096 * inverseScale p.mass p.mass_gt u ^ 2

@[expose] public noncomputable def scaledPotential (p : Parameters) (u : ℝ) : ℝ :=
  singleSitePotential p.mass p.g (u / √p.g)

@[expose] public noncomputable def scaledCurvature (p : Parameters) (u : ℝ) : ℝ :=
  p.g * iteratedDeriv 2 (scaledPotential p) u

private theorem saddleEnergy_contDiff (p : Parameters) :
    ContDiff ℝ ∞ (saddleEnergy p.mass p.mass_gt) := by
  have hm := contDiff_mode p.mass p.mass_gt
  exact ((contDiff_const.mul ((hm.sub contDiff_id).pow 2)).add
    (contDiff_const.mul (hm.pow 2))).add ((hm.pow 4).div_const 4)

public theorem scaledPotential_contDiff (p : Parameters) : ContDiff ℝ ∞ (scaledPotential p) := by
  rw [show scaledPotential p = fun u => saddleEnergy p.mass p.mass_gt u / p.g + correction p u
    from funext (sitePotential_eq_saddle_add p)]
  exact ((saddleEnergy_contDiff p).div_const _).add (correction_contDiff p)

public theorem sitePotential_contDiff (p : Parameters) :
    ContDiff ℝ ∞ (singleSitePotential p.mass p.g) := by
  have he : singleSitePotential p.mass p.g = fun u => scaledPotential p (√p.g * u) := by
    funext u
    unfold scaledPotential
    rw [mul_comm (√p.g), mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr p.gpos).ne']
  rw [he]
  exact (scaledPotential_contDiff p).comp (contDiff_const.mul contDiff_id)

public theorem sitePotential_even (mass g u : ℝ) :
    singleSitePotential mass g (-u) = singleSitePotential mass g u := by
  unfold singleSitePotential
  congr 2
  rw [← integral_neg_eq_self (f := fun s : ℝ =>
    Real.exp (-32 * (s - u) ^ 2 - mass / 2 * s ^ 2 - g / 4 * s ^ 4))]
  congr 1
  funext s
  congr 1
  ring

public theorem siteDerivative_eq_scaled (p : Parameters) (k : ℕ) (u : ℝ) :
    iteratedDeriv (k + 2) (singleSitePotential p.mass p.g) u =
      (√p.g) ^ k * iteratedDeriv k (scaledCurvature p) (√p.g * u) := by
  have he : singleSitePotential p.mass p.g = fun v => scaledPotential p (√p.g * v) := by
    funext v
    unfold scaledPotential
    rw [mul_comm (√p.g), mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr p.gpos).ne']
  rw [he, iteratedDeriv_comp_const_mul ((scaledPotential_contDiff p).of_le (by simp)) _]
  have hD : iteratedDeriv (k + 2) (scaledPotential p) =
      iteratedDeriv k (iteratedDeriv 2 (scaledPotential p)) := by
    rw [show k + 2 = (k + 1) + 1 by omega, iteratedDeriv_succ', iteratedDeriv_succ']
    rw [show (2 : ℕ) = (0 + 1) + 1 by rfl, iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_zero]
  unfold scaledCurvature
  rw [hD, pow_add, Real.sq_sqrt p.gpos.le, iteratedDeriv_const_mul_field]
  exact mul_assoc _ _ _

public theorem scaledCurvature_eq (p : Parameters) :
    scaledCurvature p = fun u => leadingCurvature p u + p.g * iteratedDeriv 2 (correction p) u := by
  funext u
  rw [scaledCurvature, show scaledPotential p =
    (fun v => saddleEnergy p.mass p.mass_gt v / p.g + correction p v)
    from funext (sitePotential_eq_saddle_add p)]
  have hs := (saddleEnergy_contDiff p).div_const p.g
  rw [iteratedDeriv_fun_add (hs.of_le (by simp)).contDiffAt
    ((correction_contDiff p).of_le (by simp)).contDiffAt,
    show (fun v => saddleEnergy p.mass p.mass_gt v / p.g) =
      (fun v => p.g⁻¹ * saddleEnergy p.mass p.mass_gt v) from
      funext fun _ => by rw [div_eq_inv_mul],
    iteratedDeriv_const_mul_field, iteratedDeriv_two_saddleEnergy, leadingCurvature]
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ p.gpos.ne', one_mul]

private theorem smooth_two {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (iteratedDeriv 2 f) := by
  rw [show (2 : ℕ) = (0 + 1) + 1 by rfl, iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_zero]
  exact (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf).2).2

public theorem scaledCurvature_contDiff (p : Parameters) : ContDiff ℝ ∞ (scaledCurvature p) :=
  contDiff_const.mul (smooth_two (scaledPotential_contDiff p))

public theorem scaledCurvature_deriv_bound (k : ℕ) :
    ∃ C ≥ 0, ∀ p u, |iteratedDeriv k (scaledCurvature p) u| ≤ C := by
  obtain ⟨C, hC, hc⟩ := leadingCurvature_bound k
  obtain ⟨D, hD, hd⟩ := correction_deriv_bound (k + 1)
  have he (p : Parameters) : ContDiff ℝ ∞ (leadingCurvature p) := by
    have h₀ : ContDiff ℝ ∞ (fun v => p.g * iteratedDeriv 2 (correction p) v) :=
      contDiff_const.mul (smooth_two (correction_contDiff p))
    have hh := (scaledCurvature_contDiff p).sub h₀
    rw [scaledCurvature_eq] at hh
    simpa only [add_sub_cancel_right] using hh
  refine ⟨C + D, add_nonneg hC hD, fun p u => ?_⟩
  rw [scaledCurvature_eq, iteratedDeriv_fun_add ((he p).of_le (by simp)).contDiffAt
    ((contDiff_const.mul (smooth_two (correction_contDiff p))).of_le
      (show (k : ℕ∞ω) ≤ ∞ by simp)).contDiffAt,
    iteratedDeriv_const_mul_field]
  have hcomp : iteratedDeriv k (iteratedDeriv 2 (correction p)) =
      iteratedDeriv (k + 1 + 1) (correction p) := by
    rw [show (k + 1 + 1) = k + 2 by omega, iteratedDeriv_eq_iterate,
      iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, Function.iterate_add_apply]
  rw [hcomp]
  refine (abs_add_le ..).trans (add_le_add (hc p u) ?_)
  rw [abs_mul, abs_of_pos p.gpos]
  simpa only [one_mul] using mul_le_mul p.gle (hd p u) (abs_nonneg _) zero_le_one

private theorem mode_zero (p : Parameters) : mode p.mass p.mass_gt 0 = 0 := by
  have h := mode_neg p.mass p.mass_gt 0
  rw [neg_zero] at h
  linarith only [h]

private theorem leadingCurvature_formula (p : Parameters) (u : ℝ) :
    leadingCurvature p u - leadingCurvature p 0 =
      3 * mode p.mass p.mass_gt u ^ 2 /
        ((1 + p.mass / 64) * (1 + p.mass / 64 + 3 * mode p.mass p.mass_gt u ^ 2 / 64)) := by
  have hs (v : ℝ) : inverseScale p.mass p.mass_gt v ^ 2 =
      (precision p.mass (mode p.mass p.mass_gt v))⁻¹ := by
    rw [← one_div, eq_div_iff (precision_pos p.mass_gt _).ne']
    exact inverseScale_sq p.mass p.mass_gt v
  have hp := precision_pos p.mass_gt (mode p.mass p.mass_gt u)
  have hq : 0 < 64 + p.mass := by linarith only [p.mass_gt]
  unfold leadingCurvature
  rw [hs, hs, mode_zero]
  unfold precision at *
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero]
  have hP : (1 + p.mass / 64) ≠ 0 := by linarith only [hq]
  have hP' : (1 + p.mass / 64 + 3 * mode p.mass p.mass_gt u ^ 2 / 64) ≠ 0 := by
    linarith only [hp]
  field_simp [hq.ne', hp.ne', hP, hP']
  ring

public theorem leadingCurvature_zero (p : Parameters) :
    leadingCurvature p 0 = p.mass / (1 + p.mass / 64) := by
  have hp := precision_pos p.mass_gt (mode p.mass p.mass_gt 0)
  have hs := inverseScale_sq p.mass p.mass_gt 0
  rw [mode_zero] at hp hs
  have he : inverseScale p.mass p.mass_gt 0 ^ 2 = (precision p.mass 0)⁻¹ := by
    rw [← one_div, eq_div_iff hp.ne']
    exact hs
  rw [leadingCurvature, he]
  unfold precision at *
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero] at *
  have hf : 1 + p.mass / 64 ≠ 0 := by linarith only [hp]
  field_simp [hp.ne', hf]
  ring

public theorem leadingCurvature_comparable (p : Parameters) (hupper : p.mass ≤ 1) (u : ℝ) :
    (1 / 4 : ℝ) * min (u ^ 2) 1 ≤ leadingCurvature p u - leadingCurvature p 0 ∧
      leadingCurvature p u - leadingCurvature p 0 ≤ 128 * min (u ^ 2) 1 := by
  let m := mode p.mass p.mass_gt u
  let P := 1 + p.mass / 64
  have hP₀ : 1 / 2 ≤ P := by dsimp [P]; linarith only [p.lower]
  have hP₁ : P ≤ 3 / 2 := by dsimp [P]; linarith only [hupper]
  have hP : 0 < P := by linarith only [hP₀]
  have hmode : P * m + m ^ 3 / 64 = u := mode_spec p.mass p.mass_gt u
  have hvol : 0 ≤ 3 * m ^ 2 / 64 := by positivity
  have hden : 0 < P * (P + 3 * m ^ 2 / 64) := mul_pos hP (by linarith only [hP, hvol])
  have hab : |u| = |m| * (P + m ^ 2 / 64) := by
    rw [← hmode, show P * m + m ^ 3 / 64 = m * (P + m ^ 2 / 64) by ring, abs_mul,
      abs_of_pos (show 0 < P + m ^ 2 / 64 by linarith only [hP, sq_nonneg m])]
  have hm_upper : |m| ≤ 2 * |u| := by
    have hh := mul_le_mul_of_nonneg_left
      (show 1 / 2 ≤ P + m ^ 2 / 64 by linarith only [hP₀, sq_nonneg m]) (abs_nonneg m)
    rw [← hab] at hh
    linarith only [hh]
  have hn : min (u ^ 2) 1 / 4 ≤ m ^ 2 := by
    by_cases hm : m ^ 2 ≤ 1 / 4
    · have hfac : P + m ^ 2 / 64 ≤ 2 := by linarith only [hP₁, hm]
      have hbound := mul_le_mul_of_nonneg_left hfac (abs_nonneg m)
      rw [← hab, mul_comm |m|] at hbound
      have hh := pow_le_pow_left₀ (abs_nonneg u) hbound 2
      rw [sq_abs, mul_pow, sq_abs] at hh
      linarith only [hh, min_le_left (u ^ 2) (1 : ℝ)]
    · linarith only [le_of_not_ge hm, min_le_right (u ^ 2) (1 : ℝ)]
  rw [leadingCurvature_formula]
  change _ ≤ 3 * m ^ 2 / (P * (P + 3 * m ^ 2 / 64)) ∧ _ ≤ _
  constructor
  · apply (le_div_iff₀ hden).mpr
    let a := (1 / 4 : ℝ) * min (u ^ 2) 1
    have ha₀ : 0 ≤ a := by dsimp [a]; positivity
    have ha₁ : a ≤ 1 / 4 := by dsimp [a]; linarith only [min_le_right (u ^ 2) 1]
    have ha : a ≤ m ^ 2 := by linarith only [hn, show a = min (u ^ 2) 1 / 4 by unfold a; ring]
    have hbase := mul_le_mul (mul_le_mul hP₁ hP₁ hP.le (by norm_num)) ha
      ha₀ (by norm_num : (0 : ℝ) ≤ 3 / 2 * (3 / 2))
    have hsmall := mul_le_mul (mul_le_mul_of_nonneg_right hP₁ hvol) ha₁ ha₀
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) hvol)
    change a * (P * (P + 3 * m ^ 2 / 64)) ≤ _
    nlinarith only [hbase, hsmall, sq_nonneg m]
  · have hden₀ : (1 / 4 : ℝ) ≤ P * (P + 3 * m ^ 2 / 64) := by
      have hh := mul_le_mul hP₀ (le_add_of_le_of_nonneg hP₀ hvol)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) hP.le
      linarith only [hh]
    have hfirst : 3 * m ^ 2 / (P * (P + 3 * m ^ 2 / 64)) ≤ 128 * u ^ 2 := by
      have hh := pow_le_pow_left₀ (abs_nonneg m) hm_upper 2
      rw [sq_abs, mul_pow, sq_abs] at hh
      apply (div_le_iff₀ hden).mpr
      have hd := mul_le_mul_of_nonneg_left hden₀ (by positivity : 0 ≤ 128 * u ^ 2)
      linarith only [hh, hd, sq_nonneg u]
    have hsecond : 3 * m ^ 2 / (P * (P + 3 * m ^ 2 / 64)) ≤ 128 := by
      apply (div_le_iff₀ hden).mpr
      have hh := mul_le_mul_of_nonneg_right hP₀ hvol
      nlinarith only [hh, sq_nonneg P]
    rw [mul_min_of_nonneg _ _ (by norm_num), mul_one]
    exact le_min hfirst hsecond

public theorem iteratedDeriv_reflect {f : ℝ → ℝ} (hf : ∀ x, f (-x) = f x)
    (k : ℕ) (u : ℝ) :
    iteratedDeriv k f u = (-1 : ℝ) ^ k * iteratedDeriv k f (-u) := by
  simpa only [funext hf, smul_eq_mul] using iteratedDeriv_comp_neg k f u

public theorem abs_change_at_critical {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hz : deriv f 0 = 0) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ x, |iteratedDeriv 2 f x| ≤ M) (u : ℝ) :
    |f u - f 0| ≤ M * u ^ 2 := by
  have hd := (contDiff_infty_iff_deriv.mp hf).2
  have hD (v : ℝ) : |deriv f v| ≤ M * |v| := by
    have hh := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := deriv f) (s := Set.univ) (x := 0) (y := v)
      (fun x _ => hd.differentiable (by simp) x)
      (fun x _ => by
        simpa only [Real.norm_eq_abs, show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ,
          iteratedDeriv_one, iteratedDeriv_zero] using hb x) convex_univ (Set.mem_univ _) (Set.mem_univ _)
    simpa only [hz, sub_zero, Real.norm_eq_abs] using hh
  have hs (x : ℝ) (hx : x ∈ Set.Icc (-|u|) |u|) : ‖deriv f x‖ ≤ M * |u| :=
    (hD x).trans (mul_le_mul_of_nonneg_left (abs_le.mpr hx) hM)
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := f) (s := Set.Icc (-|u|) |u|) (x := 0) (y := u)
    (fun x _ => hf.differentiable (by simp) x) hs (convex_Icc ..)
    ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩ ⟨neg_abs_le _, le_abs_self _⟩
  simpa only [sub_zero, Real.norm_eq_abs, mul_assoc, ← pow_two, sq_abs] using hh

private theorem correction_even (p : Parameters) (u : ℝ) :
    correction p (-u) = correction p u := by
  have he (v : ℝ) := sitePotential_eq_saddle_add p v
  have h₀ : saddleEnergy p.mass p.mass_gt (-u) = saddleEnergy p.mass p.mass_gt u := by
    simp only [saddleEnergy, mode_neg, neg_sub_neg, neg_sq]
    ring
  have hh := he (-u)
  rw [h₀, neg_div, sitePotential_even] at hh
  linarith only [he u, hh]

public theorem curvature_comparable :
    ∃ C ≥ 0, ∃ d > 0, ∀ (p : Parameters), p.mass ≤ 1 → p.g ≤ d → ∀ u,
      (1 / 8 : ℝ) * min (u ^ 2) 1 ≤ scaledCurvature p u - scaledCurvature p 0 ∧
        scaledCurvature p u - scaledCurvature p 0 ≤ (128 + C) * min (u ^ 2) 1 := by
  obtain ⟨C₂, hC₂, hb₂⟩ := correction_deriv_bound 1
  obtain ⟨C₄, hC₄, hb₄⟩ := correction_deriv_bound 3
  let C := 2 * C₂ + C₄ + 1
  have hC : 0 < C := by dsimp [C]; linarith only [hC₂, hC₄]
  refine ⟨C, hC.le, 1 / (8 * C), by positivity, fun p hp hg u => ?_⟩
  let f := iteratedDeriv 2 (correction p)
  have hf := smooth_two (correction_contDiff p)
  have h₂ (x : ℝ) : |f x| ≤ C₂ := hb₂ p x
  have h₄ (x : ℝ) : |iteratedDeriv 2 f x| ≤ C₄ := by
    have hh : iteratedDeriv 2 f = iteratedDeriv 4 (correction p) := by
      unfold f
      simp only [iteratedDeriv_eq_iterate, show (4 : ℕ) = 2 + 2 by rfl, Function.iterate_add_apply]
    rw [hh]
    exact hb₄ p x
  have he (x : ℝ) : f (-x) = f x := by
    simpa only [f, neg_sq, one_pow, one_mul] using
      (iteratedDeriv_reflect (correction_even p) 2 x).symm
  have hderiv : deriv f 0 = 0 := by
    have hh := iteratedDeriv_reflect he 1 0
    simp only [neg_zero, pow_one, iteratedDeriv_one, neg_one_mul] at hh
    linarith only [hh]
  have hmin : |f u - f 0| ≤ C * min (u ^ 2) 1 := by
    rw [mul_min_of_nonneg _ _ hC.le, mul_one]
    refine le_min ?_ ?_
    · exact (abs_change_at_critical hf hderiv hC₄ h₄ u).trans
        (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith only [hC₂]) (sq_nonneg _))
    · exact (abs_sub ..).trans (by have hu := h₂ u; have h0 := h₂ 0; dsimp [C]; linarith)
  have hh := mul_le_mul_of_nonneg_left hmin p.gpos.le
  rw [show p.g * |f u - f 0| = |p.g * (f u - f 0)| by rw [abs_mul, abs_of_pos p.gpos]] at hh
  rw [abs_le] at hh
  have hgC : p.g * C ≤ 1 / 8 := by
    have h := (le_div_iff₀ (by positivity : 0 < 8 * C)).mp hg
    linarith only [h]
  have hm : 0 ≤ min (u ^ 2) (1 : ℝ) := by positivity
  have hsmall := mul_le_mul_of_nonneg_right hgC hm
  have hb := mul_le_mul_of_nonneg_right p.gle (mul_nonneg hC.le hm)
  obtain ⟨hl, hu⟩ := leadingCurvature_comparable p hp u
  rw [scaledCurvature_eq]
  change _ ≤ (leadingCurvature p u + p.g * f u) - (leadingCurvature p 0 + p.g * f 0) ∧ _ ≤ _
  constructor
  · linarith only [hl, hh.1, hsmall]
  · linarith only [hu, hh.2, hb]

public theorem curvature_zero_error :
    ∃ C ≥ 0, ∀ (p : Parameters), |scaledCurvature p 0 - p.mass / (1 + p.mass / 64)| ≤ C * p.g := by
  obtain ⟨C, hC, h⟩ := correction_deriv_bound 1
  refine ⟨C, hC, fun p => ?_⟩
  rw [scaledCurvature_eq]
  change |leadingCurvature p 0 + p.g * iteratedDeriv 2 (correction p) 0 -
    p.mass / (1 + p.mass / 64)| ≤ C * p.g
  rw [leadingCurvature_zero, add_sub_cancel_left, abs_mul, abs_of_pos p.gpos, mul_comm C]
  exact mul_le_mul_of_nonneg_left (h p 0) p.gpos.le


end Phi44.Proofs.Entry
