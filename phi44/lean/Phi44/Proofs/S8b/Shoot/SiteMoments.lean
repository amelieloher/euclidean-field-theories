module

public import Phi44.Statements.Foundations.S7.FirstObservationPosterior
public import Phi44.Proofs.S7.Entry.Mode
import Phi44.Proofs.S7.Entry.Scalar
import Mathlib.Tactic.Linarith

/-! Uniform moments around the one-site posterior mode. The affine
rescaling is the one in paper lines 920–926, used in the Taylor estimate
at lines 2280–2289. -/

namespace Phi44.Proofs

open MeasureTheory Entry

private theorem shooting_site_mode_bound {mass : ℝ} (hmass : -64 < mass)
    (hlo : -1 ≤ mass) (u : ℝ) : |mode mass hmass u| ≤ 2 * |u| := by
  let m := mode mass hmass u
  have he : (1 + mass / 64 + m ^ 2 / 64) * m = u := by
    calc
      _ = (1 + mass / 64) * m + m ^ 3 / 64 := by ring
      _ = u := mode_spec mass hmass u
  have hC : 1 / 2 ≤ 1 + mass / 64 + m ^ 2 / 64 := by
    linarith only [hlo, sq_nonneg m]
  have h := mul_le_mul_of_nonneg_right hC (abs_nonneg m)
  rw [← abs_of_nonneg (show 0 ≤ 1 + mass / 64 + m ^ 2 / 64 by linarith only [hC]),
    ← abs_mul, he] at h
  change |m| ≤ 2 * |u|
  linarith only [h]

private theorem shooting_site_affine_integral
    {mass g u : ℝ} (hg : 0 < g) (hg₁ : g ≤ 1) (hmass : -64 < mass) (hlo : -1 ≤ mass)
    (f : ℝ → ℝ) :
    let m := mode mass hmass (√g * u)
    let σ := inverseScale mass hmass (√g * u)
    let x := m / √g
    let A := cubic mass g hmass (√g * u)
    let B := quartic mass g hmass (√g * u)
    (∀ z, z ^ 2 / 6 ≤ z ^ 2 / 2 + A * z ^ 3 + B * z ^ 4) ∧
    2 * Real.exp (-3) ≤ centeredMoment 0 A B ∧
    (∫ s, f s ∂singleSiteFirstPosterior mass g u) =
      (∫ z, centeredKernel A B z * f (x + σ * z)) / centeredMoment 0 A B := by
  intro m σ x A B
  let V (s : ℝ) := 32 * (s - u) ^ 2 + mass / 2 * s ^ 2 + g / 4 * s ^ 4
  have h := centeredQuartic_identity mass g u hg hmass
  change 0 < σ ∧ 0 < B ∧ A ^ 2 ≤ 4 * B / 3 ∧
    ∀ z, V (x + σ * z) - V x = z ^ 2 / 2 + A * z ^ 3 + B * z ^ 4 at h
  obtain ⟨hσ, hB, hAB, hid⟩ := h
  have hker := centeredQuartic_lower hB.le hAB
  obtain ⟨_, hσ₁, hq⟩ := scale_le_one mass hmass hlo (√g * u)
  change |m * σ| ≤ 1 at hq
  have hg' : √g ≤ 1 := by nlinarith only [Real.sq_sqrt hg.le, Real.sqrt_nonneg g, hg₁]
  have ha : |A| ≤ 1 := by
    change |√g * m * σ ^ 3| ≤ 1
    rw [show √g * m * σ ^ 3 = √g * (m * σ) * σ ^ 2 by ring, abs_mul, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg g), abs_of_nonneg (sq_nonneg σ)]
    calc
      _ ≤ (1 * 1) * 1 := mul_le_mul (mul_le_mul hg' hq (abs_nonneg _) zero_le_one)
        (pow_le_one₀ hσ.le hσ₁) (sq_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have hb : |B| ≤ 1 := by
    rw [abs_of_pos hB]
    change g * σ ^ 4 / 4 ≤ 1
    have hh := mul_le_mul hg₁ (pow_le_one₀ hσ.le hσ₁ (n := 4)) (pow_nonneg hσ.le _) zero_le_one
    linarith only [hh]
  have hnorm := centeredMoment_zero_lower ha hb hker
  have hz : 0 < centeredMoment 0 A B := lt_of_lt_of_le (by positivity) hnorm
  refine ⟨hker, hnorm, ?_⟩
  have hshift (F : ℝ → ℝ) : (∫ y : ℝ, F y) = σ * ∫ z : ℝ, F (x + σ * z) := by
    have hh := Measure.integral_comp_mul_left (fun s => F (x + s)) σ
    rw [abs_of_pos (inv_pos.mpr hσ), integral_add_left_eq_self x (f := F)] at hh
    simp only [smul_eq_mul] at hh
    rw [hh, ← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul]
  have hexp (z : ℝ) : Real.exp (-V (x + σ * z)) = Real.exp (-V x) * centeredKernel A B z := by
    rw [centeredKernel, ← Real.exp_add]
    congr 1
    linarith only [hid z]
  have hnormalizer : (∫ s : ℝ, Real.exp (-V s)) =
      σ * Real.exp (-V x) * centeredMoment 0 A B := by
    rw [hshift (fun s => Real.exp (-V s))]
    simp_rw [hexp]
    rw [integral_const_mul, mul_assoc]
    simp only [centeredMoment, pow_zero, one_mul]
  have hpost : singleSiteFirstPosterior mass g u = (volume : Measure ℝ).tilted (fun s => -V s) := by
    unfold singleSiteFirstPosterior
    congr 1
    funext s
    dsimp only [V]
    ring
  rw [hpost, integral_tilted, hnormalizer]
  have hpoint (z : ℝ) :
      (Real.exp (-V (x + σ * z)) / (σ * Real.exp (-V x) * centeredMoment 0 A B)) * f (x + σ * z) =
        σ⁻¹ * (centeredKernel A B z * f (x + σ * z) / centeredMoment 0 A B) := by
    rw [hexp]
    field_simp [hσ.ne', (Real.exp_pos _).ne', hz.ne']
  change (∫ s, (Real.exp (-V s) / (σ * Real.exp (-V x) * centeredMoment 0 A B)) * f s) = _
  rw [hshift (fun s => (Real.exp (-V s) / (σ * Real.exp (-V x) * centeredMoment 0 A B)) * f s)]
  simp_rw [hpoint]
  rw [integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul, integral_div]

/-- Every even moment around the stationary point is bounded independently
of observed field, coupling and bare mass in the shooting range. -/
public theorem shooting_site_centered_even_moments (k : ℕ) :
    ∃ C ≥ 0, ∀ {mass g u : ℝ} (_ : 0 < g) (_ : g ≤ 1)
      (hmass : -64 < mass) (_ : -1 ≤ mass),
      let x := mode mass hmass (√g * u) / √g
      |x| ≤ 2 * |u| ∧
      Integrable (fun s => (s - x) ^ (2 * k)) (singleSiteFirstPosterior mass g u) ∧
      (∫ s, (s - x) ^ (2 * k) ∂singleSiteFirstPosterior mass g u) ≤ C := by
  obtain ⟨C, hC, hbound⟩ := centeredMoment_bound (2 * k)
  refine ⟨C / (2 * Real.exp (-3)), by positivity, ?_⟩
  intro mass g u hg hg₁ hmass hlo x
  have hx : |x| ≤ 2 * |u| := by
    have h := shooting_site_mode_bound hmass hlo (√g * u)
    have hs := Real.sqrt_pos.mpr hg
    dsimp only [x]
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
    rw [abs_mul, abs_of_pos hs, show 2 * (√g * |u|) = 2 * |u| * √g by ring] at h
    exact h
  let σ := inverseScale mass hmass (√g * u)
  let A := cubic mass g hmass (√g * u)
  let B := quartic mass g hmass (√g * u)
  obtain ⟨hker, hnorm, hint⟩ := shooting_site_affine_integral hg hg₁ hmass hlo
    (fun s => (s - x) ^ (2 * k))
  change (∀ z, z ^ 2 / 6 ≤ z ^ 2 / 2 + A * z ^ 3 + B * z ^ 4) at hker
  change 2 * Real.exp (-3) ≤ centeredMoment 0 A B at hnorm
  have hpos : 0 < centeredMoment 0 A B := lt_of_lt_of_le (by positivity) hnorm
  change (∫ s, (s - x) ^ (2 * k) ∂singleSiteFirstPosterior mass g u) =
    (∫ z, centeredKernel A B z * ((x + σ * z) - x) ^ (2 * k)) / centeredMoment 0 A B at hint
  simp only [add_sub_cancel_left, mul_pow] at hint
  have hnum :
      (∫ z, centeredKernel A B z * (σ ^ (2 * k) * z ^ (2 * k))) =
        σ ^ (2 * k) * centeredMoment (2 * k) A B := by
    simp_rw [show ∀ z : ℝ, centeredKernel A B z * (σ ^ (2 * k) * z ^ (2 * k)) =
      σ ^ (2 * k) * (z ^ (2 * k) * centeredKernel A B z) from fun z => by ring]
    rw [integral_const_mul]
    rfl
  rw [hnum] at hint
  obtain ⟨hσ, hσ₁, _⟩ := scale_le_one mass hmass hlo (√g * u)
  have hc' : centeredMoment (2 * k) A B ≤ C := (le_abs_self _).trans (hbound hker)
  have hbc : σ ^ (2 * k) * centeredMoment (2 * k) A B ≤ C := by
    calc
      _ ≤ σ ^ (2 * k) * C := mul_le_mul_of_nonneg_left hc' (pow_nonneg hσ.le _)
      _ ≤ _ := mul_le_of_le_one_left hC (pow_le_one₀ hσ.le hσ₁)
  refine ⟨hx, ?_, ?_⟩
  · have hnpos : 0 < centeredMoment (2 * k) A B := by
      apply (integral_pos_iff_support_of_nonneg_ae ?_ (centeredMoment_integrable _ hker)).mpr
      · apply lt_of_lt_of_le (show 0 < volume (Set.Ioo (1 : ℝ) 2) by rw [Real.volume_Ioo]; norm_num)
        apply measure_mono
        intro z hz
        exact mul_ne_zero (pow_ne_zero _ (lt_trans zero_lt_one hz.1).ne') (Real.exp_pos _).ne'
      · exact Filter.Eventually.of_forall fun z => mul_nonneg
          ((even_two_mul k).pow_nonneg z) (Real.exp_pos _).le
    apply Integrable.of_integral_ne_zero
    rw [hint]
    exact (div_pos (mul_pos (pow_pos hσ _) hnpos) hpos).ne'
  · rw [hint]
    exact (div_le_div_of_nonneg_right hbc hpos.le).trans (div_le_div_of_nonneg_left hC (by positivity) hnorm)

/-- The weights used in the cumulant bounds have uniformly bounded
moments. Each fixed power is integrable under the posterior. -/
public theorem shooting_site_mode_weight_moments (k : ℕ) :
    ∃ C ≥ 0, ∀ {mass g u : ℝ} (_ : 0 < g) (_ : g ≤ 1)
      (hmass : -64 < mass) (_ : -1 ≤ mass) [IsProbabilityMeasure (singleSiteFirstPosterior mass g u)],
      let x := mode mass hmass (√g * u) / √g
      let F (s : ℝ) := (1 + |s - x|) ^ k
      Integrable F (singleSiteFirstPosterior mass g u) ∧
        (∫ s, F s ∂singleSiteFirstPosterior mass g u) ≤ C := by
  obtain ⟨C, hC, hc⟩ := shooting_site_centered_even_moments k
  refine ⟨2 ^ k * (1 + C), by positivity, ?_⟩
  intro mass g u hg hg₁ hmass hlo _ x F
  obtain ⟨_, hi, hI⟩ := hc hg hg₁ hmass hlo (u := u)
  change Integrable (fun s => (s - x) ^ (2 * k)) (singleSiteFirstPosterior mass g u) at hi
  change (∫ s, (s - x) ^ (2 * k) ∂singleSiteFirstPosterior mass g u) ≤ C at hI
  let G (s : ℝ) := 2 ^ k * (1 + (s - x) ^ (2 * k))
  have hG : Integrable G (singleSiteFirstPosterior mass g u) :=
    ((integrable_const (1 : ℝ)).add hi).const_mul _
  have hF (s : ℝ) : 0 ≤ F s := by dsimp [F]; positivity
  have hle (s : ℝ) : F s ≤ G s := by
    have habs : |s - x| ^ (2 * k) = (s - x) ^ (2 * k) := by
      rw [← abs_pow, abs_of_nonneg ((even_two_mul k).pow_nonneg _)]
    by_cases h : |s - x| ≤ 1
    · apply (pow_le_pow_left₀ (by positivity : 0 ≤ 1 + |s - x|)
        (show 1 + |s - x| ≤ 2 by linarith only [h]) k).trans
      exact le_mul_of_one_le_right (by positivity)
        (le_add_of_nonneg_right ((even_two_mul k).pow_nonneg _))
    · have h₁ : 1 ≤ |s - x| := (lt_of_not_ge h).le
      calc
        F s ≤ (2 * |s - x|) ^ k :=
          pow_le_pow_left₀ (by positivity) (by linarith only [h₁]) k
        _ = 2 ^ k * |s - x| ^ k := mul_pow .. 
        _ ≤ 2 ^ k * |s - x| ^ (2 * k) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ (by omega)) (by positivity)
        _ ≤ G s := by
          rw [habs]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  have hiF : Integrable F (singleSiteFirstPosterior mass g u) :=
    hG.mono' (by dsimp [F]; fun_prop)
      (Filter.Eventually.of_forall fun s => by rw [Real.norm_eq_abs, abs_of_nonneg (hF s)]; exact hle s)
  refine ⟨hiF, (integral_mono hiF hG hle).trans ?_⟩
  dsimp only [G]
  rw [integral_const_mul, integral_add (integrable_const _) hi, integral_const, probReal_univ, one_smul]
  exact mul_le_mul_of_nonneg_left (add_le_add_right hI 1) (by positivity)

end Phi44.Proofs
