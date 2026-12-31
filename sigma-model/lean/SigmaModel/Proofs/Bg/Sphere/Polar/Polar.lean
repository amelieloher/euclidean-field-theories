module

public import SigmaModel.Statements.Bg.Sphere.Polar
public import SigmaModel.Proofs.Bg.Sphere.Polar.Caps
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# SpherePolarNormalizer and SpherePolar

The chord-ball bounds give the normalizer at L773–L775 and the mean chord at
L3836–L3839. The upper estimates integrate an exponential majorant by Tonelli.
-/

public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace SigmaModel.Bg

local instance (n : ℕ) : IsFiniteMeasure (sphUnif n) := by
  unfold sphUnif
  infer_instance

private theorem expMoment_integrable (d : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ d * Real.exp (-t)) (Ioi 0) := by
  simpa only [Real.rpow_one, Real.rpow_natCast] using
    (integrableOn_rpow_mul_exp_neg_rpow (s := (d : ℝ)) (p := 1)
      (by linarith [Nat.cast_nonneg (α := ℝ) d]) one_pos)

private theorem laplace_cap_formula {n : ℕ} (v : Sph n) {r : ℝ} (hr : 0 < r) :
    (∫⁻ q, ENNReal.ofReal (Real.exp (-(dist v q / r))) ∂sphUnif n) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) *
        sphUnif n (ball v (t * r)) := by
  let F : Sph n × ℝ → ℝ≥0∞ :=
    {p | dist v p.1 / r < p.2}.indicator fun p => ENNReal.ofReal (Real.exp (-p.2))
  have hF : Measurable F := by
    apply Measurable.indicator (by fun_prop)
    exact measurableSet_lt (by fun_prop) (by fun_prop)
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  have hq (q : Sph n) :
      (∫⁻ t, F (q, t) ∂ν) = ENNReal.ofReal (Real.exp (-(dist v q / r))) := by
    have hfun : (fun t => F (q, t)) =
        (Ioi (dist v q / r)).indicator (fun t => ENNReal.ofReal (Real.exp (-t))) := by
      funext t
      rfl
    have hsub : Ioi (dist v q / r) ⊆ Ioi (0 : ℝ) :=
      Ioi_subset_Ioi (div_nonneg dist_nonneg hr.le)
    rw [hfun, lintegral_indicator measurableSet_Ioi, show ν = volume.restrict (Ioi 0) from rfl,
      Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr hsub,
      ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi _) (.of_forall fun _ =>
        (Real.exp_pos _).le), integral_exp_neg_Ioi]
  have ht (t : ℝ) :
      (∫⁻ q, F (q, t) ∂sphUnif n) =
        ENNReal.ofReal (Real.exp (-t)) * sphUnif n (ball v (t * r)) := by
    have hfun : (fun q => F (q, t)) =
        (ball v (t * r)).indicator (fun _ => ENNReal.ofReal (Real.exp (-t))) := by
      funext q
      have hmem : ((q, t) : Sph n × ℝ) ∈ {p | dist v p.1 / r < p.2} ↔ q ∈ ball v (t * r) := by
        simp only [mem_ofPred_eq, mem_ball, div_lt_iff₀ hr, dist_comm]
      by_cases h : q ∈ ball v (t * r)
      · exact (Set.indicator_of_mem (hmem.mpr h) _).trans
          (Set.indicator_of_mem h (fun _ => ENNReal.ofReal (Real.exp (-t)))).symm
      · have h' := mt hmem.mp h
        exact (Set.indicator_of_notMem h' _).trans (Set.indicator_of_notMem h _).symm
    rw [hfun, lintegral_indicator_const measurableSet_ball, mul_comm]
  calc
    _ = ∫⁻ q, ∫⁻ t, F (q, t) ∂ν ∂sphUnif n := lintegral_congr hq |>.symm
    _ = ∫⁻ t, ∫⁻ q, F (q, t) ∂sphUnif n ∂ν := by
      rw [← lintegral_prod F hF.aemeasurable, lintegral_prod_symm' F hF]
    _ = _ := lintegral_congr ht

private theorem laplace_cap_upper {n : ℕ} {C : ℝ} (hC : 0 ≤ C) (v : Sph n)
    (hcap : ∀ s, 0 < s → sphUnif n (ball v s) ≤ ENNReal.ofReal (C * s ^ (n - 1)))
    {r : ℝ} (hr : 0 < r) :
    (∫ q, Real.exp (-(dist v q / r)) ∂sphUnif n) ≤
      C * (∫ t in Ioi (0 : ℝ), t ^ (n - 1) * Real.exp (-t)) * r ^ (n - 1) := by
  let K := ∫ t in Ioi (0 : ℝ), t ^ (n - 1) * Real.exp (-t)
  have hK : 0 ≤ K := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    exact mul_nonneg (pow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_pos _).le
  have hi : Integrable (fun q => Real.exp (-(dist v q / r))) (sphUnif n) := by
    have hcont : Continuous (fun q => Real.exp (-(dist v q / r))) := by fun_prop
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmoment : ENNReal.ofReal K =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (n - 1) * Real.exp (-t)) := by
    refine ofReal_integral_eq_lintegral_ofReal (expMoment_integrable _) ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    exact mul_nonneg (pow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_pos _).le
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ C * K * r ^ (n - 1))).mp ?_
  rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => (Real.exp_pos _).le),
    laplace_cap_formula v hr, mul_right_comm C K, ENNReal.ofReal_mul (by positivity), hmoment,
    ← lintegral_const_mul _ (by fun_prop)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
  refine (mul_le_mul_right (hcap _ (mul_pos ht hr)) _).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_pow]
  exact le_of_eq (by ring)

private theorem gaussian_lower {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (v : Sph n)
    {r : ℝ} (hr : 0 < r)
    (hcap : ENNReal.ofReal (c * r ^ (n - 1)) ≤ sphUnif n (ball v r)) :
    Real.exp (-1 / 2) * c * r ^ (n - 1) ≤
      ∫ q, Real.exp (-(dist v q / r) ^ 2 / 2) ∂sphUnif n := by
  let f := fun q => Real.exp (-(dist v q / r) ^ 2 / 2)
  have hi : Integrable f (sphUnif n) := by
    have hcont : Continuous f := by dsimp [f]; fun_prop
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmass : c * r ^ (n - 1) ≤ (sphUnif n).real (ball v r) := by
    simpa only [measureReal_def, ENNReal.toReal_ofReal (by positivity : 0 ≤ c * r ^ (n - 1))]
      using ENNReal.toReal_mono (measure_ne_top _ _) hcap
  calc
    _ ≤ (sphUnif n).real (ball v r) * Real.exp (-1 / 2) := by
      rw [mul_assoc, mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_right hmass (Real.exp_pos _).le
    _ = ∫ _ in ball v r, Real.exp (-1 / 2) ∂sphUnif n := by
      rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ q in ball v r, f q ∂sphUnif n := by
      refine integral_mono_ae (integrable_const _) hi.integrableOn ?_
      filter_upwards [ae_restrict_mem (μ := sphUnif n) measurableSet_ball] with q hq
      have hd : 0 ≤ dist v q / r := div_nonneg dist_nonneg hr.le
      have hlt : dist v q / r < 1 := (div_lt_iff₀ hr).2 (by simpa [dist_comm] using hq)
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg hd (sub_nonneg.mpr hlt.le)]
    _ ≤ _ := setIntegral_le_integral hi (.of_forall fun _ => (Real.exp_pos _).le)

private theorem gaussian_le_exp (x : ℝ) :
    Real.exp (-x ^ 2 / 2) ≤ Real.exp 1 * Real.exp (-x) := by
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (x - 1)])

private theorem chord_gaussian_le_exp (x : ℝ) :
    x * Real.exp (-x ^ 2 / 2) ≤ Real.exp 1 * Real.exp (-x) := by
  have h : x ≤ Real.exp (x ^ 2 / 4) :=
    (show x ≤ x ^ 2 / 4 + 1 by nlinarith [sq_nonneg (x - 2)]).trans (Real.add_one_le_exp _)
  calc
    _ ≤ Real.exp (x ^ 2 / 4) * Real.exp (-x ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (x - 2)])

private theorem noise_integrals (n : ℕ) (hn : 0 < n) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (v : Sph n) (r : ℝ), 0 < r → r ≤ 1 →
      let G := fun q : Sph n => Real.exp (-(dist v q / r) ^ 2 / 2)
      c * r ^ (n - 1) ≤ (∫ q, G q ∂sphUnif n) ∧
        (∫ q, G q ∂sphUnif n) ≤ C * r ^ (n - 1) ∧
        (∫ q, G q * dist v q ∂sphUnif n) ≤ C * r ^ (n - 1) * r := by
  obtain ⟨c, A, hc, hA, hl, hu⟩ := SpherePolar.cap_bounds n hn
  let K := ∫ t in Ioi (0 : ℝ), t ^ (n - 1) * Real.exp (-t)
  have hK : 0 ≤ K := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    exact mul_nonneg (pow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_pos _).le
  refine ⟨Real.exp (-1 / 2) * c, Real.exp 1 * (A * K + 1), by positivity, by positivity, ?_⟩
  intro v r hr hr₁ G
  have hcont : Continuous G := by dsimp [G]; fun_prop
  have hi : Integrable G (sphUnif n) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let E := fun q : Sph n => Real.exp (-(dist v q / r))
  have hE : Integrable E (sphUnif n) := by
    have hcontE : Continuous E := by dsimp [E]; fun_prop
    exact hcontE.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hL : (∫ q, E q ∂sphUnif n) ≤ (A * K + 1) * r ^ (n - 1) := by
    apply (laplace_cap_upper hA.le v (hu v) hr).trans
    exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hr.le _)
  refine ⟨gaussian_lower hc.le v hr (hl v r hr hr₁), ?_, ?_⟩
  · have hm := integral_mono hi (hE.const_mul (Real.exp 1))
      (fun q => gaussian_le_exp (dist v q / r))
    rw [integral_const_mul] at hm
    exact hm.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hL (Real.exp_pos _).le)
  · have hGc : Integrable (fun q => G q * dist v q) (sphUnif n) :=
      (hcont.mul (continuous_const.dist continuous_id))
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hm : (∫ q, G q * dist v q ∂sphUnif n) ≤
        ∫ q, (r * Real.exp 1) * E q ∂sphUnif n := by
      refine integral_mono hGc (hE.const_mul _) fun q => ?_
      have h := mul_le_mul_of_nonneg_left
        (chord_gaussian_le_exp (dist v q / r)) hr.le
      calc
        G q * dist v q = r * (dist v q / r * G q) := by field_simp
        _ ≤ _ := by simpa only [G, E, mul_assoc] using h
    rw [integral_const_mul] at hm
    exact hm.trans (by
      calc
        _ ≤ (r * Real.exp 1) * ((A * K + 1) * r ^ (n - 1)) :=
          mul_le_mul_of_nonneg_left hL (by positivity)
        _ = _ := by ring)

private theorem chord_exponent (b : ℝ) (hb : 0 < b) (x : ℝ) :
    -(x / (Real.sqrt b)⁻¹) ^ 2 / 2 = -b * x ^ 2 / 2 := by
  rw [div_inv_eq_mul, mul_pow, Real.sq_sqrt hb.le]
  ring

private theorem radius_le_one {b : ℝ} (hb : 1 ≤ b) : (Real.sqrt b)⁻¹ ≤ 1 := by
  have hs : 1 ≤ Real.sqrt b := by simpa using Real.sqrt_le_sqrt hb
  exact inv_le_one_of_one_le₀ hs

theorem SpherePolarNormalizer.proof : SpherePolarNormalizer.Stmt := by
  intro n hn
  obtain ⟨c, C, hc, hC, h⟩ := noise_integrals n hn
  refine ⟨c, C, hc, hC, ?_⟩
  intro b hb v
  have hb₀ : 0 < b := by positivity
  obtain ⟨hl, hu, _⟩ := h v (Real.sqrt b)⁻¹ (by positivity) (radius_le_one hb)
  have he : ((Real.sqrt b)⁻¹) ^ (n - 1) = b ^ (-(↑(n - 1) : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hb₀.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hb₀.le]
    congr 1
    ring
  exact ⟨by simpa only [chord_exponent b hb₀, he] using hl,
    by simpa only [chord_exponent b hb₀, he] using hu⟩

namespace SpherePolar

theorem outputDensity_nonneg {n : ℕ} (b : ℝ) (v q : Sph n) :
    0 ≤ outputDensity b v q := by
  unfold outputDensity
  exact div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le)

end SpherePolar

theorem SpherePolar.proof : SpherePolar.Stmt := by
  intro n hn
  obtain ⟨c, C, hc, hC, h⟩ := noise_integrals n hn
  refine ⟨C / c, div_pos hC hc, ?_⟩
  intro b hb v
  let r := (Real.sqrt b)⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  let G := fun q : Sph n => Real.exp (-(dist v q / r) ^ 2 / 2)
  let z := ∫ q, G q ∂sphUnif n
  obtain ⟨hz, _, hm⟩ := h v r hr (radius_le_one hb)
  have hz₀ : 0 < z := lt_of_lt_of_le (by positivity : 0 < c * r ^ (n - 1)) hz
  have hG (q : Sph n) : outputDensity b v q = G q / z := by
    have he (p : Sph n) : ‖(p : Amb n) - (v : Amb n)‖ = dist v p := by
      rw [dist_comm, Subtype.dist_eq, dist_eq_norm_sub]
    simp only [G, z, outputDensity, he, r, chord_exponent b (by positivity : 0 < b)]
  have hcG : Continuous G := by dsimp [G]; fun_prop
  have hfun : (fun q => outputDensity b v q * dist v q) =
      fun q => (G q * dist v q) / z := by
    funext q
    rw [hG]
    ring
  dsimp only
  rw [hfun]
  refine ⟨((hcG.mul (continuous_const.dist continuous_id)).div_const z)
    |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), ?_⟩
  have hInt : (∫ q, G q * dist v q / z ∂sphUnif n) =
      (∫ q, G q * dist v q ∂sphUnif n) / z := by
    simp only [div_eq_mul_inv, integral_mul_const]
  rw [hInt]
  calc
    _ ≤ C * r ^ (n - 1) * r / z := div_le_div_of_nonneg_right hm hz₀.le
    _ ≤ (C / c) * r := by
      apply (div_le_iff₀ hz₀).2
      calc
        C * r ^ (n - 1) * r = (C / c) * r * (c * r ^ (n - 1)) := by
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hz (by positivity)
    _ = _ := by simp only [r, div_eq_mul_inv]

end SigmaModel.Bg
