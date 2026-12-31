module

public import SigmaModel.Statements.Replace.Spread
public import SigmaModel.Proofs.Compact.Profiles.PenaltyBounds
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Uniform radial penalty estimates for CompactReplaceGrowth, P2:L1282–1290. -/

public section

open MeasureTheory Set
open SigmaModel.Compact SigmaModel.Replace SigmaModel.CompactProfiles

namespace SigmaModel.ReplaceGrowth

noncomputable section

private theorem growth_upper_power (f : PassProfile 1 2) {u : ℝ} (hu : 1 ≤ u) :
    growth (fun v => 1 - f.f v) u ≤ u ^ (1 / 4 : ℝ) := by
  let g := fun v => (1 - f.f v) / v
  have hg : ContinuousOn g (Icc 1 u) := by
    apply (continuous_const.sub f.smooth.continuous).continuousOn.div continuous_id.continuousOn
    intro x hx
    exact ne_of_gt (zero_lt_one.trans_le hx.1)
  have hzero : (∫ v in (0 : ℝ)..1, g v) = 0 := by
    calc
      _ = ∫ v in (0 : ℝ)..1, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro v hv
        simp [g, f.one v (hv.2.trans_eq (max_eq_right (by norm_num : (0 : ℝ) ≤ 1)))]
      _ = 0 := intervalIntegral.integral_zero
  have h01 : IntervalIntegrable g volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    apply (continuous_const (y := (0 : ℝ))).continuousOn.congr
    intro x hx
    simp [g, f.one x (hx.2.trans_eq (max_eq_right (by norm_num : (0 : ℝ) ≤ 1)))]
  have hg' : IntervalIntegrable g volume 1 u :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hu])
  have hi := intervalIntegral.integral_add_adjacent_intervals h01 hg'
  rw [hzero, zero_add] at hi
  have hle : (∫ v in (1 : ℝ)..u, g v) ≤ ∫ v in (1 : ℝ)..u, v⁻¹ := by
    apply intervalIntegral.integral_mono_on hu hg'
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hu]
      exact continuousOn_inv₀.mono (fun x hx => ne_of_gt (zero_lt_one.trans_le hx.1))
    · intro v hv
      dsimp [g]
      rw [← one_div]
      exact div_le_div_of_nonneg_right (by linarith [(f.bounds v).1]) (by linarith [hv.1])
  rw [integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le hu), div_one] at hle
  unfold growth
  change Real.exp (1 / 4 * ∫ v in (0 : ℝ)..u, g v) ≤ _
  rw [← hi, Real.rpow_def_of_pos (zero_lt_one.trans_le hu)]
  exact Real.exp_le_exp.mpr (by linarith)

private theorem growth_uniform (f : PassProfile 1 2) {u : ℝ} (hu : 0 ≤ u) :
    1 ≤ growth (fun v => 1 - f.f v) u ∧
      growth (fun v => 1 - f.f v) u ≤ 1 + u ^ (1 / 4 : ℝ) ∧
      u ^ (1 / 4 : ℝ) ≤ 2 * growth (fun v => 1 - f.f v) u := by
  have hw := growth_ge_one f hu
  refine ⟨hw, ?_, ?_⟩
  · by_cases h : u ≤ 1
    · rw [growth_one f h]
      linarith [Real.rpow_nonneg hu (1 / 4 : ℝ)]
    · linarith [growth_upper_power f (by linarith : 1 ≤ u)]
  · have htwo : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (1 / 4 : ℝ) ≤ 1)
    by_cases h : u ≤ 2
    · exact (Real.rpow_le_rpow hu h (by norm_num)).trans (by linarith)
    · rw [growth_power f (by linarith : 2 ≤ u)]
      have hcoef : 1 / 2 ≤ growth (fun v => 1 - f.f v) 2 / (2 : ℝ) ^ (1 / 4 : ℝ) := by
        apply (le_div_iff₀ (by positivity)).2
        linarith [growth_ge_one f (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith [mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hu (1/4:ℝ))]

/-- Scalar derivative of the radial objective in half the squared length. -/
def radialCoeff (d : Tests) (c s : ℝ) : ℝ :=
  c + d.ζ * (growth (fun v => 1 - d.penProfile.f v) (s / d.δ) - 1)

theorem radialCoeff_smooth (d : Tests) (c : ℝ) :
    ContDiff ℝ (↑(⊤ : ENat)) (radialCoeff d c) := by
  unfold radialCoeff
  exact contDiff_const.add (contDiff_const.mul
    (((growth_smooth d.penProfile).comp (by fun_prop)).sub contDiff_const))

private theorem quarter_scale {δ r : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r) :
    (r ^ 2 / (2 * δ)) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) =
      δ ^ (-1 / 4 : ℝ) * Real.sqrt r := by
  rw [Real.div_rpow (sq_nonneg _) (by positivity), Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ))
    hδ.le, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr, Real.sqrt_eq_rpow,
    show (↑(2 : ℕ) : ℝ) * (1 / 4) = 1 / 2 by norm_num,
    show (-1 / 4 : ℝ) = -(1 / 4) by ring, Real.rpow_neg hδ.le]
  field_simp

theorem lambda_nonneg (d : Tests) (hd : d.Valid) : 0 ≤ lambda d := by
  unfold lambda
  exact mul_nonneg hd.2.2.1.le (Real.rpow_nonneg hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1.le _)

theorem radialCoeff_bounds (d : Tests) (hd : d.Valid) {c r : ℝ} (hc : 0 < c)
    (hr : 0 ≤ r) :
    min c 1 / 5 * scale (lambda d) r ≤ radialCoeff d c (r^2/2) ∧
    radialCoeff d c (r^2/2) ≤ max c 1 * scale (lambda d) r := by
  obtain ⟨_, _, hζ, hζ1, _, _, _, _, _, _, _, _, _, hδ, _⟩ := hd
  let w := growth (fun v => 1 - d.penProfile.f v) (r ^ 2 / (2*d.δ))
  let b := d.δ ^ (-1 / 4 : ℝ) * Real.sqrt r
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hs : 0 ≤ r ^ 2 / (2*d.δ) := by positivity
  obtain ⟨hw, hwup, hwlo⟩ := growth_uniform d.penProfile hs
  change 1 ≤ w at hw
  have he := quarter_scale hδ hr
  change (r^2/(2*d.δ)) ^ (1/4:ℝ) * (2:ℝ) ^ (1/4:ℝ) = b at he
  have htlo : 1 ≤ (2:ℝ) ^ (1/4:ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  have hthi : (2:ℝ) ^ (1/4:ℝ) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (1/4:ℝ) ≤ 1)
  have hpow : 0 ≤ (r^2/(2*d.δ)) ^ (1/4:ℝ) := Real.rpow_nonneg hs _
  have hup : w - 1 ≤ b := by
    change w ≤ 1 + _ at hwup
    nlinarith [mul_le_mul_of_nonneg_left htlo hpow]
  have hlo : b ≤ 4 * w := by
    change _ ≤ 2 * w at hwlo
    nlinarith [mul_le_mul_of_nonneg_left hthi hpow]
  have harg : r ^ 2 / 2 / d.δ = r ^ 2 / (2*d.δ) := by ring
  unfold radialCoeff scale lambda
  rw [harg, mul_assoc d.ζ]
  change min c 1 / 5 * (1 + d.ζ * b) ≤ c + d.ζ*(w-1) ∧
    c + d.ζ*(w-1) ≤ max c 1 * (1 + d.ζ*b)
  have hmin : 0 ≤ min c 1 := le_min hc.le zero_le_one
  have hmax : 0 ≤ max c 1 := zero_le_one.trans (le_max_right _ _)
  have hζw : 0 ≤ d.ζ*(w-1) := mul_nonneg hζ.le (by linarith)
  have hscale : 1 + d.ζ*b ≤ 5*(1+d.ζ*(w-1)) := by
    nlinarith [mul_le_mul_of_nonneg_left hlo hζ.le]
  constructor
  · calc
      _ ≤ min c 1 * (1+d.ζ*(w-1)) := by
        nlinarith [mul_le_mul_of_nonneg_left hscale hmin]
      _ ≤ _ := by
        nlinarith [min_le_left c 1, mul_le_mul_of_nonneg_right (min_le_right c 1) hζw]
  · nlinarith [le_max_left c 1,
      mul_le_mul_of_nonneg_left hup hζ.le,
      mul_le_mul_of_nonneg_right (le_max_right c 1) (mul_nonneg hζ.le hb)]

theorem radialCoeff_deriv_bounds (d : Tests) (hd : d.Valid) (c : ℝ) (hc : 0 < c)
    {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ deriv (radialCoeff d c) s ∧
    s * deriv (radialCoeff d c) s ≤ (radialCoeff d c s + 1) / 4 := by
  obtain ⟨_, _, hζ, hζ1, _, _, _, _, _, _, _, _, _, hδ, _⟩ := hd
  let w := growth (fun v => 1 - d.penProfile.f v)
  have hw := ((growth_smooth d.penProfile).differentiable (by simp) (s/d.δ)).hasDerivAt
  have hf := hw.comp s ((hasDerivAt_id s).div_const d.δ)
  have hder : deriv (radialCoeff d c) s = d.ζ * (deriv w (s/d.δ) / d.δ) := by
    have hh : HasDerivAt (radialCoeff d c)
        (d.ζ * (deriv w (s/d.δ) * (1/d.δ))) s :=
      (hf.sub_const 1).const_mul d.ζ |>.const_add c
    rw [hh.deriv]
    ring
  rw [hder]
  have hn : 0 ≤ deriv w (s/d.δ) := by
    dsimp [w]
    rw [growth_deriv]
    exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (by norm_num)
      (div_nonneg (sub_nonneg.mpr (d.penProfile.bounds _).2) (div_nonneg hs hδ.le)))
  have hsw := (growth_deriv_bounds d.penProfile (div_nonneg hs hδ.le)).2
  change s/d.δ * deriv w (s/d.δ) ≤ w (s/d.δ)/4 at hsw
  refine ⟨by positivity, ?_⟩
  have he : s * (d.ζ * (deriv w (s/d.δ) / d.δ)) =
      d.ζ * (s/d.δ * deriv w (s/d.δ)) := by ring
  rw [he]
  unfold radialCoeff
  change _ ≤ (c + d.ζ * (w (s/d.δ)-1) + 1)/4
  nlinarith [mul_le_mul_of_nonneg_left hsw hζ.le]

theorem Xi_integral (d : Tests) (c : ℝ) (v : Amb 3) :
    Xi d c v = ∫ s in (0 : ℝ)..‖v‖^2/2, radialCoeff d c s := by
  have hw : Continuous (fun s =>
      growth (fun x => 1 - d.penProfile.f x) (s/d.δ) - 1) :=
    ((growth_smooth d.penProfile).continuous.comp (by fun_prop)).sub continuous_const
  unfold Xi Tests.B penalty radialCoeff
  rw [intervalIntegral.integral_add (f := fun _ : ℝ => c)
    (g := fun s => d.ζ * (growth (fun x => 1 - d.penProfile.f x) (s/d.δ) - 1))
    (continuous_const.intervalIntegrable _ _) ((continuous_const.mul hw).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
  simp only [sub_zero, smul_eq_mul]
  ring

theorem Xi_smooth (d : Tests) (c : ℝ) : ContDiff ℝ (↑(⊤ : ENat)) (Xi d c) := by
  have h := primitive_smoothOn isOpen_univ ordConnected_univ
    (radialCoeff_smooth d c).contDiffOn (a := 0) (mem_univ _)
  have he : Xi d c = (fun r => ∫ s in (0 : ℝ)..r, radialCoeff d c s) ∘
      (fun v : Amb 3 => ‖v‖^2/2) := funext (Xi_integral d c)
  rw [he]
  apply (contDiffOn_univ.mp h).comp
  have hn : ContDiff ℝ (↑(⊤ : ENat)) (fun v : Amb 3 => ‖v‖^2) :=
    contDiff_norm_sq ℝ
  fun_prop

private theorem halfNormSq_hasFDerivAt (v : Amb 3) :
    HasFDerivAt (fun v : Amb 3 => ‖v‖^2/2) (innerSL ℝ v) v := by
  convert ((hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_mul (1/2 : ℝ)) using 1
  · ext h
    ring
  · ext h
    simp

theorem Xi_gradient (d : Tests) (c : ℝ) :
    gradient (Xi d c) = fun v => radialCoeff d c (‖v‖^2/2) • v := by
  funext v
  have hp := primitive_hasDerivAt isOpen_univ ordConnected_univ
    (radialCoeff_smooth d c).continuous.continuousOn
    (a := 0) (x := ‖v‖^2/2) (mem_univ _) (mem_univ _)
  have hd := hp.comp_hasFDerivAt v (halfNormSq_hasFDerivAt v)
  have hg : HasGradientAt (Xi d c) (radialCoeff d c (‖v‖^2/2) • v) v := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hd using 1
    · ext a
      exact Xi_integral d c a
    · ext h
      simp [innerSL_apply_apply]
  exact hg.gradient

theorem Xi_hessian_apply (d : Tests) (c : ℝ) (v h : Amb 3) :
    fderiv ℝ (gradient (Xi d c)) v h =
      radialCoeff d c (‖v‖^2/2) • h +
      (deriv (radialCoeff d c) (‖v‖^2/2) * inner ℝ v h) • v := by
  rw [Xi_gradient]
  have hs := ((radialCoeff_smooth d c).differentiable (by simp) (‖v‖^2/2)).hasDerivAt
  have hd := (hs.comp_hasFDerivAt v (halfNormSq_hasFDerivAt v)).smul (hasFDerivAt_id v)
  have hd' : HasFDerivAt (fun v => radialCoeff d c (‖v‖^2/2) • v) _ v := hd
  rw [hd'.fderiv]
  simp

end
end SigmaModel.ReplaceGrowth
