module

public import Phi44Eps.Proofs.S1112.Bounds.Cosine
public import Phi44Eps.Statements.S1112.CutoffFacts
import Phi44Eps.Proofs.S1112.Free.Symbol

/-!
# The normalized transform of the shifted covariance

Paper lines 4320–4325 and 4501. The factor `d_r` removes the scaling of the
mass. The normalized transform differs from its value at zero frequency by
`O(r²)` and its derivative is `O(r)` at fixed `ε` and `q`.
-/

open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Topology

namespace Phi44Eps.Proofs.Bounds

private theorem cutMass_scale (ε : ℝ) {t : ℝ} (ht : 0 < t) :
    cutMass ε t * t ^ alphaExp ε = cutMass ε 1 := by
  rw [cutMass, cutMass, Real.one_rpow, Real.rpow_neg ht.le]
  have := (Real.rpow_pos_of_pos ht (alphaExp ε)).ne'
  field_simp

private theorem cutCov_fourier_scale {ε t : ℝ} (ht : 0 < t) (hχ : 0 ≤ fixedScaledChi ε) (q : Space) :
    measureFourier (fixedCutCov ε t) q = t ^ alphaExp ε * (∫ x, Real.cos (t * ⟪q, x⟫) ∂fixedCutCov ε 1) := by
  rw [measureFourier, fixedCutCov, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop))]
  rw [fixedCutCov, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop))]
  simp only [one_smul, Real.one_rpow, mul_one, inner_smul_right]
  ring

/-- The normalized shifted transform and its derivative have the quadratic
and linear bounds respectively, with a constant allowed to depend on the fixed
parameters (only used for the zero-cutoff limit). -/
public theorem shiftedNormalized {ε : ℝ} (he : ε < 1)
    (hy : 1 ≤ fixedMass ε) (hy' : fixedMass ε ≤ 3 / 2)
    (hmass : ∀ t > 0, fixedCutCov ε t univ = ENNReal.ofReal (fixedMass ε / cutMass ε t))
    (hmoment : Integrable (fun x : Space => ‖x‖ ^ 2) (fixedCutCov ε 1))
    (hshift : ∀ t > 0, ∀ q : Space, 0 < 1 - massShift ε t * measureFourier (fixedCutCov ε t) q ∧
      signedFourier (shiftedCov ε t) q = measureFourier (fixedCutCov ε t) q / (1 - massShift ε t * measureFourier (fixedCutCov ε t) q))
    (q : Space) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ B' : ℝ → ℝ, ContinuousOn B' (Ioi 0) ∧
      ∀ t > 0, HasDerivAt (fun t => cutMass ε t * signedFourier (shiftedCov ε t) q) (B' t) t ∧
        |cutMass ε t * signedFourier (shiftedCov ε t) q - 1| ≤ K * t ^ 2 ∧ |B' t| ≤ K * t := by
  let d := cutMass ε 1
  let y := fixedMass ε
  let a := y⁻¹ - 1
  let μ := fixedCutCov ε 1
  have hd : 0 < d := FreeField.cutMass_pos he one_pos
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
  have hχ : 0 ≤ fixedScaledChi ε := div_nonneg hy0.le hd.le
  have hfin : IsFiniteMeasure μ := ⟨by rw [show μ = fixedCutCov ε 1 from rfl, hmass 1 one_pos]; exact ENNReal.ofReal_lt_top⟩
  have hμ : μ.real univ = y / d := by
    rw [measureReal_def, show μ = fixedCutCov ε 1 from rfl, hmass 1 one_pos, ENNReal.toReal_ofReal (div_nonneg hy0.le hd.le)]
  have hμ' : d * μ.real univ = y := by rw [hμ]; field_simp
  have hinner : Integrable (fun x : Space => ⟪q, x⟫ ^ 2) μ := by
    refine (hmoment.const_mul (‖q‖ ^ 2)).mono' (by fun_prop) (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
    exact sq_le_sq.mpr (by rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]; exact abs_real_inner_le_norm q x)
  let M := d * ∫ x, ⟪q, x⟫ ^ 2 ∂μ
  have hM : 0 ≤ M := mul_nonneg hd.le (integral_nonneg fun _ => sq_nonneg _)
  let m : ℝ → ℝ := fun t => d * ∫ x, Real.cos (t * ⟪q, x⟫) ∂μ
  let m' : ℝ → ℝ := fun t => d * ∫ x, -Real.sin (t * ⟪q, x⟫) * ⟪q, x⟫ ∂μ
  have hder (t : ℝ) : HasDerivAt m (m' t) t := (cosine_hasDeriv (by fun_prop) hinner t).const_mul d
  have hcont' : Continuous m' := continuous_const.mul (cosine_deriv_continuous (by fun_prop) hinner)
  have hcont : Continuous m := continuous_iff_continuousAt.mpr fun t => (hder t).continuousAt
  have hm (t : ℝ) : |m t| ≤ y := by
    have hh := abs_measure_cos_le μ (t • q)
    rw [measureFourier] at hh
    simp only [inner_smul_left, RCLike.conj_to_real] at hh
    rw [← hμ', show m t = d * ∫ x, Real.cos (t * ⟪q, x⟫) ∂μ from rfl, abs_mul, abs_of_pos hd]
    exact mul_le_mul_of_nonneg_left hh hd.le
  have hm0 (t : ℝ) : |m t - y| ≤ M * t ^ 2 := by
    rw [← hμ', show m t = d * ∫ x, Real.cos (t * ⟪q, x⟫) ∂μ from rfl, ← mul_sub, abs_mul, abs_of_pos hd]
    calc d * |(∫ x, Real.cos (t * ⟪q, x⟫) ∂μ) - μ.real univ| ≤ d * (t ^ 2 * ∫ x, ⟪q, x⟫ ^ 2 ∂μ) :=
          mul_le_mul_of_nonneg_left (cosine_mass_bound (by fun_prop) hinner t) hd.le
      _ = _ := by dsimp [M]; ring
  have hm' (t : ℝ) : |m' t| ≤ M * |t| := by
    rw [show m' t = d * ∫ x, -Real.sin (t * ⟪q, x⟫) * ⟪q, x⟫ ∂μ from rfl, abs_mul, abs_of_pos hd]
    calc d * |∫ x, -Real.sin (t * ⟪q, x⟫) * ⟪q, x⟫ ∂μ| ≤ d * (|t| * ∫ x, ⟪q, x⟫ ^ 2 ∂μ) :=
          mul_le_mul_of_nonneg_left (cosine_deriv_bound (by fun_prop) hinner t) hd.le
      _ = _ := by dsimp [M]; ring
  have ha : a ≤ 0 := by dsimp [a]; rw [sub_nonpos]; exact inv_le_one_of_one_le₀ hy
  have hay : |a| * y = y - 1 := by
    rw [abs_of_nonpos ha]; dsimp [a]; field_simp; ring
  have hden (t : ℝ) : 1 / 2 ≤ 1 - a * m t := by
    have hh := mul_le_mul_of_nonneg_left (hm t) (abs_nonneg a)
    rw [hay, ← abs_mul] at hh
    linarith [le_abs_self (a * m t)]
  have hden0 (t : ℝ) : 1 - a * m t ≠ 0 := by linarith [hden t]
  let B : ℝ → ℝ := fun t => m t / (1 - a * m t)
  let B' : ℝ → ℝ := fun t => m' t / (1 - a * m t) ^ 2
  have hB (t : ℝ) (ht : 0 < t) : cutMass ε t * signedFourier (shiftedCov ε t) q = B t := by
    have hp : cutMass ε t * measureFourier (fixedCutCov ε t) q = m t := by
      rw [cutCov_fourier_scale ht hχ, ← mul_assoc, cutMass_scale ε ht]
    have hu : massShift ε t = cutMass ε t * a := by dsimp [massShift, a, y]; ring
    rw [(hshift t ht q).2, hu, mul_comm (cutMass ε t) a, mul_assoc, hp]
    dsimp [B]
    rw [← mul_div_assoc, hp]
  have hBder (t : ℝ) : HasDerivAt B (B' t) t := by
    have hh := (hder t).div (((hder t).const_mul a).const_sub 1) (hden0 t)
    refine hh.congr_deriv ?_
    dsimp [B']
    ring
  have hBcont : Continuous B' := hcont'.div ((continuous_const.sub (continuous_const.mul hcont)).pow 2) (fun t => pow_ne_zero _ (hden0 t))
  refine ⟨4 * M, by positivity, B', hBcont.continuousOn, fun t ht => ⟨?_, ?_, ?_⟩⟩
  · apply (hBder t).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with s hs using hB s hs
  · rw [hB t ht]
    have heq : B t - 1 = ((m t - y) / y) / (1 - a * m t) := by
      have hx : m t - (1 - a * m t) = (m t - y) / y := by
        dsimp [a]; field_simp; ring
      dsimp [B]
      calc m t / (1 - a * m t) - 1 = m t / (1 - a * m t) - (1 - a * m t) / (1 - a * m t) := by rw [div_self (hden0 t)]
        _ = _ := by rw [← sub_div, hx]
    rw [heq, abs_div, abs_div, abs_of_pos hy0, abs_of_pos (by linarith [hden t] : 0 < 1 - a * m t)]
    have h1 := div_le_self (abs_nonneg (m t - y)) hy
    have h2 : |m t - y| / y / (1 - a * m t) ≤ 2 * (M * t ^ 2) := by
      apply (div_le_iff₀ (by linarith [hden t])).2
      have hh := mul_le_mul_of_nonneg_left (hden t) (show 0 ≤ 2 * (M * t ^ 2) by positivity)
      linarith [hm0 t]
    nlinarith [mul_nonneg hM (sq_nonneg t)]
  · dsimp [B']
    rw [abs_div, abs_of_nonneg (show 0 ≤ (1 - a * m t) ^ 2 from sq_nonneg _)]
    apply (div_le_iff₀ (sq_pos_of_ne_zero (hden0 t))).2
    have hh := hm' t
    rw [abs_of_pos ht] at hh
    have hsq : 1 / 4 ≤ (1 - a * m t) ^ 2 := by nlinarith [hden t]
    have hh' := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 4 * M * t by positivity)
    linarith

end Phi44Eps.Proofs.Bounds
