module

public import Phi44Eps.Proofs.S1112.Amplitude.Setting
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Phi44Eps.Proofs.S10.Calculus.Signed
import Phi44Eps.Proofs.S1112.Amplitude.Ode
import Phi44Eps.Proofs.S1112.Amplitude.Transforms
import Phi44Eps.Proofs.S1112.CutoffData.Transforms

/-!
# The transform of `ℛ_r` at one `ε`

Paper `paper/phi44eps.tex`, lines 4450–4480 and 4524–4553. With the facts `Small C ε`: the scaling of the transforms of `𝒫_r`, `𝒱_{n,r}`, `ℛ_r` and `𝒮_r`, their bounds, the forcing term `𝒮̂_r` in terms of the other
transforms (e.ampl.S), and the solution of e.ampl.R.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace Topology

namespace Phi44Eps.Proofs.SmallEps

open CovFlow

variable {C ε r : ℝ}

theorem Small.lt_one (H : Small C ε) : ε < 1 := by linarith [H.le]

theorem Small.alpha (H : Small C ε) : 3 / 2 < alphaExp ε ∧ alphaExp ε ≤ 8 / 5 := by
  have h1 := H.pos
  have h2 := H.le
  unfold alphaExp
  constructor <;> linarith

theorem Small.d_pos (H : Small C ε) (hr : 0 < r) : 0 < cutMass ε r := H.flow.cutMass_pos hr

theorem Small.mass_le' (H : Small C ε) : fixedMass ε ≤ 101 / 100 := by linarith [H.mass_le, H.small]

theorem Small.coupling_bounds (H : Small C ε) : ε ≤ fixedCoupling ε ∧ fixedCoupling ε ≤ 3 * ε := by
  have h := abs_le.1 H.coupling
  have h1 : C * ε ^ 2 ≤ 1 / 100 * ε := by nlinarith [mul_le_mul_of_nonneg_right H.small H.pos.le]
  have h2 := Real.pi_gt_three
  have h3 := Real.pi_lt_d2
  have h4 := H.pos
  have h5 : 9 * ε ≤ Real.pi ^ 2 * ε := mul_le_mul_of_nonneg_right (by nlinarith) h4.le
  have h6 : Real.pi ^ 2 * ε ≤ 10 * ε := mul_le_mul_of_nonneg_right (by nlinarith) h4.le
  constructor <;> nlinarith

theorem Small.coupling_pos (H : Small C ε) : 0 < fixedCoupling ε := H.pos.trans_le H.coupling_bounds.1

/-! ### The transform of `𝒫_r` -/

theorem Small.abs_P_le (H : Small C ε) (hr : 0 < r) (q : Space) : |measureFourier (fixedCutCov ε r) q| ≤ fixedMass ε / cutMass ε r := by
  have := H.flow.finP r hr
  exact (abs_measureFourier_le _ q).trans_eq (H.flow.massP r hr)

theorem Small.abs_P_le' (H : Small C ε) (hr : 0 < r) (q : Space) : |measureFourier (fixedCutCov ε r) q| ≤ 2 / cutMass ε r :=
  (H.abs_P_le hr q).trans (div_le_div_of_nonneg_right (by linarith [H.mass_le']) (H.d_pos hr).le)

theorem Small.shift_mul_le (H : Small C ε) (hr : 0 < r) (q : Space) : |massShift ε r * measureFourier (fixedCutCov ε r) q| ≤ 2 * (C * ε) := by
  have hd := H.d_pos hr
  have h1 : 0 ≤ C * ε := mul_nonneg (zero_le_one.trans H.one_le) H.pos.le
  rw [abs_mul]
  refine (mul_le_mul (H.shift r hr) (H.abs_P_le' hr q) (abs_nonneg _) (by positivity)).trans_eq ?_
  field_simp

/-- `𝒫̂_r° - 𝒫̂_r` is of order `ε`. -/
theorem Small.abs_shifted_sub (H : Small C ε) (hr : 0 < r) (q : Space) :
    |signedFourier (shiftedCov ε r) q - measureFourier (fixedCutCov ε r) q| ≤ 8 * (C * ε) / cutMass ε r := by
  have hd := H.d_pos hr
  have h1 : 0 ≤ C * ε := mul_nonneg (zero_le_one.trans H.one_le) H.pos.le
  have h2 := H.shift_mul_le hr q
  have h3 := H.abs_P_le' hr q
  obtain ⟨p1, p2⟩ := H.flow.fourierS r hr q
  have h4 := H.small
  rw [p2]
  generalize measureFourier (fixedCutCov ε r) q = P at *
  generalize massShift ε r = u at *
  have h5 : 1 / 2 ≤ 1 - u * P := by linarith [(abs_le.1 h2).2]
  have e : P / (1 - u * P) - P = u * P * P / (1 - u * P) := by
    have := p1.ne'
    rw [eq_div_iff this, sub_mul, div_mul_cancel₀ _ this]
    ring
  rw [e, abs_div, abs_of_pos p1, abs_mul, div_le_iff₀ p1]
  calc |u * P| * |P| ≤ 2 * (C * ε) * (2 / cutMass ε r) := mul_le_mul h2 h3 (abs_nonneg _) (by positivity)
    _ = 8 * (C * ε) / cutMass ε r * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)

/-! ### Scaling -/

theorem Small.chi_pos (H : Small C ε) : 0 < fixedScaledChi ε := div_pos (zero_lt_one.trans_le H.flow.one_le) (H.d_pos one_pos)

theorem Small.P_scale (H : Small C ε) (hr : 0 < r) (q : Space) : measureFourier (fixedCutCov ε r) q = r ^ alphaExp ε * measureFourier (fixedCutCov ε 1) (r • q) := by
  rw [CutoffData.measureFourier_fixedCutCov H.chi_pos.le hr, CutoffData.measureFourier_fixedCutCov H.chi_pos.le one_pos]
  simp only [Real.one_rpow, mul_one, one_mul, innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real]
  ring

theorem Small.V_scale (H : Small C ε) (hr : 0 < r) (n : ℕ) (q : Fin (2 * n) → Space) :
    configFourier (fixedCutShape ε n r) q = r ^ (n * alphaExp ε + 3 * (n - 1)) * configFourier (fixedCutShape ε n 1) (r • q) := by
  rw [CutoffData.configFourier_fixedCutShape H.chi_pos.le hr, CutoffData.configFourier_fixedCutShape H.chi_pos.le one_pos]
  simp only [Real.one_rpow, mul_one, one_mul, CutoffData.configPair_apply, Pi.smul_apply, inner_smul_left, RCLike.conj_to_real, ← Finset.mul_sum]
  ring

theorem Small.finV (H : Small C ε) (n : ℕ) (hn : 1 ≤ n) (r : ℝ) : IsFiniteMeasure (fixedCutShape ε n r) := by
  have := H.finShape n hn
  rw [fixedCutShape]
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

theorem Small.finW (H : Small C ε) (hr : 0 < r) : IsFiniteMeasure (ENNReal.ofReal (6 * fixedCoupling ε * r ^ (-ε)) • fixedCutStar ε r) := by
  have := H.flow.finP r hr
  have : IsFiniteMeasure (fixedCutStar ε r) := by unfold fixedCutStar starConfig; infer_instance
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

theorem configFourier_smul {m : ℕ} (μ : Measure (Fin m → Space)) {c : ℝ} (hc : 0 ≤ c) (q : Fin m → Space) : configFourier (ENNReal.ofReal c • μ) q = c * configFourier μ q := by
  rw [configFourier, integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul]
  rfl

theorem Small.coupling_factor (H : Small C ε) (hr : 0 < r) : 0 ≤ 6 * fixedCoupling ε * r ^ (-ε) := by have := H.coupling_pos; positivity

/-- `ℛ̂_r = 𝒱̂_{2,r} - 6g_* r^{-ε} ∏ᵢ 𝒫̂_r(qᵢ)`. -/
theorem Small.R_eq (H : Small C ε) (hr : 0 < r) (q : Fin 4 → Space) (hq : ∑ i, q i = 0) :
    signedConfigFourier (vertexDefect ε r) q = configFourier (fixedCutShape ε 2 r) q - 6 * fixedCoupling ε * r ^ (-ε) * ∏ i, measureFourier (fixedCutCov ε r) (q i) := by
  have := H.flow.finP r hr
  have := H.finW hr
  have := H.finV 2 (by norm_num) r
  rw [vertexDefect, signedConfigFourier_diff, configFourier_smul _ (H.coupling_factor hr), fixedCutStar, configFourier_star _ (fun _ => H.flow.evenP r hr) q hq]

theorem two_alpha (ε : ℝ) : 2 * alphaExp ε = 3 + ε := by unfold alphaExp; ring

theorem sum_smul_zero {m : ℕ} {q : Fin m → Space} (hq : ∑ i, q i = 0) (r : ℝ) : ∑ i, (r • q) i = 0 := by simp [← Finset.smul_sum, hq]

theorem Small.R_scale (H : Small C ε) (hr : 0 < r) (q : Fin 4 → Space) (hq : ∑ i, q i = 0) :
    signedConfigFourier (vertexDefect ε r) q = r ^ (4 * alphaExp ε - ε) * signedConfigFourier (vertexDefect ε 1) (r • q) := by
  rw [H.R_eq hr q hq, H.R_eq one_pos _ (sum_smul_zero hq r), H.V_scale hr 2 q]
  simp only [H.P_scale hr, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.one_rpow, mul_one, Pi.smul_apply]
  have e1 : ((2 : ℕ) : ℝ) * alphaExp ε + 3 * (((2 : ℕ) : ℝ) - 1) = 4 * alphaExp ε - ε := by
    have := two_alpha ε
    push_cast
    linarith
  have e2 : r ^ (-ε) * (r ^ alphaExp ε) ^ 4 = r ^ (4 * alphaExp ε - ε) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
    congr 1
    push_cast
    ring
  rw [e1, ← e2]
  ring

/-- The coefficient of the equation of `ℛ̂_r(q)`. -/
@[expose] noncomputable def vertexRate (ε : ℝ) (q : Fin 4 → Space) (t : ℝ) : ℝ := ∑ i, cutDensityFourier ε t (q i) * measureFourier (fixedCutCov ε t) (q i)

theorem cutMass_scale (ε r : ℝ) : cutMass ε r = r ^ (-alphaExp ε) * cutMass ε 1 := by
  rw [cutMass, cutMass, Real.one_rpow]
  ring

theorem Small.rate_scale (H : Small C ε) (hr : 0 < r) (q : Fin 4 → Space) : vertexRate ε q r = vertexRate ε (r • q) 1 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [H.P_scale hr, cutDensityFourier, cutDensityFourier, cutMass_scale ε r, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hr.le, Real.rpow_neg hr.le, mul_pow, one_pow, one_mul]
  have : r ^ alphaExp ε ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  field_simp

/-- The scaling of `𝒮̂_r`, from the equation e.ampl.R and the scaling of `ℛ̂_r`. -/
theorem Small.S_scale (H : Small C ε) (hr : 0 < r) (q : Fin 4 → Space) (hq : ∑ i, q i = 0) :
    signedConfigFourier (vertexForcing ε r) q = r ^ (4 * alphaExp ε - ε) * signedConfigFourier (vertexForcing ε 1) (r • q) := by
  have h1 := H.flowR r hr q hq
  have h2 := H.flowR 1 one_pos (r • q) (sum_smul_zero hq r)
  have h3 : HasDerivAt (fun s => signedConfigFourier (vertexDefect ε (s / r)) (r • q)) ((1 : ℝ)⁻¹ * (vertexRate ε (r • q) 1 * signedConfigFourier (vertexDefect ε 1) (r • q) +
      signedConfigFourier (vertexForcing ε 1) (r • q)) * (1 / r)) r := by
    have h4 : HasDerivAt (fun s : ℝ => s / r) (1 / r) r := (hasDerivAt_id r).div_const r
    rw [show (1 : ℝ) = r / r from (div_self hr.ne').symm] at h2
    simpa only [div_self hr.ne', Function.comp_def, vertexRate] using HasDerivAt.comp (h := fun s : ℝ => s / r) r h2 h4
  have h5 : (fun s => signedConfigFourier (vertexDefect ε s) q) =ᶠ[𝓝 r] fun s => r ^ (4 * alphaExp ε - ε) * signedConfigFourier (vertexDefect ε (s / r)) (r • q) := by
    filter_upwards [eventually_gt_nhds hr] with s hs
    have hsr : 0 < s / r := div_pos hs hr
    rw [H.R_scale hs q hq, H.R_scale hsr _ (sum_smul_zero hq r), smul_smul, div_mul_cancel₀ _ hr.ne', ← mul_assoc, ← Real.mul_rpow hr.le hsr.le, mul_div_cancel₀ _ hr.ne']
  have h6 := h1.unique ((h3.const_mul _).congr_of_eventuallyEq h5)
  have h7 := H.rate_scale hr q
  have h8 := H.R_scale hr q hq
  change r⁻¹ * (vertexRate ε q r * _ + _) = _ at h6
  rw [h8, h7, inv_one, one_mul, one_div] at h6
  have h9 := hr.ne'
  field_simp at h6
  linarith

end Phi44Eps.Proofs.SmallEps
