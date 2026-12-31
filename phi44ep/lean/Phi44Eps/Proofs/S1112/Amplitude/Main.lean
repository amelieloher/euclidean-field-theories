module

public import Phi44Eps.Proofs.S1112.Amplitude.Setting
public import Phi44Eps.Statements.S1112.AmplitudeStatements
public import Phi44Eps.Statements.S1112.CutoffFacts
public import Phi44Eps.Statements.S1112.ScalingStatements
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Phi44Eps.Proofs.S1112.Amplitude.Fixed
import Phi44Eps.Proofs.S1112.Amplitude.Limits
import Phi44Eps.Proofs.S1112.Amplitude.Lines
import Phi44Eps.Proofs.S1112.Amplitude.Response
import Phi44Eps.Proofs.S1112.Amplitude.Theta
import Phi44Eps.Proofs.S1112.Free.Symbol

/-!
# Lemma 12.5: the limit of small `ε`

Paper `paper/phi44eps.tex`, l.ampl.second (line 4520): `𝒟̂_r(q)/g_*² → 6 𝒢̂_r(q)² T_r(q)`. The last step (lines 4576–4585): the solution e.ampl.Dsolved of the equation of `𝒟̂_r`, dominated convergence in the cutoff,
and `r ∂_r 𝒢_r³ = 3 𝒢_r² J_r`.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace Topology

namespace Phi44Eps.Proofs

namespace SmallEps

variable {C ε r : ℝ}

/-- The dominating function of e.ampl.Dsolved. -/
private theorem Small.kernel_le (H : Small C ε) (q : Space) {s : ℝ} (hs : s ∈ Ioc 0 r) :
    |Real.exp (∫ t in s..r, defectRate ε q t / t) * signedFourier (covForcing ε s) q / s| ≤ C * ‖q‖ ^ 2 * (1 + r) ^ (4 : ℝ) * r ^ (-(29 / 100) : ℝ) * s ^ (-(71 / 100) : ℝ) * ε ^ 2 := by
  have h0 := hs.1
  have hr : 0 < r := h0.trans_le hs.2
  have hC : 0 < C := one_pos.trans_le H.one_le
  have ha := H.alpha
  have hsm := H.small
  have h1 := H.expBound r hr q s hs
  have h2 := H.forcing s h0 q
  have h3 : (r / s) ^ (2 * alphaExp ε + C * ε) ≤ (r / s) ^ (321 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le ((one_le_div h0).2 hs.2) (by linarith)
  have h4 : (s / r) ^ (alphaExp ε + 2) ≤ (s / r) ^ (7 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one hr).2 hs.2) (by linarith)
  have h5 : r ^ (alphaExp ε + 2) ≤ (1 + r) ^ (4 : ℝ) :=
    (Real.rpow_le_rpow hr.le (by linarith) (by linarith)).trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have h6 : s ^ (alphaExp ε + 2) ≤ (1 + r) ^ (4 : ℝ) * (s / r) ^ (7 / 2 : ℝ) := by
    have e : s ^ (alphaExp ε + 2) = r ^ (alphaExp ε + 2) * (s / r) ^ (alphaExp ε + 2) := by rw [← Real.mul_rpow hr.le (by positivity), mul_div_cancel₀ _ hr.ne']
    rw [e]
    exact mul_le_mul h5 h4 (by positivity) (by positivity)
  have e7 : (r / s) ^ (321 / 100 : ℝ) * (s / r) ^ (7 / 2 : ℝ) / s = r ^ (-(29 / 100) : ℝ) * s ^ (-(71 / 100) : ℝ) := by
    have a1 : (r / s) ^ (321 / 100 : ℝ) = (s / r) ^ (-(321 / 100) : ℝ) := by rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    have a2 : s ^ (-(71 / 100) : ℝ) = s ^ (29 / 100 : ℝ) / s := by rw [← Real.rpow_sub_one h0.ne']; norm_num
    rw [a1, ← Real.rpow_add (by positivity), a2, Real.rpow_neg hr.le]
    norm_num
    rw [Real.div_rpow h0.le hr.le]
    ring
  rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos h0]
  calc Real.exp (∫ t in s..r, defectRate ε q t / t) * |signedFourier (covForcing ε s) q| / s
      ≤ (r / s) ^ (321 / 100 : ℝ) * (C * ε ^ 2 * ((1 + r) ^ (4 : ℝ) * (s / r) ^ (7 / 2 : ℝ)) * ‖q‖ ^ 2) / s := by
        refine div_le_div_of_nonneg_right (mul_le_mul (h1.trans h3) (h2.trans ?_) (abs_nonneg _) (by positivity)) h0.le
        gcongr
    _ = C * ‖q‖ ^ 2 * (1 + r) ^ (4 : ℝ) * ε ^ 2 * ((r / s) ^ (321 / 100 : ℝ) * (s / r) ^ (7 / 2 : ℝ) / s) := by ring
    _ = _ := by
        rw [e7]
        ring

/-- **Lemma 12.5**, the limit. -/
theorem tendsto_defect (hS : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Small C ε) (hr : 0 < r) (q : Space) :
    Tendsto (fun ε => signedFourier (covDefect ε r) q / fixedCoupling ε ^ 2) (𝓝[>] 0) (𝓝 (6 * freeCutFourier 0 r q ^ 2 * threeLines 0 r q)) := by
  have h : Tendsto (fun ε => ∫ s in Ioc 0 r, Real.exp (∫ t in s..r, defectRate ε q t / t) * signedFourier (covForcing ε s) q / s / fixedCoupling ε ^ 2) (𝓝[>] 0)
      (𝓝 (∫ s in Ioc 0 r, -36 * freeCutFourier 0 r q ^ 2 * (sunsetRate s q / s))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s => C * ‖q‖ ^ 2 * (1 + r) ^ (4 : ℝ) * r ^ (-(29 / 100) : ℝ) * s ^ (-(71 / 100) : ℝ)) (hS.mono fun ε H => ?_) (hS.mono fun ε H => ?_) ?_ ?_
    · simpa only [div_eq_mul_inv] using (H.formula r hr q).1.aestronglyMeasurable.mul_const (fixedCoupling ε ^ 2)⁻¹
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun s hs => ?_)
      have hg := H.coupling_pos
      have hC : 0 < C := one_pos.trans_le H.one_le
      have h0 := hs.1
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hg 2), div_le_iff₀ (pow_pos hg 2)]
      exact (H.kernel_le q hs).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ H.pos.le H.coupling_bounds.1 2) (by positivity))
    · have h1 : IntervalIntegrable (fun s : ℝ => s ^ (-(71 / 100) : ℝ)) volume 0 r := intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).1 h1).const_mul _
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun s hs => ?_)
      have h1 := (tendsto_exp_defect hS hs.1 hs.2 q).mul ((tendsto_theta hS hs.1 q).div_const s)
      refine limit_eq (h1.congr fun ε => by ring) ?_
      have := (FreeField.freeCutFourier_pos le_rfl zero_lt_one hs.1 q).ne'
      field_simp
  refine limit_eq ((h.const_mul (-(1 / 2))).congr' (hS.mono fun ε H => ?_)) ?_
  · beta_reduce
    rw [integral_div, (H.formula r hr q).2]
    ring
  · rw [integral_const_mul, (integral_sunset hr q).2]
    change _ = 6 * freeCutFourier 0 r q ^ 2 * sunsetWave r q
    ring

end SmallEps

/-- **Lemma 12.5** (`l.ampl.second`), from the statements on which its proof rests. -/
theorem amplitudeSmallEps_of (h1 : Phi44Eps.SecondOrderBounds.partFourier.Stmt) (_h2 : Phi44Eps.SecondOrderBounds.partTail.Stmt) (h3 : Phi44Eps.VertexForcingBound.Stmt)
    (h4 : Phi44Eps.CovarianceForcingBound.Stmt) (h5 : Phi44Eps.CovarianceDefectFormula.Stmt) (h6 : Phi44Eps.FixedShapeLeading.Stmt) (_h7 : Phi44Eps.LimitCovariance.Stmt)
    (h8 : Phi44Eps.CutoffFixedPointData.partMass.Stmt) (h9 : Phi44Eps.CutoffFixedPointData.partMoments.Stmt) (h10 : Phi44Eps.CutoffFixedPointData.partSymmetry.Stmt)
    (h11 : Phi44Eps.CutoffFixedPointData.partFlow.Stmt) (_h12 : Phi44Eps.CutoffFixedPointData.partDensity.Stmt) (h13 : Phi44Eps.ShiftedCovariance.partMass.Stmt)
    (_h14 : Phi44Eps.ShiftedCovariance.partClose.Stmt) : Phi44Eps.AmplitudeSmallEps.Stmt := by
  obtain ⟨C, hS⟩ := SmallEps.exists_small h1 h3 h4 h5 h6 h8 h9 h10 h11 h13
  exact fun r hr q => ⟨(SmallEps.integrable_cube hr q).neg.congr (.of_forall fun x => by simp only [Pi.neg_apply]; ring), SmallEps.tendsto_defect hS hr q⟩

end Phi44Eps.Proofs
