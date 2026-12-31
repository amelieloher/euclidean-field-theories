module

public import KPZ.Statements.SHF.Parameters
import KPZ.Proofs.Sanity
import KPZ.Proofs.DiskProblem.Potential
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The parameters of the critical window (SHF paper)

Proofs of the statements of `KPZ.Statements.SHF.Parameters` (`paper-shf/sections/02-setting.tex:78`,
`01-introduction.tex:51-62`):

* `KPZ.SHF.interactionLog_le` (`InteractionLog.Stmt`): `I_ρ ≤ -log 2`, since `ρ` is supported in
  the closed disk of radius `1/4`, so `|x - x'| ≤ 1/2` on the support of `ρ ⊗ ρ`. The function
  `log |·|` is locally integrable on the plane (`locallyIntegrable_log_norm`), so the inner
  integral is the convolution `ρ ⋆ log |·|`, continuous, and every integral is finite.
* `KPZ.SHF.thetaStar_ge` (`ThetaStar.Stmt`): `θ_* ≥ 4 log 2 - 2γ_E`, from the first.
* `KPZ.SHF.scatteringLength_eq` (`ScatteringLength.Stmt`): `R̄ = R_*(θ) e^{I_ρ}`, by algebra.
* `KPZ.SHF.tsaiInClass` (`TsaiInClass.Stmt`): Tsai's tuning lies in `𝒮(θ)` from some index on:
  with `L = |log ε|` and `a = θ + c_ρ`, `v = π(2L + a)/L²` and `ε e^{2π/v} = e^{-a/2 + a²/(2(2L+a))}`.
-/

open MeasureTheory Filter Topology Real Set Metric
open scoped Convolution

namespace KPZ.SHF

/-- `|log r| ≤ (1 + R²) r⁻¹` for `0 ≤ r ≤ R` (both sides vanish at `r = 0`). -/
private theorem abs_log_le_rpow {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) :
    |Real.log r| ≤ (1 + R ^ 2) * r ^ (-1 : ℝ) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp
  rw [Real.rpow_neg_one]
  have hi : 0 < r⁻¹ := inv_pos.mpr hr
  have h1 : Real.log r ≤ r := (Real.log_le_sub_one_of_pos hr).trans (by linarith)
  have h2 : -Real.log r ≤ r⁻¹ := by
    rw [← Real.log_inv]
    exact (Real.log_le_sub_one_of_pos hi).trans (by linarith)
  have h3 : r ≤ R ^ 2 * r⁻¹ := by
    rw [le_mul_inv_iff₀ hr]
    nlinarith
  rw [add_mul, one_mul, abs_le]
  constructor <;> linarith

/-- `log |x|` is locally integrable on the plane: it is bounded by `(1 + R²)|x|⁻¹` on the disk of
radius `R`, and `|x|⁻¹` is integrable near the origin in dimension two. -/
public theorem locallyIntegrable_log_norm : LocallyIntegrable (fun x : Plane => Real.log ‖x‖) := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, -, hR⟩ := hK.isBounded.exists_pos_norm_lt
  refine IntegrableOn.mono_set ?_ fun x hx => mem_ball_zero_iff.mpr (hR x hx)
  refine integrableOn_ball_of_norm_le_rpow (C := 1 + R ^ 2) (α := 1) (by simp) (by simp)
    ?_ (Real.measurable_log.comp measurable_norm).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  rw [Real.norm_eq_abs]
  exact abs_log_le_rpow (norm_nonneg x) (mem_ball_zero_iff.mp hx).le

private theorem hasCompactSupport_autocorr (η : Mollifier) : HasCompactSupport η.autocorr :=
  HasCompactSupport.intro' (isCompact_closedBall 0 (1 / 4)) isClosed_closedBall fun x hx =>
    η.autocorr_eq_zero_of_lt (by simpa [mem_closedBall, dist_zero_right] using hx)

/-- **`I_ρ ≤ -log 2`** (`02-setting.tex:78`). -/
public theorem interactionLog_le : InteractionLog.Stmt := by
  intro η
  set ρ := η.autocorr with hρdef
  have hρc : Continuous ρ := (DiskProblem.contDiff_diskAutocorr η).continuous
  have hρs : HasCompactSupport ρ := hasCompactSupport_autocorr η
  have hρi : Integrable ρ := hρc.integrable_of_hasCompactSupport hρs
  have hρ0 : ∀ x, 0 ≤ ρ x := DiskProblem.diskAutocorr_nonneg η
  set c : Plane → ℝ :=
    ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun y : Plane => Real.log ‖y‖ with hcdef
  have hinner : ∀ x, ∫ x', ρ x * ρ x' * Real.log ‖x - x'‖ = ρ x * c x := by
    intro x
    simp_rw [mul_assoc]
    rw [integral_const_mul]
    rfl
  have hcont : Continuous c :=
    hρs.continuous_convolution_left _ hρc locallyIntegrable_log_norm
  have hint : Integrable fun x => ρ x * c x :=
    (hρc.mul hcont).integrable_of_hasCompactSupport hρs.mul_right
  have hc : ∀ x, ‖x‖ ≤ 1 / 4 → c x ≤ -Real.log 2 := by
    intro x hx
    have hex : Integrable fun t => ρ t • Real.log ‖x - t‖ :=
      (hρs.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hρc
        locallyIntegrable_log_norm x).integrable
    have hne : ∀ᵐ t ∂(volume : Measure Plane), t ≠ x := by
      rw [ae_iff]
      simp
    calc c x = ∫ t, ρ t • Real.log ‖x - t‖ := rfl
      _ ≤ ∫ t, ρ t * -Real.log 2 := by
        refine integral_mono_ae hex (hρi.mul_const _) ?_
        filter_upwards [hne] with t ht
        rw [smul_eq_mul]
        by_cases ht' : ‖t‖ ≤ 1 / 4
        · refine mul_le_mul_of_nonneg_left ?_ (hρ0 t)
          have hpos : 0 < ‖x - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm ht))
          have hle : ‖x - t‖ ≤ 2⁻¹ := (norm_sub_le x t).trans (by linarith)
          rw [← Real.log_inv]
          exact Real.log_le_log hpos hle
        · rw [hρdef, η.autocorr_eq_zero_of_lt (not_le.mp ht')]
          simp
      _ = -Real.log 2 := by rw [integral_mul_const, η.integral_autocorr, one_mul]
  have hbound : ∀ x, ρ x * c x ≤ ρ x * -Real.log 2 := by
    intro x
    by_cases hx : ‖x‖ ≤ 1 / 4
    · exact mul_le_mul_of_nonneg_left (hc x hx) (hρ0 x)
    · rw [hρdef, η.autocorr_eq_zero_of_lt (not_le.mp hx)]
      simp
  calc interactionLog η = ∫ x, ρ x * c x := by
        rw [interactionLog]
        exact integral_congr_ae (Eventually.of_forall hinner)
    _ ≤ ∫ x, ρ x * -Real.log 2 := integral_mono hint (hρi.mul_const _) hbound
    _ = -Real.log 2 := by rw [integral_mul_const, η.integral_autocorr, one_mul]

/-- **`θ_* ≥ 4 log 2 - 2γ_E`** (`02-setting.tex:78`). -/
public theorem thetaStar_ge : ThetaStar.Stmt := by
  intro η
  have h := interactionLog_le η
  simp only [thetaStar, tuningConst]
  linarith

/-- **`R̄ = R_*(θ) e^{I_ρ}`** (`01-introduction.tex:62`). -/
public theorem scatteringLength_eq : ScatteringLength.Stmt := by
  intro η θ
  simp only [scatteringLength, unitLength, thetaStar, tuningConst]
  rw [← Real.exp_add]
  rw [show 2 * Real.exp (-eulerMascheroniConstant) * Real.exp (-θ / 2) =
      Real.exp (Real.log 2 + -eulerMascheroniConstant + -θ / 2) by
    rw [Real.exp_add, Real.exp_add, Real.exp_log two_pos]]
  congr 1
  ring

/-- With `L = |log ε| > 0` and `2L + a > 0`, Tsai's strength is `π(2L + a)/L²`, and
`ε e^{2π/v} = e^{-a/2 + a²/(2(2L + a))}`. -/
private theorem tsai_length {ε L a : ℝ} (hε : 0 < ε) (hL : L = -Real.log ε) (hL0 : 0 < L)
    (ha : 0 < 2 * L + a) :
    lengthOf ε (2 * π / L + π * a / L ^ 2) =
      Real.exp (-a / 2 + a ^ 2 / (2 * (2 * L + a))) := by
  have hv : 2 * π / L + π * a / L ^ 2 = π * (2 * L + a) / L ^ 2 := by
    field_simp
  rw [lengthOf, hv]
  conv_lhs => rw [← Real.exp_log hε, ← Real.exp_add]
  congr 1
  have hlog : Real.log ε = -L := by linarith
  rw [hlog]
  have h1 : L * 2 + a ≠ 0 := by linarith
  have h2 : 2 * L + a ≠ 0 := ha.ne'
  have h3 : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- **Tsai's tuning lies in `𝒮(θ)` from some index on** (`02-setting.tex:78`). -/
public theorem tsaiInClass : TsaiInClass.Stmt := by
  intro η θ ε v h
  set a := θ + tuningConst η with ha
  set L : ℕ → ℝ := fun k => -Real.log (ε k) with hLdef
  have hε0 : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h.tendsto_eps, Eventually.of_forall fun k => (h.eps_mem k).1⟩
  have hL : Tendsto L atTop atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hε0)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hL.eventually_ge_atTop (|a| + 1))
  have habs : ∀ k, |Real.log (ε k)| = L k := fun k =>
    abs_of_neg (Real.log_neg (h.eps_mem k).1 (h.eps_mem k).2)
  have hLk : ∀ k, |a| + 1 ≤ L (k + k₀) := fun k => hk₀ _ (Nat.le_add_left _ _)
  have hL0 : ∀ k, 0 < L (k + k₀) := fun k => by linarith [hLk k, abs_nonneg a]
  have h2L : ∀ k, 0 < 2 * L (k + k₀) + a := fun k => by
    linarith [hLk k, neg_abs_le a, abs_nonneg a]
  have hvk : ∀ k, v (k + k₀) = 2 * π / L (k + k₀) + π * a / L (k + k₀) ^ 2 := fun k => by
    rw [h.v_eq, tsaiStrength, habs]
  refine ⟨k₀, fun k => (h.eps_mem _).1, fun k => ?_,
    h.tendsto_eps.comp (tendsto_add_atTop_nat k₀), ?_⟩
  · have hv : 2 * π / L (k + k₀) + π * a / L (k + k₀) ^ 2 =
        π * (2 * L (k + k₀) + a) / L (k + k₀) ^ 2 := by
      have := hL0 k
      field_simp
    rw [hvk, hv]
    have := h2L k
    have := hL0 k
    positivity
  · have hlen : ∀ k, lengthOf (ε (k + k₀)) (v (k + k₀)) =
        Real.exp (-a / 2 + a ^ 2 / (2 * (2 * L (k + k₀) + a))) := fun k => by
      rw [hvk]
      exact tsai_length (h.eps_mem _).1 rfl (hL0 k) (h2L k)
    simp_rw [hlen]
    have hu : unitLength η θ = Real.exp (-a / 2 + 0) := by
      rw [unitLength, thetaStar, ha, add_zero]
      congr 1
      ring
    rw [hu]
    refine (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.add ?_)
    refine Tendsto.div_atTop tendsto_const_nhds ?_
    refine Tendsto.const_mul_atTop two_pos (tendsto_atTop_add_const_right _ a ?_)
    exact Tendsto.const_mul_atTop two_pos (hL.comp (tendsto_add_atTop_nat k₀))

end KPZ.SHF
