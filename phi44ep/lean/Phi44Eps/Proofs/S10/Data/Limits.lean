module

public import Phi44Eps.Statements.S10.FixedPoint
public import Phi44Eps.Statements.S7.FlowStatements
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Phi44Eps.Proofs.S7.Series.Shape
import Phi44Eps.Proofs.S10.Data.Measures

/-!
# Limits of the measures `P_R` and `μ_{n,R}`

Paper `paper/phi44eps.tex`, lines 3341, 3384 and 3403. If the measures `P_R` and `μ_{n,R}` of one law converge along lengths `N_k → ∞` against continuous functions of polynomial growth, then the limits have finite moments, the limit of
`μ_{n,R}` is carried by the configurations with the first point at the origin, `μ_1 = P/χ̄`, and the total mass of the limit of `μ_{2,R}` is `6 lim g_R`.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.FixedData

section Moments

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {μ : ℕ → Measure E} {ν : Measure E}

theorem lintegral_norm_pow_lt_top (h : ConvergesPolynomially μ ν) (k : ℕ) : ∫⁻ z, ENNReal.ofReal (‖z‖ ^ k) ∂ν < ⊤ := by
  refine (h (fun z => ‖z‖ ^ k) (by fun_prop) ⟨1, k, fun z => ?_⟩).1.lintegral_lt_top
  rw [abs_of_nonneg (by positivity), one_mul]
  exact pow_le_pow_left₀ (norm_nonneg z) (by linarith) k

theorem lintegral_weight_pow_lt_top (h : ConvergesPolynomially μ ν) (k : ℕ) : ∫⁻ z, ENNReal.ofReal ((1 + ‖z‖) ^ k) ∂ν < ⊤ := by
  refine (h (fun z => (1 + ‖z‖) ^ k) (by fun_prop) ⟨1, k, fun z => ?_⟩).1.lintegral_lt_top
  rw [abs_of_nonneg (by positivity), one_mul]

end Moments

variable {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ} {N : ℕ → ℝ}

/-- The first point of a configuration stays at the origin. -/
theorem ae_limit {n : ℕ} (hn : 0 < 2 * n) {ν : Measure (Fin (2 * n) → Space)} (h : ConvergesPolynomially (fun k => runningShape ε g lam (N k) n) ν) :
    ∀ᵐ z ∂ν, z ⟨0, hn⟩ = 0 := by
  obtain ⟨a1, -, a3⟩ := h (fun z => ‖z ⟨0, hn⟩‖) (by fun_prop) ⟨1, 1, fun z => by
    rw [abs_of_nonneg (norm_nonneg _), one_mul, pow_one]
    exact (norm_le_pi_norm z _).trans (by linarith)⟩
  have a4 : ∫ z, ‖z ⟨0, hn⟩‖ ∂ν = 0 := by
    refine tendsto_nhds_unique a3 (tendsto_const_nhds.congr fun k => (integral_eq_zero_of_ae ?_).symm)
    filter_upwards [ae_runningShape n hn] with z hz
    simp [hz]
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun z => norm_nonneg _) a1).1 a4] with z hz
  simpa using hz

private theorem continuous_displacementConfig : Continuous displacementConfig := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp only [displacementConfig] <;> fun_prop

private theorem integral_displacement (F : BoundedContinuousFunction (Fin 2 → Space) ℝ) {c : ℝ} (hc : 0 ≤ c) (P : Measure Space) :
    ∫ z, F z ∂(ENNReal.ofReal c • P.map displacementConfig) = c * ∫ v, F (displacementConfig v) ∂P := by
  rw [integral_smul_measure, ENNReal.toReal_ofReal hc, integral_map measurable_displacementConfig.aemeasurable F.continuous.measurable.aestronglyMeasurable, smul_eq_mul]

/-- `μ_1 = P/χ̄` for the limits (line 3384). -/
theorem shape_one_limit (hp : IsFlowParam ε g lam) (hχ : ∀ R : ℝ, 0 < R → cutSusceptibility ε g lam R < ⊤) (hN : Tendsto N atTop atTop) {x : ℝ} (hx : 0 < x)
    (hs : Tendsto (fun k => scaledChi ε g lam (N k)) atTop (𝓝 x)) {P : Measure Space} [IsFiniteMeasure P] {ν : Measure (Fin 2 → Space)} [IsFiniteMeasure ν]
    (hP : ConvergesPolynomially (fun k => runningProfile ε g lam (N k)) P) (hS : ConvergesPolynomially (fun k => runningShape ε g lam (N k) 1) ν) :
    ν = ENNReal.ofReal x⁻¹ • P.map displacementConfig := by
  have hf : IsFiniteMeasure (ENNReal.ofReal x⁻¹ • P.map displacementConfig) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
  have b1 := (hS F F.continuous ⟨‖F‖, 0, fun z => by simpa using F.norm_coe_le_norm z⟩).2.2
  have b2 := (hP (fun v => F (displacementConfig v)) (F.continuous.comp continuous_displacementConfig)
    ⟨‖F‖, 0, fun z => by simpa using F.norm_coe_le_norm (displacementConfig z)⟩).2.2
  rw [integral_displacement F (inv_nonneg.2 hx.le)]
  refine tendsto_nhds_unique b1 (((hs.inv₀ hx.ne').mul b2).congr' ?_)
  filter_upwards [hN.eventually_gt_atTop 0] with k hk
  have h0 : 0 ≤ (scaledChi ε g lam (N k))⁻¹ := inv_nonneg.2 (mul_nonneg (Real.rpow_nonneg hk.le _) ENNReal.toReal_nonneg)
  have h1 := integral_displacement F h0 (runningProfile ε g lam (N k))
  rw [← runningShape_one_eq hp hk (hχ _ hk)] at h1
  exact h1.symm

/-- The total mass of `μ_2` is `6g` for the limits (line 3403). -/
theorem shape_two_limit (hp : IsFlowParam ε g lam) (hχ : ∀ R : ℝ, 0 < R → cutSusceptibility ε g lam R < ⊤) (hN : Tendsto N atTop atTop) {x : ℝ}
    (hs : Tendsto (fun k => runningCoupling ε g lam (N k)) atTop (𝓝 x)) {ν : Measure (Fin (2 * 2) → Space)} [IsFiniteMeasure ν]
    (hS : ConvergesPolynomially (fun k => runningShape ε g lam (N k) 2) ν) : ν Set.univ = ENNReal.ofReal (6 * x) := by
  have a3 := (hS (fun _ => 1) continuous_const ⟨1, 0, fun z => by simp⟩).2.2
  have h : ∫ _z, (1 : ℝ) ∂ν = 6 * x := by
    refine tendsto_nhds_unique a3 ((hs.const_mul 6).congr' ?_)
    filter_upwards [hN.eventually_gt_atTop 0] with k hk
    have hgk := (shapeSeries ε g lam _ hp hk (hχ _ hk)).coupling_pos
    rw [integral_const, smul_eq_mul, mul_one, measureReal_def, runningShape_two_univ hp hk (hχ _ hk), ENNReal.toReal_ofReal (by positivity)]
  rw [← h, integral_const, smul_eq_mul, mul_one, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

end Phi44Eps.Proofs.FixedData
