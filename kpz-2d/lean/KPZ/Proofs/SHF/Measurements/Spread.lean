module

public import KPZ.Defs.SHF.Measurements
public import KPZ.Proofs.SHF.Measurements.SpreadPath
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# The spread of the limit: `𝒩_R < ∞` and (e.N.id) (Step 1 of Proposition 5.3)

Source: `paper-shf/sections/05-coupling.tex:89` (Step 1 of the proof of Proposition 5.3, `p.meas`).

For a measurable random measure `ν₀` with, almost surely, `∫ p_{8T} dν₀ < ∞` and `ν₀ ≠ 0`
(`T = R²`), and `F_{2T}(ν₀, 0) - F_T(ν₀, 0)` integrable:
`𝒩_R = (log 2)⁻¹ ∫_T^{2T} E[∫ |y|²/(2s) m^0_s(ν₀; dy)] ds/s < ∞` and
`𝒩_R = 1 + E[F_{2T}(ν₀,0) - F_T(ν₀,0)]/log 2` (`limitSpread_eq`).

The proof integrates the identity of `spread_path` (one measure) over `ω`; the exchange of the
integrals in `s` and `ω` (Tonelli) uses the joint measurability of a version of the integrand that
is continuous in `s` (Carathéodory).
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace KPZ.SHF.MeasurementsProof

theorem measurable_heatMass_fun {b : ℝ} :
    Measurable fun ν : Measure Plane => heatMass b ν 0 :=
  Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp
    ((continuous_heatKernel_space b).comp (continuous_const.sub continuous_id)).measurable)

/-- The integral of a function against `m^0_s(ν; ·)`. -/
theorem lintegral_measureMaximiser (s : ℝ) (ν : Measure Plane) {g : Plane → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ y, g y ∂(measureMaximiser s ν 0) =
      (heatMass s ν 0)⁻¹ * ∫⁻ x, ENNReal.ofReal (heatKernel s (0 - x)) * g x ∂ν := by
  rw [measureMaximiser, lintegral_smul_measure, smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul _
      (show Measurable (fun x : Plane => ENNReal.ofReal (heatKernel s (0 - x))) from
        ENNReal.measurable_ofReal.comp
          ((continuous_heatKernel_space _).comp (continuous_const.sub continuous_id)).measurable)
      hg]
  rfl

/-- The integrand of `𝒩` at the time `s`, for one measure. -/
noncomputable def spreadIntegrand (s : ℝ) (ν : Measure Plane) : ℝ≥0∞ :=
  (∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2 / (2 * s)) ∂(measureMaximiser s ν 0)) / ENNReal.ofReal s

theorem measurable_spreadIntegrand (s : ℝ) : Measurable (spreadIntegrand s) := by
  have hg : Measurable fun y : Plane => ENNReal.ofReal (‖y‖ ^ 2 / (2 * s)) :=
    ENNReal.measurable_ofReal.comp (by fun_prop : Continuous fun y : Plane => ‖y‖ ^ 2 / (2 * s)).measurable
  have h : spreadIntegrand s = fun ν => (heatMass s ν 0)⁻¹ *
      (∫⁻ x, ENNReal.ofReal (heatKernel s (0 - x)) * ENNReal.ofReal (‖x‖ ^ 2 / (2 * s)) ∂ν) /
        ENNReal.ofReal s := by
    funext ν; rw [spreadIntegrand, lintegral_measureMaximiser s ν hg]
  rw [h]
  refine ((measurable_heatMass_fun.inv).mul (Measure.measurable_lintegral ?_)).div_const _
  exact (ENNReal.measurable_ofReal.comp ((continuous_heatKernel_space _).comp
    (continuous_const.sub continuous_id)).measurable).mul hg

/-- The clamp of `s` to `[T, 2T]`. -/
noncomputable def clampT (T s : ℝ) : ℝ := max T (min s (2 * T))

theorem continuous_clampT (T : ℝ) : Continuous (clampT T) := by
  unfold clampT; fun_prop

theorem clampT_mem {T : ℝ} (hT : 0 < T) (s : ℝ) : clampT T s ∈ Icc T (2 * T) :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem clampT_of_mem {T s : ℝ} (hs : s ∈ Icc T (2 * T)) : clampT T s = s := by
  unfold clampT; rw [min_eq_left hs.2, max_eq_right hs.1]

/-- The good measures: `∫ p_{8T} dν < ∞` and `ν ≠ 0` (through `∫ p_T dν > 0`). -/
def GoodMeasure (T : ℝ) (ν : Measure Plane) : Prop :=
  heatMass (8 * T) ν 0 < ⊤ ∧ 0 < heatMass T ν 0

theorem measurableSet_goodMeasure (T : ℝ) : MeasurableSet {ν : Measure Plane | GoodMeasure T ν} :=
  (measurableSet_lt measurable_heatMass_fun measurable_const).inter
    (measurableSet_lt measurable_const measurable_heatMass_fun)

/-- For one good measure: the clamped integrand is continuous in `s`, and its integral over
`[T, 2T]` is `ofReal (log 2 + F_{2T} - F_T)` with a nonnegative argument. -/
theorem spread_path_lintegral {T : ℝ} (hT : 0 < T) {ν : Measure Plane} (hν : GoodMeasure T ν) :
    Continuous (fun s => spreadIntegrand (clampT T s) ν) ∧
    0 ≤ Real.log 2 + measureHeight (2 * T) ν 0 - measureHeight T ν 0 ∧
    ∫⁻ s in Icc T (2 * T), spreadIntegrand s ν =
      ENNReal.ofReal (Real.log 2 + measureHeight (2 * T) ν 0 - measureHeight T ν 0) := by
  obtain ⟨G, hGc, hG, hGi⟩ := spread_path hT hν.1 hν.2
  have hcl : (fun s => spreadIntegrand (clampT T s) ν) =
      fun s => ENNReal.ofReal (G (clampT T s)) := by
    funext s; exact (hG _ (clampT_mem hT s)).2
  have hT2 : T ≤ 2 * T := by linarith
  have hnn : 0 ≤ ∫ s in T..2 * T, G s :=
    intervalIntegral.integral_nonneg hT2 fun s hs => (hG s hs).1
  refine ⟨?_, hGi ▸ hnn, ?_⟩
  · rw [hcl]
    exact ENNReal.continuous_ofReal.comp
      (hGc.comp_continuous (continuous_clampT T) (clampT_mem hT))
  · rw [setLIntegral_congr_fun measurableSet_Icc (f := fun s => spreadIntegrand s ν)
      (g := fun s => ENNReal.ofReal (G s))
      fun s hs => (hG s hs).2, ← hGi, intervalIntegral.integral_of_le hT2,
      ← integral_Icc_eq_integral_Ioc, ofReal_integral_eq_lintegral_ofReal
        (hGc.integrableOn_Icc) ((ae_restrict_iff' measurableSet_Icc).2
          (ae_of_all _ fun s hs => (hG s hs).1))]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **(e.N.id) for the limit** (Step 1 of Proposition 5.3, the limit part): for a measurable
random measure with almost surely `∫ p_{8R²} dν₀ < ∞`, `∫ p_{R²} dν₀ > 0`, and
`F_{2R²}(ν₀,0) - F_{R²}(ν₀,0)` integrable, `𝒩_R < ∞` and
`𝒩_R = 1 + E[F_{2R²}(ν₀,0) - F_{R²}(ν₀,0)]/log 2`. -/
theorem limitSpread_eq {ν₀ : Ω → Measure Plane} (hmeas : Measurable ν₀) {R : ℝ} (hR : 0 < R)
    (hgood : ∀ᵐ ω ∂P, heatMass (8 * R ^ 2) (ν₀ ω) 0 < ⊤ ∧ 0 < heatMass (R ^ 2) (ν₀ ω) 0)
    (hint : Integrable (fun ω => measureHeight (2 * R ^ 2) (ν₀ ω) 0 -
      measureHeight (R ^ 2) (ν₀ ω) 0) P) :
    limitSpreadENN P ν₀ R < ⊤ ∧
    limitSpread P ν₀ R = 1 + (∫ ω, (measureHeight (2 * R ^ 2) (ν₀ ω) 0 -
      measureHeight (R ^ 2) (ν₀ ω) 0) ∂P) / Real.log 2 := by
  set T := R ^ 2 with hTdef
  have hT : 0 < T := by positivity
  set D : Ω → ℝ := fun ω => measureHeight (2 * T) (ν₀ ω) 0 - measureHeight T (ν₀ ω) 0 with hD
  set good : Set Ω := ν₀ ⁻¹' {ν | GoodMeasure T ν} with hgooddef
  have hgm : MeasurableSet good := hmeas (measurableSet_goodMeasure T)
  have hgae : ∀ᵐ ω ∂P, ω ∈ good := hgood
  -- the version continuous in `s`
  set u : ℝ → Ω → ℝ≥0∞ := fun s => good.indicator fun ω => spreadIntegrand (clampT T s) (ν₀ ω)
    with hu
  have hu_meas : Measurable (Function.uncurry u) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun ω => ?_) (fun s => ?_)
    · by_cases hω : ω ∈ good
      · simp only [hu, indicator_of_mem hω]
        exact (spread_path_lintegral hT hω).1
      · simp only [hu, indicator_of_notMem hω]
        exact continuous_const
    · exact ((measurable_spreadIntegrand _).comp hmeas).indicator hgm
  -- the integrand of `𝒩` at `s ∈ [T, 2T]`
  have hstep : ∀ s ∈ Icc T (2 * T), (∫⁻ ω, ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2 / (2 * s))
      ∂(measureMaximiser s (ν₀ ω) 0) ∂P) / ENNReal.ofReal s = ∫⁻ ω, u s ω ∂P := by
    intro s hs
    have hs0 : 0 < s := by linarith [hs.1]
    rw [ENNReal.div_eq_inv_mul, ← lintegral_const_mul' _ _
      (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hs0).ne')]
    refine lintegral_congr_ae (hgae.mono fun ω hω => ?_)
    simp only [hu, indicator_of_mem hω, clampT_of_mem hs, spreadIntegrand,
      ENNReal.div_eq_inv_mul]
  have hENN : limitSpreadENN P ν₀ R =
      ENNReal.ofReal (Real.log 2)⁻¹ * ENNReal.ofReal (∫ ω, (Real.log 2 + D ω) ∂P) := by
    rw [limitSpreadENN, setLIntegral_congr_fun measurableSet_Icc hstep,
      lintegral_lintegral_swap hu_meas.aemeasurable]
    congr 1
    have hint' : Integrable (fun ω => Real.log 2 + D ω) P := (integrable_const _).add hint
    rw [ofReal_integral_eq_lintegral_ofReal hint'
      (hgae.mono fun ω hω => by
        have := (spread_path_lintegral hT hω).2.1; simp only [hD, Pi.zero_apply]; linarith)]
    refine lintegral_congr_ae (hgae.mono fun ω hω => ?_)
    show ∫⁻ s in Icc T (2 * T), u s ω = ENNReal.ofReal (Real.log 2 + D ω)
    rw [setLIntegral_congr_fun measurableSet_Icc (f := fun s => u s ω)
      (g := fun s => spreadIntegrand s (ν₀ ω))
      fun s hs => by simp only [hu, indicator_of_mem hω, clampT_of_mem hs]]
    rw [(spread_path_lintegral hT hω).2.2]
    congr 1
    simp only [hD]; ring
  have hED : ∫ ω, (Real.log 2 + D ω) ∂P = Real.log 2 + ∫ ω, D ω ∂P := by
    rw [integral_add (integrable_const _) hint, integral_const, probReal_univ, one_smul]
  have hnn : 0 ≤ ∫ ω, (Real.log 2 + D ω) ∂P :=
    integral_nonneg_of_ae (hgae.mono fun ω hω => by
      have := (spread_path_lintegral hT hω).2.1; simp only [hD, Pi.zero_apply]; linarith)
  refine ⟨by rw [hENN]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top, ?_⟩
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [limitSpread, hENN, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2 hlog.le),
    ENNReal.toReal_ofReal hnn, hED]
  field_simp

end KPZ.SHF.MeasurementsProof
