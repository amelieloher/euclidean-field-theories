module

public import KPZ.Statements.SHF.Setting
import KPZ.Proofs.SHF.LimitProps.Slab
import KPZ.Proofs.SHF.LimitProps.MeanLimit
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.UrysohnsLemma

/-!
# The mean of a limit point

`KPZ.SHF.limitMean` proves `LimitMean.Stmt` ((T4), first half, `02-setting.tex:74`): for a
reference limit point `Z` and `s < t`, the mean measure `E[Z_{s,t}]` is `p_{t-s}(y-x) dx dy`.

The identity on nonnegative compactly supported continuous tests is `mean_limit_test`. Both sides
are then integrals against two measures on `ℝ² × ℝ²`: the mean measure `P.bind Z_{s,t}` and the
heat measure `p_{t-s}(y-x) dx dy`. Both are finite on compacts (an Urysohn function dominates the
indicator of a compact set), hence regular, and they agree on `C_c`; so they are equal
(`Measure.ext_of_integral_eq_on_compactlySupported`), which is the statement for every measurable
`f ≥ 0`.
-/

open MeasureTheory Set Filter
open scoped ENNReal CompactlySupported

namespace KPZ.SHF.LimitProps

/-- A measure whose integrals of nonnegative compactly supported continuous tests are finite is
finite on compact sets. -/
theorem isFiniteMeasureOnCompacts_of_test {μ : Measure (Plane × Plane)}
    (h : ∀ f : C_c(Plane × Plane, ℝ), (∀ z, 0 ≤ f z) → ∫⁻ z, ENNReal.ofReal (f z) ∂μ ≠ ⊤) :
    IsFiniteMeasureOnCompacts μ := by
  refine ⟨fun K hK => ?_⟩
  obtain ⟨g, hg1, -, hgc, hg01⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (disjoint_empty K)
  let f : C_c(Plane × Plane, ℝ) := ⟨g, hgc⟩
  refine lt_of_le_of_lt ?_ (h f fun z => (hg01 z).1).lt_top
  calc μ K = ∫⁻ z, K.indicator 1 z ∂μ := (lintegral_indicator_one hK.measurableSet).symm
    _ ≤ _ := lintegral_mono fun z => by
      by_cases hz : z ∈ K
      · have : g z = 1 := hg1 hz
        simp [hz, f, this]
      · simp [hz]

/-- Two measures, finite on compacts, with the same integrals of nonnegative compactly supported
continuous tests, are equal. -/
theorem measure_eq_of_test {μ ν : Measure (Plane × Plane)} [IsFiniteMeasureOnCompacts μ]
    [IsFiniteMeasureOnCompacts ν]
    (h : ∀ f : C_c(Plane × Plane, ℝ), (∀ z, 0 ≤ f z) →
      ∫⁻ z, ENNReal.ofReal (f z) ∂μ = ∫⁻ z, ENNReal.ofReal (f z) ∂ν) : μ = ν := by
  have h' (f : C_c(Plane × Plane, ℝ)) :
      ∫⁻ z, ENNReal.ofReal (f z) ∂μ = ∫⁻ z, ENNReal.ofReal (f z) ∂ν := by
    have e (z : Plane × Plane) : ENNReal.ofReal (f z) = ENNReal.ofReal ((f ⊔ 0) z) := by
      rw [CompactlySupportedContinuousMap.sup_apply, CompactlySupportedContinuousMap.zero_apply]
      rcases le_total (f z) 0 with hz | hz
      · rw [max_eq_right hz, ENNReal.ofReal_of_nonpos hz, ENNReal.ofReal_zero]
      · rw [max_eq_left hz]
    simp_rw [e]
    refine h _ fun z => ?_
    rw [CompactlySupportedContinuousMap.sup_apply]
    exact le_max_right _ _
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part f.integrable,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part f.integrable, h' f]
  have := h' (-f)
  simp only [CompactlySupportedContinuousMap.coe_neg, Pi.neg_apply] at this
  rw [this]

/-- **The mean of a limit point** ((T4), first half, `02-setting.tex:74`). -/
public theorem _root_.KPZ.SHF.limitMean : LimitMean.Stmt := by
  intro η Ω _ P _ Z hZ s t hst f hf
  have hZr := hZ.1
  have hr : 0 < t - s := sub_pos.2 hst
  have hheat : Measurable fun z : Plane × Plane =>
      ENNReal.ofReal (heatKernel (t - s) (z.2 - z.1)) := by
    unfold heatKernel
    fun_prop
  set μ := P.bind (Z s t) with hμ_def
  set ν := (volume : Measure (Plane × Plane)).withDensity
    (fun z => ENNReal.ofReal (heatKernel (t - s) (z.2 - z.1))) with hν_def
  have hμ (g : Plane × Plane → ℝ≥0∞) (hg : Measurable g) :
      ∫⁻ z, g z ∂μ = ∫⁻ ω, ∫⁻ z, g z ∂(Z s t ω) ∂P :=
    Measure.lintegral_bind (hZr.measurable s t).aemeasurable hg.aemeasurable
  have hν (g : Plane × Plane → ℝ≥0∞) (hg : Measurable g) :
      ∫⁻ z, g z ∂ν = ∫⁻ z, g z * ENNReal.ofReal (heatKernel (t - s) (z.2 - z.1)) := by
    rw [hν_def, lintegral_withDensity_eq_lintegral_mul _ hheat hg]
    exact lintegral_congr fun z => mul_comm _ _
  have hmeas (g : C_c(Plane × Plane, ℝ)) : Measurable fun z => ENNReal.ofReal (g z) :=
    ENNReal.measurable_ofReal.comp (map_continuous g).measurable
  have htest (g : C_c(Plane × Plane, ℝ)) (hg : ∀ z, 0 ≤ g z) :
      ∫⁻ z, ENNReal.ofReal (g z) ∂μ = ∫⁻ z, ENNReal.ofReal (g z) ∂ν := by
    rw [hμ _ (hmeas g), hν _ (hmeas g)]
    exact mean_limit_test hZ hst g hg
  have : IsFiniteMeasureOnCompacts ν := isFiniteMeasureOnCompacts_of_test fun g _ => by
    rw [hν _ (hmeas g)]
    exact lintegral_test_heat_ne_top g hr
  have : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_of_test fun g hg => by
    rw [htest g hg, hν _ (hmeas g)]
    exact lintegral_test_heat_ne_top g hr
  rw [← hμ f hf, ← hν f hf, measure_eq_of_test htest]

end KPZ.SHF.LimitProps
