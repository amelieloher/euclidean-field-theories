module

public import KPZ.Proofs.Sec06.Covariance.Tests
public import KPZ.Proofs.Sec06.Covariance.Geometry
public import KPZ.Statements.Sec10.Defs.Covariance
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Sec10.MeasurementReduction.StationaryCellVariance
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Semigroup
import KPZ.Proofs.Common.Moments

/-! The two normalized readouts and their common bound in the units
chosen in Step 1 of the proof of Lemma 6.10. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.CovarianceExpansion

open Foundations

/-- The two centres in the new measuring unit. -/
@[expose] public noncomputable def scaledCentre (a : ℝ) (y : Plane) (i : Fin 2) : Plane :=
  if i = 0 then 0 else a⁻¹ • y

/-- The pair of tests with original smoothing time one, in units of length a. -/
@[expose] public noncomputable def scaledTest (L : ℝ≥0∞) (a : ℝ) (y : Plane) (i : Fin 2) :
    Plane → ℝ :=
  heatTest L (1 / a ^ 2) (scaledCentre a y i)

public theorem scaledCentre_norm {a : ℝ} (ha : 0 < a) {y : Plane} (hy : ‖y‖ ≤ a) (i : Fin 2) :
    ‖scaledCentre a y i‖ ≤ 1 := by
  unfold scaledCentre
  split
  · rw [norm_zero]; exact zero_le_one
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), ← div_eq_inv_mul]
    exact (div_le_one₀ ha).mpr hy

public theorem scaled_side {l : ℝ≥0∞} (hlt : l < ⊤) {a : ℝ}
    (ha : 0 < a) (haL : a ≤ l.toReal) :
    1 ≤ l / ENNReal.ofReal a ∧ l / ENNReal.ofReal a < ⊤ := by
  have ha₀ := (ENNReal.ofReal_pos.mpr ha).ne'
  have he : ENNReal.ofReal a ≤ l :=
    (ENNReal.ofReal_le_ofReal haL).trans_eq (ENNReal.ofReal_toReal hlt.ne)
  exact ⟨(ENNReal.div_self ha₀ ENNReal.ofReal_ne_top).symm.trans_le
    (ENNReal.div_le_div_right he _), ENNReal.div_lt_top hlt.ne ha₀⟩

private theorem scale_time_le_half {a : ℝ} (ha : Real.sqrt 2 ≤ a) :
    1 / a ^ 2 ≤ 1 / 2 := by
  have ha₀ := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).trans_le ha
  have ha₂ := pow_le_pow_left₀ (Real.sqrt_nonneg _) ha 2
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at ha₂
  exact div_le_div_of_nonneg_left zero_le_one (by norm_num) ha₂

public theorem scaledTest_bounds :
    ∃ U D : ℝ, 1 ≤ U ∧ 0 < D ∧
      (∀ a y, Real.sqrt 2 ≤ a → ‖y‖ ≤ a → ∀ i x,
        scaledTest ⊤ a y i x ∈ Icc (0 : ℝ) (U * a ^ 2)) ∧
      (∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ → ∀ a y,
        (Real.sqrt 2 ≤ a ∧ ‖y‖ ≤ a) ∨ (a = 1 ∧ l.toReal ≤ 2) →
        ∀ i x, scaledTest l a y i x ∈ Icc (0 : ℝ) (U * a ^ 2)) ∧
      ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ → ∀ a y,
        Real.sqrt 2 ≤ a → ‖y‖ ≤ a →
        ∀ i x, ‖x‖ ≤ l.toReal / 4 →
        |scaledTest l a y i x - scaledTest ⊤ a y i x| ≤
          (U * a ^ 2) * (D / l.toReal ^ 2) := by
  obtain ⟨c, C, hc, hC, hComp⟩ := heatTest_comparison
  obtain ⟨M, hM, hsmall⟩ := heatTest_small_period_bound
  let U := M + Real.exp 1
  have hU₀ : Real.exp 1 ≤ U := le_add_of_nonneg_left (zero_le_one.trans hM)
  refine ⟨U, C / c, hM.trans (le_add_of_nonneg_right (Real.exp_pos _).le), div_pos hC hc, ?_, ?_, ?_⟩
  · intro a y ha hy i x
    have ha₀ := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).trans_le ha
    have hS : 0 < 1 / a ^ 2 := by positivity
    refine ⟨heatTest_nonneg ⊤ hS _ _, (plane_heatTest_le hS (scale_time_le_half ha)
      (scaledCentre_norm ha₀ hy i) x).trans ?_⟩
    rw [div_div_eq_mul_div, div_one]
    exact mul_le_mul_of_nonneg_right hU₀ (sq_nonneg _)
  · intro l hl hlt a y h i x
    rcases h with ⟨ha, hy⟩ | ⟨rfl, hsmallL⟩
    · have ha₀ := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).trans_le ha
      have hS : 0 < 1 / a ^ 2 := by positivity
      refine ⟨heatTest_nonneg l hS _ _, ((hComp l hl hlt _ hS (scale_time_le_half ha)
        _ (scaledCentre_norm ha₀ hy i)).1 x).trans ?_⟩
      rw [div_div_eq_mul_div, div_one]
      exact mul_le_mul_of_nonneg_right hU₀ (sq_nonneg _)
    · unfold scaledTest
      rw [one_pow, div_one, mul_one]
      exact ⟨heatTest_nonneg l one_pos _ _, (hsmall l hl hlt hsmallL _ _).trans
        (le_add_of_nonneg_right (Real.exp_pos _).le)⟩
  · intro l hl hlt a y ha hy i x hx
    have ha₀ := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).trans_le ha
    have hS : 0 < 1 / a ^ 2 := by positivity
    have hL : 0 < l.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hl).ne' hlt.ne
    have hE : Real.exp (-c * l.toReal ^ 2) ≤ 1 / (c * l.toReal ^ 2) := by
      rw [neg_mul, Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity)
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    have hb := (hComp l hl hlt _ hS (scale_time_le_half ha) _
      (scaledCentre_norm ha₀ hy i)).2 x hx
    refine hb.trans ?_
    rw [div_div_eq_mul_div, div_one]
    calc
      _ ≤ C * (U * a ^ 2) * (1 / (c * l.toReal ^ 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hU₀ (sq_nonneg _)) hC.le) hE (Real.exp_pos _).le (by positivity)
      _ = _ := by field_simp [hc.ne', hL.ne']

public theorem representative_eq_self {l : ℝ≥0∞} (hl : 0 < l.toReal) {x : Plane}
    (hx : ‖x‖ ≤ l.toReal / 4) : torusRepresentative l x = x := by
  ext i
  have hi := (PiLp.norm_apply_le x i).trans hx
  rw [Real.norm_eq_abs] at hi
  have hi₀ : - (1 / 4 : ℝ) ≤ x i / l.toReal := by
    apply (le_div_iff₀ hl).mpr
    linarith only [(abs_le.mp hi).1]
  have hi₁ : x i / l.toReal ≤ 1 / 4 := by
    apply (div_le_iff₀ hl).mpr
    linarith only [(abs_le.mp hi).2]
  have hf : ⌊x i / l.toReal + 1 / 2⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  change x i - l.toReal * (⌊x i / l.toReal + 1 / 2⌋ : ℝ) = x i
  rw [hf, Int.cast_zero, mul_zero, sub_zero]

/-- Covariance depends on the observation point only modulo the period. -/
public theorem covariance_representative {η : Mollifier} {l : ℝ≥0∞} {d v t : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ) (ht : 0 ≤ t) (y : Plane) :
    stationaryMeanCovariance η d v μ P ξ t 1 0 (torusRepresentative l y) =
      stationaryMeanCovariance η d v μ P ξ t 1 0 y := by
  have hper := (flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 t ht).2.2.1
  unfold stationaryMeanCovariance
  apply integral_congr_ae
  filter_upwards [hμ.2.1] with h hh
  apply KPZ.covariance_congr_ae (ae_eq_refl _)
  filter_upwards [hper] with ω hω
  let H := flow η d v ξ 0 t h ω
  have hHp : IsPeriodic l H := (hω h hh.1).1
  have hp := HeightHeat.heatAverage_periodic 1 (l := l) (g := fun x => Real.exp (H x))
    (fun b hb x => congrArg Real.exp (hHp b hb x))
    (torusRepresentative l y - y) (representative_sub_mem l y) y
  rw [add_sub_cancel] at hp
  exact congrArg Real.log hp

end KPZ.CovarianceExpansion
