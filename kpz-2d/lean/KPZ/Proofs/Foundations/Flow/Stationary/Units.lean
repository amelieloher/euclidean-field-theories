module

public import KPZ.Statements.Foundations.Stationary
public import KPZ.Statements.Foundations.FlowLaw
public import KPZ.Statements.Foundations.Kernel
import KPZ.Proofs.Foundations.Flow.Stationary.Transport
import KPZ.Proofs.Foundations.Maps.MapNoise
import KPZ.Proofs.Foundations.Maps.SpaceTimeMaps
import KPZ.Proofs.Foundations.Maps.Torus
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import KPZ.Proofs.Common.Cell
import KPZ.Proofs.Common.CellDilation

/-!
# Changing the length and time units of a stationary law

Use the dilation of Section 6.2 and Section 8.1.
The spatial change of variables follows the cell dilation calculation in
`KPZ.Proofs.Foundations.Maps.SpaceTimeMaps`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations

open StationaryProof

private theorem mean_scale {a : ℝ} (ha : 0 < a) {l : ℝ≥0∞}
    (hl : 0 < l / ENNReal.ofReal a) (hlt : l / ENNReal.ofReal a < ⊤) (h : Height) :
    cellMean (l / ENNReal.ofReal a) (fun x => h (a • x)) = cellMean l h := by
  have hint : Integrable (fun x : Plane => h (a • x))
      ((volume.restrict (cell l)).map (fun z : Plane => a⁻¹ • z)) := by
    rw [KPZ.map_cell_dilation ha]
    have hc : IntegrableOn (fun x : Plane => h (a • x))
        (Metric.closedBall (0 : Plane) (l / ENNReal.ofReal a).toReal) :=
      (h.continuous.comp (continuous_const_smul a)).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)
    exact (hc.mono_set (KPZ.cell_subset_ball hl hlt)).smul_measure ENNReal.ofReal_ne_top
  have hi := integral_map (measurable_const_smul a⁻¹).aemeasurable hint.aestronglyMeasurable
  rw [KPZ.map_cell_dilation ha, integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg a)] at hi
  simp only [smul_smul, mul_inv_cancel₀ ha.ne', one_smul, smul_eq_mul] at hi
  unfold cellMean
  rw [← hi, ENNReal.toReal_div, ENNReal.toReal_ofReal ha.le, div_pow]
  by_cases hL : l.toReal = 0
  · simp [hL]
  · field_simp

private theorem periodic_scale {a : ℝ} (ha : 0 < a) {l : ℝ≥0∞} {h : Height}
    (hp : IsPeriodic l h) :
    IsPeriodic (l / ENNReal.ofReal a) (fun x => h (a • x)) := by
  intro b hb x
  obtain ⟨m, rfl⟩ := hb
  have he : a • ((l / ENNReal.ofReal a).toReal •
      WithLp.toLp 2 (fun i : Fin 2 => (m i : ℝ))) =
      l.toReal • WithLp.toLp 2 (fun i : Fin 2 => (m i : ℝ)) := by
    rw [smul_smul, ENNReal.toReal_div, ENNReal.toReal_ofReal ha.le,
      show a * (l.toReal / a) = l.toReal by field_simp]
  change h (a • (x + _)) = h (a • x)
  rw [smul_add, he]
  exact hp _ ⟨m, rfl⟩ _

theorem stationaryUnits_of (h4 : FlowTransform.Stmt)
    (h6 : FlowLaw.Stmt) : StationaryUnits.Stmt := by
  intro η d v l hd hv hdl hlt μ hμ a ha
  have hl := lt_of_lt_of_le (ENNReal.ofReal_pos.2 hd) hdl
  let L := l / ENNReal.ofReal a
  have ha0 := (ENNReal.ofReal_pos.2 ha).ne'
  have hD : 0 < d / a := div_pos hd ha
  have hDL : ENNReal.ofReal (d / a) ≤ L := by
    rw [ENNReal.ofReal_div_of_pos ha]
    exact ENNReal.div_le_div_right hdl _
  have hLt : L < ⊤ := ENNReal.div_lt_top hlt.ne ha0
  have hL := lt_of_lt_of_le (ENNReal.ofReal_pos.2 hD) hDL
  let F : Height → Height := fun h => h.comp ⟨fun x => a • x, continuous_const_smul a⟩
  have hF : Measurable F := (ContinuousMap.continuous_precomp _).measurable
  obtain ⟨Ω, mΩ, P, ξ, hP, hξ⟩ := exists_regular l hl
  let := mΩ
  let := hP
  let : IsProbabilityMeasure μ := hμ.1
  obtain ⟨hS, hSmap⟩ := (spaceTimeMaps l hl).2.2 a ha
  let ξa : NoiseSpace L → Ω → ℝ := mapNoise (spaceTimeUnitChange a) (a⁻¹ ^ 2) ξ
  have hξa : IsRegularWhiteNoise L ξa P :=
    (mapNoise_isWhiteNoise l L _ _ hS (by positivity) hSmap Ω P ξ hξ.toIsWhiteNoise).2.1 hξ
  let ζ : NoiseSpace l → Height × Ω → ℝ := fun f q => ξ f q.2
  let ζa : NoiseSpace L → Height × Ω → ℝ := fun f q => ξa f q.2
  have hζ : IsRegularWhiteNoise l ζ (μ.prod P) := product_noise hξ μ
  have hζa : IsRegularWhiteNoise L ζa (μ.prod P) := product_noise hξa μ
  have hfst : (μ.prod P).map Prod.fst = μ := measurePreserving_fst.map_eq
  have hstart := start_support hl hlt hμ measurable_fst hfst
  have hH : Measurable (F ∘ (Prod.fst : Height × Ω → Height)) := hF.comp measurable_fst
  have hmap : (μ.prod P).map (F ∘ Prod.fst) = μ.map F := by
    rw [← Measure.map_map hF measurable_fst, hfst]
  rw [← hmap]
  apply stationary_from_start h6 hD hv hDL hLt hζa hH (image_start_indep hξa hF 0)
  · filter_upwards [hstart] with q hq
    exact ⟨periodic_scale ha hq.1, (mean_scale ha hL hLt q.1).trans hq.2⟩
  · intro t ht
    let r := t * a ^ 2
    have hr : 0 < r := mul_pos ht (sq_pos_of_pos ha)
    let U : Height × Ω → Height := fun q => flow η d v ζ 0 r q.1 q
    have hU : Measurable U := measurable_random_flow hd hv hdl hζ hr.le measurable_fst
    have hlaw : (μ.prod P).map (center l ∘ U) = μ :=
      hμ.2.2 _ _ ζ hζ Prod.fst measurable_fst hfst (product_indep hξ μ _) r hr
    have htr := (h4 η d v l hd hv hdl hlt _ _ ζ hζ 0 r hr.le).2.2 a ha
    have hEq : (fun q : Height × Ω => center L (flow η (d / a) v ζa 0 t (F q.1) q))
        =ᵐ[μ.prod P] F ∘ center l ∘ U := by
      filter_upwards [htr, hstart] with q hq hp
      have hflow := hq q.1 hp.1
      rw [zero_div, show r / a ^ 2 = t by exact mul_div_cancel_right₀ _ (pow_ne_zero _ ha.ne')] at hflow
      change flow η (d / a) v ζa 0 t (F q.1) q = F (U q) at hflow
      rw [hflow]
      ext x
      change U q (a • x) - cellMean L (fun y => U q (a • y)) = U q (a • x) - cellMean l (U q)
      rw [mean_scale ha hL hLt]
    change (μ.prod P).map (fun q : Height × Ω => center L (flow η (d / a) v ζa 0 t (F q.1) q)) = _
    rw [Measure.map_congr hEq, ← Measure.map_map hF ((measurable_center hl hlt).comp hU),
      hlaw, hmap]

end KPZ.Foundations
