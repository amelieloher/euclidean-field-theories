module

public import KPZ.Proofs.Weak.TwoPoints.Limit.Cell
public import KPZ.Proofs.Weak.TwoPoints.Limit.Split
import KPZ.Proofs.Sec06.Contraction.Heat
import KPZ.Proofs.Foundations.Maps.Torus
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Real.Pi.Bounds
import KPZ.Proofs.Weak.TwoPoints.Limit.FourierBounds
import KPZ.Proofs.Sec08.Resolvent.HeatKernel

/-!
# Paper 1, Remark 6.7: the part of `σ` away from `1`, by dominated convergence

For `0 < δ ≤ 1` and `σ ≥ 1 + δ`, `|K_{d,l}(σ; y, z)| ≤ 42 δ⁻² (1+|y|²)(1+|z|²) σ⁻²` uniformly in
`0 < d ≤ 1` and `l`, and so is the integrand of `(e.ex.a)` (its pointwise limit). Dominated
convergence in `σ`, then in `(y, z)` (with `1_{cell} p^l_1(y)(1+|y|²) ≤ 216 e^{-|y|²/8}`), gives
`∫∫ 1_{cell²} p^l_1 p^l_1 (∫_{σ>1+δ} K_{d,l}) g → ∫∫ p_1 p_1 (∫_{σ>1+δ} integrand) g`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace KPZ.Weak.TwoPoints.LimitAux

variable (η : Mollifier)

/-- **The smoothed kernel far from `σ = 1`.** -/
theorem abs_torusK_le_far {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) {l : ℝ≥0∞} (hl : 0 < l)
    (hlt : l < ⊤) {δ σ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hσ : 1 + δ ≤ σ) (y z : Plane) :
    |torusK η d l σ y z| ≤ 42 / δ ^ 2 * weight y z * (σ ^ 2)⁻¹ := by
  have hσ0 : 0 < σ := by linarith
  refine abs_integral_rho_mul_le η hd fun w hw => ?_
  refine (abs_torusBracket_le_far hl hlt hδ hδ1 hσ y z (by linarith)).trans (le_of_eq ?_)
  field_simp

/-- The filter `d → 0⁺`, `l → ∞`, eventually in the range `0 < d ≤ 1 ≤ l`. -/
theorem eventually_range :
    ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ atTop, 0 < p.1 ∧ p.1 ≤ 1 ∧ 1 ≤ p.2 := by
  have h1 : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d ∧ d ≤ 1 :=
    (eventually_mem_nhdsWithin).and (nhdsWithin_le_nhds (ge_mem_nhds one_pos))
  filter_upwards [h1.prod_mk (eventually_ge_atTop 1)] with p hp
  exact ⟨hp.1.1, hp.1.2, hp.2⟩

theorem ofReal_range {a : ℝ} (ha : 1 ≤ a) :
    0 < ENNReal.ofReal a ∧ ENNReal.ofReal a < ⊤ ∧ 1 ≤ ENNReal.ofReal a :=
  ⟨ENNReal.ofReal_pos.2 (by linarith), ENNReal.ofReal_lt_top, ENNReal.one_le_ofReal.2 ha⟩

include η in
/-- **The integrand of `(e.ex.a)` far from `σ = 1`** (the limit of the torus bound; any mollifier
`η` serves). -/
theorem abs_integrand_le_far' {δ σ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hσ : 1 + δ ≤ σ)
    (y z : Plane) : |integrand (y, z) σ| ≤ 42 / δ ^ 2 * weight y z * (σ ^ 2)⁻¹ := by
  have h := (tendsto_torusK η (by linarith : 1 < σ) y z).abs
  refine le_of_tendsto h ?_
  filter_upwards [eventually_range] with p hp
  obtain ⟨hl, hlt, -⟩ := ofReal_range hp.2.2
  exact abs_torusK_le_far η hp.1 hp.2.1 hl hlt hδ hδ1 hσ y z

/-- Dominated convergence in `σ`: `∫_{σ>1+δ} K_{d,l}(σ; y, z) → ∫_{σ>1+δ} integrand`. -/
theorem tendsto_far_kernel {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (y z : Plane) :
    Tendsto (fun p : ℝ × ℝ => ∫ σ in Ioi (1 + δ), torusK η p.1 (ENNReal.ofReal p.2) σ y z)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (∫ σ in Ioi (1 + δ), integrand (y, z) σ)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun σ => 42 / δ ^ 2 * weight y z * (σ ^ 2)⁻¹) ?_ ?_
    ((integrableOn_inv_sq (by linarith)).const_mul _) ?_
  · exact Eventually.of_forall fun p =>
      ((stronglyMeasurable_torusK η p.1 (ENNReal.ofReal p.2)).comp_measurable
        (g := fun σ : ℝ => ((y, z), σ)) (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · filter_upwards [eventually_range] with p hp
    obtain ⟨hl, hlt, -⟩ := ofReal_range hp.2.2
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun σ hσ => ?_
    rw [Real.norm_eq_abs]
    exact abs_torusK_le_far η hp.1 hp.2.1 hl hlt hδ hδ1 (le_of_lt hσ) y z
  · exact ae_restrict_of_forall_mem measurableSet_Ioi fun σ hσ =>
      tendsto_torusK η (by linarith [mem_Ioi.1 hσ]) y z

/-- The indicator of the cell times the periodised heat kernel at time one. -/
noncomputable def cellHeat (l : ℝ≥0∞) (y : Plane) : ℝ :=
  (cell l).indicator (periodize l (heatKernel 1)) y

theorem cellHeat_nonneg (l : ℝ≥0∞) (y : Plane) : 0 ≤ cellHeat l y := by
  unfold cellHeat
  by_cases hy : y ∈ cell l
  · rw [indicator_of_mem hy]
    exact periodize_heat_nonneg l zero_le_one y
  · rw [indicator_of_notMem hy]

theorem measurable_cellHeat (l : ℝ≥0∞) : Measurable (cellHeat l) :=
  (Contraction.periodicHeat_measurable l 1).indicator (Maps.measurableSet_cell l)

/-- `1_{cell} p^l_1(y)(1 + |y|²) ≤ 216 e^{-|y|²/8}`. -/
theorem cellHeat_mul_le {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) (y : Plane) :
    cellHeat l y * (1 + ‖y‖ ^ 2) ≤ 216 * Real.exp (-(1 / 8) * ‖y‖ ^ 2) := by
  unfold cellHeat
  by_cases hy : y ∈ cell l
  · rw [indicator_of_mem hy]
    exact periodize_heat_one_mul_le_cell hl hlt hy
  · rw [indicator_of_notMem hy, zero_mul]
    positivity

/-- `p_1(y)(1 + |y|²) ≤ 216 e^{-|y|²/8}`. -/
theorem heat_one_mul_le (y : Plane) :
    heatKernel 1 y * (1 + ‖y‖ ^ 2) ≤ 216 * Real.exp (-(1 / 8) * ‖y‖ ^ 2) := by
  have hp : heatKernel 1 y ≤ 24 * Real.exp (-‖y‖ ^ 2 / 4) := by
    unfold heatKernel
    have hπ := Real.pi_gt_three
    have e1 : (2 * Real.pi * 1)⁻¹ ≤ 24 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith
    have e2 : Real.exp (-‖y‖ ^ 2 / (2 * 1)) ≤ Real.exp (-‖y‖ ^ 2 / 4) := by
      rw [Real.exp_le_exp]
      have := sq_nonneg ‖y‖
      linarith
    exact mul_le_mul e1 e2 (Real.exp_pos _).le (by norm_num)
  have hu := mul_exp_neg_le (s := 1 / 8) (u := ‖y‖ ^ 2) (by norm_num)
  have he : Real.exp (-‖y‖ ^ 2 / 4) = Real.exp (-(1 / 8) * ‖y‖ ^ 2) *
      Real.exp (-(1 / 8 * ‖y‖ ^ 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hE1 : Real.exp (-(1 / 8 * ‖y‖ ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have := sq_nonneg ‖y‖
    linarith)
  have hq0 : 0 ≤ heatKernel 1 y := resolvent_heatKernel_nonneg zero_le_one y
  calc heatKernel 1 y * (1 + ‖y‖ ^ 2)
      ≤ 24 * Real.exp (-‖y‖ ^ 2 / 4) * (1 + ‖y‖ ^ 2) := by gcongr
    _ = 24 * Real.exp (-(1 / 8) * ‖y‖ ^ 2) * (Real.exp (-(1 / 8 * ‖y‖ ^ 2)) +
        ‖y‖ ^ 2 * Real.exp (-(1 / 8 * ‖y‖ ^ 2))) := by rw [he]; ring
    _ ≤ 24 * Real.exp (-(1 / 8) * ‖y‖ ^ 2) * (1 + (1 / 8)⁻¹) := by gcongr
    _ = _ := by norm_num; ring

/-- The Gaussian dominating function on `(ℝ²)²`. -/
theorem integrable_gauss_prod :
    Integrable (fun p : Plane × Plane => Real.exp (-(1 / 8) * ‖p.1‖ ^ 2) *
      Real.exp (-(1 / 8) * ‖p.2‖ ^ 2)) := by
  have hg := Foundations.HeightHeat.integrable_gaussian (b := 1 / 8) (by norm_num)
  exact hg.mul_prod hg

/-- **Dominated convergence in `(y, z)`** for the part `σ > 1 + δ`. -/
theorem tendsto_far {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {g : Plane × Plane → ℝ}
    (hg : Measurable g) {M : ℝ} (hM : ∀ p, |g p| ≤ M) :
    Tendsto (fun x : ℝ × ℝ => ∫ p : Plane × Plane,
        cellHeat (ENNReal.ofReal x.2) p.1 * cellHeat (ENNReal.ofReal x.2) p.2 *
          (∫ σ in Ioi (1 + δ), torusK η x.1 (ENNReal.ofReal x.2) σ p.1 p.2) * g p)
      (𝓝[>] 0 ×ˢ atTop)
      (𝓝 (∫ p : Plane × Plane, heatKernel 1 p.1 * heatKernel 1 p.2 *
          (∫ σ in Ioi (1 + δ), integrand p σ) * g p)) := by
  set B := ∫ σ in Ioi (1 + δ), (σ ^ 2)⁻¹
  have hB0 : 0 ≤ B := setIntegral_nonneg measurableSet_Ioi fun σ _ => by positivity
  have hint := integrableOn_inv_sq (c := 1 + δ) (by linarith)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun p => 42 / δ ^ 2 * B * M * 216 ^ 2 *
      (Real.exp (-(1 / 8) * ‖p.1‖ ^ 2) * Real.exp (-(1 / 8) * ‖p.2‖ ^ 2))) ?_ ?_
    (integrable_gauss_prod.const_mul _) ?_
  · refine Eventually.of_forall fun x => ?_
    have hA : StronglyMeasurable (fun p : Plane × Plane =>
        ∫ σ in Ioi (1 + δ), torusK η x.1 (ENNReal.ofReal x.2) σ p.1 p.2) :=
      (stronglyMeasurable_torusK η x.1 (ENNReal.ofReal x.2)).integral_prod_right'
    exact ((((measurable_cellHeat _).comp measurable_fst).mul
      ((measurable_cellHeat _).comp measurable_snd)).stronglyMeasurable.mul hA |>.mul
      hg.stronglyMeasurable).aestronglyMeasurable
  · filter_upwards [eventually_range] with x hx
    obtain ⟨hl, hlt, hl1⟩ := ofReal_range hx.2.2
    refine ae_of_all _ fun p => ?_
    set L := ENNReal.ofReal x.2
    have hA : |∫ σ in Ioi (1 + δ), torusK η x.1 L σ p.1 p.2| ≤
        42 / δ ^ 2 * weight p.1 p.2 * B := by
      rw [← Real.norm_eq_abs, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (hint.const_mul _)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun σ hσ => ?_)
      rw [Real.norm_eq_abs]
      exact abs_torusK_le_far η hx.1 hx.2.1 hl hlt hδ hδ1 (le_of_lt hσ) p.1 p.2
    have c1 := cellHeat_mul_le hl1 hlt p.1
    have c2 := cellHeat_mul_le hl1 hlt p.2
    have h0 := cellHeat_nonneg L p.1
    have h0' := cellHeat_nonneg L p.2
    have hg' := hM p
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg h0']
    have hK : 0 ≤ 42 / δ ^ 2 * B := by positivity
    calc cellHeat L p.1 * cellHeat L p.2 * |∫ σ in Ioi (1 + δ), torusK η x.1 L σ p.1 p.2| *
          |g p|
        ≤ cellHeat L p.1 * cellHeat L p.2 * (42 / δ ^ 2 * weight p.1 p.2 * B) * M :=
          mul_le_mul (mul_le_mul_of_nonneg_left hA (mul_nonneg h0 h0')) hg' (abs_nonneg _)
            (mul_nonneg (mul_nonneg h0 h0') (by have := weight_pos p.1 p.2; positivity))
      _ = 42 / δ ^ 2 * B * M * ((cellHeat L p.1 * (1 + ‖p.1‖ ^ 2)) *
          (cellHeat L p.2 * (1 + ‖p.2‖ ^ 2))) := by unfold weight; ring
      _ ≤ 42 / δ ^ 2 * B * M * ((216 * Real.exp (-(1 / 8) * ‖p.1‖ ^ 2)) *
          (216 * Real.exp (-(1 / 8) * ‖p.2‖ ^ 2))) := by
          gcongr
      _ = _ := by ring
  · refine ae_of_all _ fun p => ?_
    have t1 := (tendsto_indicator_periodize_heat p.1).comp
      (tendsto_snd (f := 𝓝[>] (0 : ℝ)) (g := atTop))
    have t2 := (tendsto_indicator_periodize_heat p.2).comp
      (tendsto_snd (f := 𝓝[>] (0 : ℝ)) (g := atTop))
    have t3 := tendsto_far_kernel η hδ hδ1 p.1 p.2
    exact ((t1.mul t2).mul t3).mul tendsto_const_nhds

end KPZ.Weak.TwoPoints.LimitAux
