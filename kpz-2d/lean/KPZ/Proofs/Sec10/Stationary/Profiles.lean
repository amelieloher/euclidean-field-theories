module

public import KPZ.Defs.Heights
public import KPZ.Defs.Growth
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
public import KPZ.Proofs.Sec05.Energy.Translation
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Mixing
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import KPZ.Proofs.Common.HeightMoments
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-! Weighted and unweighted suprema of the stationary height increments,
including their measurability on periodic samples. -/

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace KPZ.StationaryProof

open Foundations

/-- Supremum of smoothed increments over a family of points with positive weights. -/
@[expose] public def heightSup {ι : Type} (x : ι → Plane) (w : ι → ℝ) (y : Plane)
    (h : Height) : ℝ≥0∞ :=
  ⨆ i : ι, ENNReal.ofReal (|smoothedHeight 1 h (x i) - smoothedHeight 1 h y| / w i)

/-- The weight of Proposition 10.4 at centre `y`. -/
@[expose] public def heightWeight (r : ℝ) (y x : Plane) : ℝ :=
  (1 + ‖x - y‖ / r) ^ (9 / 10 : ℝ)

public theorem heightWeight_one_le {r : ℝ} (hr : 0 < r) (y x : Plane) :
    1 ≤ heightWeight r y x := Real.one_le_rpow (by linarith only [div_nonneg (norm_nonneg (x - y)) hr.le]) (by norm_num)

public theorem continuous_heightWeight (r : ℝ) (y : Plane) :
    Continuous (heightWeight r y) := by
  unfold heightWeight
  exact (Real.continuous_rpow_const (by norm_num)).comp
    (continuous_const.add ((continuous_id.sub continuous_const).norm.div_const r))

private theorem iSup_dense_ennreal {ι : Type} [TopologicalSpace ι] {s : Set ι} (hs : Dense s)
    {f : ι → ℝ≥0∞} (hf : Continuous f) : (⨆ i : s, f i) = ⨆ i : ι, f i := by
  refine le_antisymm (iSup_le fun (i : s) => le_iSup f i.1) ?_
  apply iSup_le
  intro i
  have hc : IsClosed {j | f j ≤ ⨆ j : s, f j} := isClosed_le hf continuous_const
  have hsub : s ⊆ {j | f j ≤ ⨆ j : s, f j} := fun j hj =>
    le_iSup (fun k : s => f k) ⟨j, hj⟩
  exact hc.closure_subset_iff.2 hsub (hs i)

public theorem aemeasurable_heightSup {ι Ω : Type} [TopologicalSpace ι] [SeparableSpace ι]
    [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Height} (hH : Measurable H)
    {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) (hper : ∀ᵐ ω ∂P, IsPeriodic l (H ω))
    {x : ι → Plane} {w : ι → ℝ} (hx : Continuous x) (hw : Continuous w)
    (hw₀ : ∀ i, 0 < w i) (y : Plane) : AEMeasurable (heightSup x w y ∘ H) P := by
  obtain ⟨s, hs, hd⟩ := exists_countable_dense ι
  let : Countable s := hs.to_subtype
  let f (i : ι) (ω : Ω) : ℝ≥0∞ :=
    ENNReal.ofReal (|smoothedHeight 1 (H ω) (x i) - smoothedHeight 1 (H ω) y| / w i)
  have hm (i : s) : Measurable (f i) := by
    exact (continuous_abs.measurable.comp (((KPZ.measurable_smooth_at 1 (x i)).comp hH).sub
      ((KPZ.measurable_smooth_at 1 y).comp hH))).div_const (w i) |>.ennreal_ofReal
  refine (Measurable.iSup hm).aemeasurable.congr ?_
  filter_upwards [hper] with ω hω
  have hb := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := H ω) hω
  have hf := (smoothedHeightCalculus (H ω) hb 1 one_pos).2.1.continuous
  exact iSup_dense_ennreal hd (ENNReal.continuous_ofReal.comp
    ((((hf.comp hx).sub continuous_const).abs).div hw (fun i => (hw₀ i).ne')))

public theorem heightSup_point {ι : Type} {x : ι → Plane} {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (y : Plane) (h : Height) (hfin : heightSup x w y h ≠ ⊤) (i : ι) :
    |smoothedHeight 1 h (x i) - smoothedHeight 1 h y| ≤ (heightSup x w y h).toReal * w i := by
  apply (div_le_iff₀ (hw i)).1
  have he := ENNReal.toReal_mono hfin (le_iSup (fun j => ENNReal.ofReal
    (|smoothedHeight 1 h (x j) - smoothedHeight 1 h y| / w j)) i)
  rwa [ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) (hw i).le)] at he

/-- Centring a bounded height subtracts its cell mean from every smoothed value. -/
public theorem stationary_smooth_center {l : ℝ≥0∞} {h : Height} {C : ℝ}
    (hh : ∀ x, h x ≤ C) {s : ℝ} (hs : 0 < s) (x : Plane) :
    smoothedHeight s (center l h) x = smoothedHeight s h x - cellMean l h := by
  have hp := HeightHeat.average_pos hs h.continuous.measurable hh x
  simp only [smoothedHeight, center, ContinuousMap.sub_apply, ContinuousMap.const_apply,
    Real.exp_sub, ← mul_div_assoc, integral_div, Real.log_div hp.ne' (Real.exp_ne_zero _), Real.log_exp]

public theorem heightSup_center {ι : Type} (x : ι → Plane) (w : ι → ℝ)
    (y : Plane) {l : ℝ≥0∞} {h : Height} {C : ℝ} (hh : ∀ x, h x ≤ C) :
    heightSup x w y (center l h) = heightSup x w y h := by
  simp only [heightSup, stationary_smooth_center hh one_pos, sub_sub_sub_cancel_right]

/-- Heat smoothing commutes with the spatial translations of the stationary law. -/
public theorem stationary_smooth_translate (s : ℝ) (h : Height) (x y : Plane) :
    smoothedHeight s (Energy.translateHeight x h) y = smoothedHeight s h (x + y) := by
  unfold smoothedHeight
  rw [← integral_add_left_eq_self (fun z => heatKernel s ((x + y) - z) * Real.exp (h z)) x]
  simp only [add_sub_add_left_eq_sub, Energy.translateHeight_apply]

public theorem heightSup_translate {ι : Type} (x : ι → Plane) (w : ι → ℝ)
    (y a : Plane) (h : Height) :
    heightSup x w y (Energy.translateHeight a h) = heightSup (fun i => a + x i) w (a + y) h := by
  simp only [heightSup, stationary_smooth_translate]

end KPZ.StationaryProof
