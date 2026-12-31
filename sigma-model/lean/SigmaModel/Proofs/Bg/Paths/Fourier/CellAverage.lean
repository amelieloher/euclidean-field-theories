module

public import SigmaModel.Proofs.Bg.Paths.Fourier.Cells
public import Mathlib.Analysis.Convex.Integral

/-! # DyadicNegativeSobolev
Control the error of cell averaging by small translations in L8289–L8293. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.Bg.DyadicNegativeSobolev

open PeriodicFourier

noncomputable def shiftCorner (d : ℝ) : Amb 2 := WithLp.toLp 2 fun _ => -d

noncomputable def shiftMeasure (d : ℝ) : Measure (Amb 2) :=
  fourierSquareMeasure (shiftCorner d) (2 * d)

theorem shiftSquare_mem (d : ℝ) (h : Amb 2) :
    h ∈ fourierSquare (shiftCorner d) (2 * d) ↔ ∀ j, -d ≤ h j ∧ h j < d := by
  rw [square_eq_box]
  change (∀ j, -d ≤ h j ∧ h j < -d + 2 * d) ↔ _
  constructor <;> intro hh j <;> exact ⟨(hh j).1, by linarith [(hh j).2]⟩

private theorem translateCell_le {a : Amb 2} {L : ℝ} (hL : 0 < L) {l : ℕ} {i : CellIndex l}
    {x : Amb 2} (hx : x ∈ dyadicCell a L l i) :
    Measure.map (fun y => y - x) (fourierSquareMeasure (cellCorner a L l i) (cellSide L l))
      ≤ (4 : ℝ≥0∞) • shiftMeasure (cellSide L l) := by
  let d := cellSide L l
  let b := cellCorner a L l i
  let e := MeasurableEquiv.addRight (-x)
  have he (y : Amb 2) : e y = y - x := by rfl
  have hd : 0 < d := cellSide_pos hL l
  have hmap : Measure.map e volume = volume :=
    (measurePreserving_add_right volume (-x)).map_eq
  have hsub : e '' fourierSquare b d ⊆ fourierSquare (shiftCorner d) (2 * d) := by
    rw [cell_eq_square] at hx
    intro z hz
    obtain ⟨y, hy, rfl⟩ := hz
    rw [square_eq_box] at hx hy
    rw [shiftSquare_mem, he]
    intro j
    change -d ≤ y j - x j ∧ y j - x j < d
    exact ⟨by linarith [(hx j).2, (hy j).1], by linarith [(hy j).2, (hx j).1]⟩
  change Measure.map e (fourierSquareMeasure b d) ≤ _
  rw [fourierSquareMeasure, Measure.map_smul _ e.measurable.aemeasurable]
  have hre : e ⁻¹' (e '' fourierSquare b d) = fourierSquare b d :=
    e.injective.preimage_image _
  rw [← hre, ← e.restrict_map, hmap]
  have hc : (4 : ℝ≥0∞) * ENNReal.ofReal (((2 * d) ^ 2)⁻¹) =
      ENNReal.ofReal ((d ^ 2)⁻¹) := by
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    field_simp
    ring
  rw [shiftMeasure, fourierSquareMeasure, smul_smul, hc]
  refine Measure.le_iff.mpr fun S hS => ?_
  simp only [Measure.smul_apply, smul_eq_mul]
  gcongr

private theorem norm_integral_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {μ : Measure (Amb 2)} [IsProbabilityMeasure μ]
    {f : Amb 2 → E} (hf : Integrable f μ) (hf₂ : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    ‖∫ x, f x ∂μ‖ ^ 2 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm f) 2).trans
    ((convexOn_pow (𝕜 := ℝ) 2).map_integral_le (continuous_pow 2).continuousOn isClosed_Ici
      (Filter.Eventually.of_forall fun x => norm_nonneg (f x)) hf.norm hf₂)

noncomputable def cellAverage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Amb 2) (L : ℝ) (l : ℕ) (f : Amb 2 → E) (i : CellIndex l) : E :=
  ∫ y, f y ∂fourierSquareMeasure (cellCorner a L l i) (cellSide L l)

theorem cellAverage_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Amb 2 → E} (hf : Continuous f) {B : ℝ} (hb : ∀ x, ‖f x‖ ≤ B)
    {a : Amb 2} {L : ℝ} (hL : 0 < L) {l : ℕ} {i : CellIndex l}
    {x : Amb 2} (hx : x ∈ dyadicCell a L l i) :
    ‖f x - cellAverage a L l f i‖ ^ 2 ≤
      4 * ∫ h, ‖f (x + h) - f x‖ ^ 2 ∂shiftMeasure (cellSide L l) := by
  let d := cellSide L l
  let ν := fourierSquareMeasure (cellCorner a L l i) d
  let η := shiftMeasure d
  have hd := cellSide_pos hL l
  let : IsProbabilityMeasure ν := squareMeasure_probability _ d hd
  let : IsProbabilityMeasure η := squareMeasure_probability _ (2 * d) (by positivity)
  have hfν : Integrable f ν :=
    Integrable.of_bound hf.aestronglyMeasurable B (Filter.Eventually.of_forall hb)
  have hin (y : Amb 2) : ‖f y - f x‖ ≤ 2 * B := by
    linarith [norm_sub_le (f y) (f x), hb x, hb y]
  have hdiff (y : Amb 2) : ‖‖f y - f x‖ ^ 2‖ ≤ (2 * B) ^ 2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hin y) 2
  have hi : Integrable (fun y => ‖f y - f x‖ ^ 2) ν :=
    Integrable.of_bound ((hf.sub continuous_const).norm.pow 2).aestronglyMeasurable _
      (Filter.Eventually.of_forall hdiff)
  let F (h : Amb 2) := ‖f (x + h) - f x‖ ^ 2
  have hF : Continuous F := ((hf.comp (continuous_const.add continuous_id)).sub
    continuous_const).norm.pow 2
  have hFη : Integrable F η :=
    Integrable.of_bound hF.aestronglyMeasurable _ (Filter.Eventually.of_forall fun h =>
      hdiff (x + h))
  have hmeas : Measurable (fun y : Amb 2 => y - x) := by fun_prop
  have he : (∫ h, F h ∂Measure.map (fun y => y - x) ν) = ∫ y, ‖f y - f x‖ ^ 2 ∂ν := by
    rw [integral_map hmeas.aemeasurable hF.aestronglyMeasurable]
    simp [F]
  have hfi : Integrable (fun y => f y - f x) ν := hfν.sub (integrable_const (f x))
  have hj := norm_integral_sq_le hfi hi
  rw [integral_sub hfν (integrable_const (f x)), integral_const, probReal_univ, one_smul,
    norm_sub_rev] at hj
  have hbη : Integrable F ((4 : ℝ≥0∞) • η) :=
    hFη.smul_measure (by norm_num)
  calc
    _ ≤ ∫ y, ‖f y - f x‖ ^ 2 ∂ν := hj
    _ = ∫ h, F h ∂Measure.map (fun y => y - x) ν := he.symm
    _ ≤ ∫ h, F h ∂((4 : ℝ≥0∞) • η) :=
      integral_mono_measure (translateCell_le hL hx)
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) hbη
    _ = _ := by rw [integral_smul_measure]; norm_num [F, η, d]

@[expose] noncomputable def cellStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Amb 2) (L : ℝ) (l : ℕ) (f : Amb 2 → E) (x : Amb 2) : E :=
  ∑ i : CellIndex l, (dyadicCell a L l i).indicator (fun _ => cellAverage a L l f i) x

theorem cellStep_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : Amb 2} {L : ℝ} (hL : 0 < L) {l : ℕ} (f : Amb 2 → E) {x : Amb 2}
    {i : CellIndex l} (hx : x ∈ dyadicCell a L l i) :
    cellStep a L l f x = cellAverage a L l f i := by
  classical
  unfold cellStep
  rw [Finset.sum_eq_single i]
  · exact Set.indicator_of_mem hx _
  · intro j _ hij
    exact Set.indicator_of_notMem
      (fun hj => Set.disjoint_left.mp (cell_disjoint a L hL l hij) hj hx) _
  · simp

theorem cellStep_memLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Amb 2) (L : ℝ) (hL : 0 < L) (l : ℕ) (f : Amb 2 → E) :
    MemLp (cellStep a L l f) 2 (fourierSquareMeasure a L) := by
  let := squareMeasure_probability a L hL
  unfold cellStep
  exact memLp_finsetSum Finset.univ fun i _ =>
    (memLp_const (μ := fourierSquareMeasure a L) (cellAverage a L l f i)).indicator
      (cell_measurable a L l i)

theorem cellStep_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Amb 2 → E} (hf : Continuous f) {B : ℝ} (hb : ∀ x, ‖f x‖ ≤ B)
    (a : Amb 2) (L : ℝ) (hL : 0 < L) (l : ℕ) (D : ℝ)
    (hD : ∀ h ∈ fourierSquare (shiftCorner (cellSide L l)) (2 * cellSide L l),
      (∫ x, ‖f (x + h) - f x‖ ^ 2 ∂fourierSquareMeasure a L) ≤ D) :
    (∫ x, ‖f x - cellStep a L l f x‖ ^ 2 ∂fourierSquareMeasure a L) ≤ 4 * D := by
  let d := cellSide L l
  let ν := shiftMeasure d
  let μ := fourierSquareMeasure a L
  let : IsProbabilityMeasure ν :=
    squareMeasure_probability _ _ (mul_pos (by norm_num) (cellSide_pos hL l))
  let : IsProbabilityMeasure μ := squareMeasure_probability a L hL
  let F (p : Amb 2 × Amb 2) := ‖f (p.1 + p.2) - f p.1‖ ^ 2
  have hF : Continuous F :=
    ((hf.comp (continuous_fst.add continuous_snd)).sub (hf.comp continuous_fst)).norm.pow 2
  have hFin : Integrable F (μ.prod ν) := by
    refine Integrable.of_bound hF.aestronglyMeasurable ((2 * B) ^ 2) ?_
    exact Filter.Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (by linarith [norm_sub_le (f (p.1 + p.2)) (f p.1), hb (p.1 + p.2), hb p.1]) 2
  have hsupport : ∀ᵐ x ∂μ, x ∈ fourierSquare a L :=
    Measure.ae_smul_measure (ae_restrict_mem (by
      simpa [fourierSquare] using cell_measurable a L 0 (fun _ => 0))) _
  have hpoint : ∀ᵐ x ∂μ, ‖f x - cellStep a L l f x‖ ^ 2 ≤ 4 * ∫ h, F (x, h) ∂ν := by
    filter_upwards [hsupport] with x hx
    rw [← cell_iUnion a L hL l] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    rw [cellStep_apply hL f hi]
    exact cellAverage_error hf hb hL hi
  have hm : MemLp (fun x => f x - cellStep a L l f x) 2 μ :=
    (MemLp.of_bound hf.aestronglyMeasurable B (Filter.Eventually.of_forall hb)).sub
      (cellStep_memLp a L hL l f)
  have hshift : ∀ᵐ h ∂ν, h ∈ fourierSquare (shiftCorner d) (2 * d) := by
    refine Measure.ae_smul_measure (ae_restrict_mem ?_) _
    simpa [fourierSquare] using cell_measurable (shiftCorner d) (2 * d) 0 (fun _ => 0)
  calc
    _ ≤ ∫ x, 4 * (∫ h, F (x, h) ∂ν) ∂μ :=
      integral_mono_ae (hm.integrable_norm_pow (p := 2) (by decide))
        (hFin.integral_prod_left.const_mul 4) hpoint
    _ = 4 * ∫ h, (∫ x, F (x, h) ∂μ) ∂ν := by
      rw [integral_const_mul, integral_integral_swap hFin]
    _ ≤ 4 * D := by
      gcongr
      have hle : ∀ᵐ h ∂ν, (∫ x, F (x, h) ∂μ) ≤ D := hshift.mono fun h hh => hD h hh
      simpa only [integral_const, probReal_univ, one_smul] using
        integral_mono_ae hFin.integral_prod_right (integrable_const D) hle

end SigmaModel.Bg.DyadicNegativeSobolev
