module

public import SigmaModel.Proofs.Field.Paths.TestApproximation
public import SigmaModel.Proofs.Field.Paths.StepPaths

/-! Weak convergence of dyadic averages of an integrable field (L8297).
The cell distance estimate uses the same normalized square measure as
`SigmaModel/Proofs/Field/Paths/TestApproximation.lean` in this repository.
The finite step pairing adapts `SigmaModel/Proofs/Field/Paths/CutoffPairing.lean`.
-/

public section

open MeasureTheory Filter Set
open scoped SchwartzMap ENNReal NNReal Topology

namespace SigmaModel.FieldSobolev

open Bg Bg.DyadicNegativeSobolev Bg.PeriodicFourier FieldPaths

private theorem testAverage_norm_le {a : E2} {L : ℝ} (hL : 0 < L)
    (g : 𝓢(E2, ℂ)) {l : ℕ} (i : CellIndex l) :
    ‖testAverage a L l g i‖ ≤ SchwartzMap.seminorm ℝ 0 0 g := by
  let μ := fourierSquareMeasure (cellCorner a L l i) (cellSide L l)
  let : IsProbabilityMeasure μ := squareMeasure_probability _ _ (cellSide_pos hL l)
  have he : testAverage a L l g i = ∫ x, g x ∂μ := by
    rw [cellAverage_integral a hL]
    dsimp only [μ]
    rw [fourierSquareMeasure, ← cell_eq_square, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity)]
  rw [he]
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const (μ := μ)
    (ae_of_all _ fun x => SchwartzMap.norm_le_seminorm ℝ g x)

private theorem testAverage_error {a x : E2} {L : ℝ} (hL : 0 < L)
    (g : 𝓢(E2, ℂ)) {K : ℝ≥0} (hg : LipschitzWith K g)
    {l : ℕ} {i : CellIndex l} (hx : x ∈ dyadicCell a L l i) :
    ‖testAverage a L l g i - g x‖ ≤ K * (2 * cellSide L l) := by
  let μ := fourierSquareMeasure (cellCorner a L l i) (cellSide L l)
  let : IsProbabilityMeasure μ := squareMeasure_probability _ _ (cellSide_pos hL l)
  have hmem : ∀ᵐ y ∂μ, y ∈ dyadicCell a L l i := by
    rw [cell_eq_square]
    exact Measure.ae_smul_measure (ae_restrict_mem (by
      simpa [fourierSquare] using cell_measurable (cellCorner a L l i) (cellSide L l)
        0 (fun _ => 0))) _
  have hb : ∀ᵐ y ∂μ, ‖g y - g x‖ ≤ K * (2 * cellSide L l) := by
    filter_upwards [hmem] with y hy
    rw [← dist_eq_norm]
    exact (hg.dist_le_mul y x).trans
      (mul_le_mul_of_nonneg_left (cell_dist_bound hL hy hx) K.coe_nonneg)
  have hi : Integrable (fun y => g y - g x) μ :=
    Integrable.of_bound (hg.continuous.sub continuous_const).aestronglyMeasurable _ hb
  have hgi : Integrable g μ := by
    exact (hi.add (integrable_const (g x))).congr (ae_of_all _ fun y =>
      sub_add_cancel (g y) (g x))
  have H := norm_integral_le_of_norm_le_const hb
  rw [integral_sub hgi (integrable_const _), integral_const, probReal_univ, one_smul,
    mul_one] at H
  have he : testAverage a L l g i = ∫ x, g x ∂μ := by
    rw [cellAverage_integral a hL]
    dsimp only [μ]
    rw [fourierSquareMeasure, ← cell_eq_square, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity)]
  rw [he]
  exact H

private theorem integral_test_step {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] {a : E2} {L : ℝ} {l : ℕ}
    (v : CellIndex l → V) (g : 𝓢(E2, ℂ)) :
    (∫ x, g x • spatialStep a L l v x) =
      ∑ i, (∫ x in dyadicCell a L l i, g x) • v i := by
  have hf (i : CellIndex l) : Integrable (fun x =>
      (dyadicCell a L l i).indicator (fun y => g y • v i) x) :=
    (g.integrable.smul_const _).indicator (cell_measurable a L l i)
  have he (x : E2) : g x • spatialStep a L l v x = ∑ i : CellIndex l,
      (dyadicCell a L l i).indicator (fun y => g y • v i) x := by
    rw [spatialStep, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by by_cases hi : x ∈ dyadicCell a L l i <;> simp [hi]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => hf i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator (cell_measurable a L l i), integral_smul_const]

private theorem integral_step_field {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] {a : E2} {L : ℝ} {l : ℕ}
    (w : CellIndex l → ℂ) {f : E2 → V} (hf : Integrable f) :
    (∫ x, spatialStep a L l w x • f x) =
      ∑ i, w i • ∫ x in dyadicCell a L l i, f x := by
  have hi (i : CellIndex l) : Integrable (fun x =>
      (dyadicCell a L l i).indicator (fun y => w i • f y) x) :=
    (hf.smul (w i)).indicator (cell_measurable a L l i)
  have he (x : E2) : spatialStep a L l w x • f x =
      ∑ i : CellIndex l, (dyadicCell a L l i).indicator (fun y => w i • f y) x := by
    rw [spatialStep, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => by by_cases hx : x ∈ dyadicCell a L l i <;> simp [hx]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator (cell_measurable a L l i), integral_smul]

/-- Testing against a Schwartz function commutes with the dyadic averaging in the limit. -/
theorem tendsto_cell_pairing {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] {a : E2} {L : ℝ} (hL : 0 < L)
    {f : E2 → V} (hf : Integrable f) (hs : ∀ x ∉ fourierSquare a L, f x = 0)
    (g : 𝓢(E2, ℂ)) :
    Tendsto (fun l : ℕ => ∫ x, g x • spatialStep a L l
      (fun i => (cellSide L l ^ 2)⁻¹ • ∫ y in dyadicCell a L l i, f y) x)
      atTop (𝓝 (∫ x, g x • f x)) := by
  let w (l : ℕ) := spatialStep a L l (testAverage a L l g)
  have he (l : ℕ) : (∫ x, g x • spatialStep a L l
      (fun i => (cellSide L l ^ 2)⁻¹ • ∫ y in dyadicCell a L l i, f y) x) =
      ∫ x, w l x • f x := by
    rw [integral_test_step, integral_step_field _ hf]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cellAverage_integral a hL]
    rw [smul_assoc, smul_comm ((cellSide L l ^ 2)⁻¹)]
  simp_rw [he]
  let K : ℝ≥0 := (SchwartzMap.seminorm ℝ 0 1 g).toNNReal
  have hK : (K : ℝ) = SchwartzMap.seminorm ℝ 0 1 g := Real.coe_toNNReal _ (apply_nonneg _ _)
  have hLip : LipschitzWith K g := by
    refine lipschitzWith_of_nnnorm_fderiv_le g.differentiable fun x => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm, hK]
    simpa only [norm_iteratedFDeriv_one] using SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ g 1 x
  refine tendsto_integral_of_dominated_convergence (fun x =>
    SchwartzMap.seminorm ℝ 0 0 g * ‖f x‖) ?_ (hf.norm.const_mul _) ?_ ?_
  · intro l
    have hw : Measurable (w l) := by
      unfold w spatialStep
      exact Finset.measurable_sum _ fun i _ =>
        measurable_const.indicator (cell_measurable a L l i)
    exact hw.aestronglyMeasurable.smul hf.1
  · intro l
    refine ae_of_all _ fun x => ?_
    rw [norm_smul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    by_cases hx : x ∈ fourierSquare a L
    · rw [← cell_iUnion a L hL l] at hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      dsimp only [w]
      rw [spatialStep_of_mem hL _ hi]
      exact testAverage_norm_le hL g i
    · simp [w, spatialStep_off_square hL _ hx]
  · refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ fourierSquare a L
    · apply Tendsto.smul ?_ tendsto_const_nhds
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hlim : Tendsto (fun l : ℕ => (K : ℝ) * (2 * cellSide L l)) atTop (𝓝 0) := by
        have h := (tendsto_const_nhds (x := (K : ℝ) * (2 * L))
          (f := (atTop : Filter ℕ))).div_atTop
            (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
        simpa [cellSide, mul_div_assoc, mul_assoc] using h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun _ => norm_nonneg _) (fun l => ?_)
      rw [← cell_iUnion a L hL l] at hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      dsimp only [w]
      rw [spatialStep_of_mem hL _ hi]
      exact testAverage_error hL g hLip hi
    · simp [hs x hx]

end SigmaModel.FieldSobolev


