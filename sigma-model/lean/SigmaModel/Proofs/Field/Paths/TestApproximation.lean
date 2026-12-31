module

public import SigmaModel.Proofs.Field.Paths.SpatialSteps
public import SigmaModel.Proofs.Field.Paths.CellTests
public import SigmaModel.Proofs.Field.Paths.CutoffGeometry
import Mathlib.Analysis.Calculus.MeanValue

/-! Approximation of a smooth test by cell averages (L8297). -/

public section

open MeasureTheory Filter Set
open scoped SchwartzMap ENNReal NNReal Topology

namespace SigmaModel.FieldPaths

open Bg Bg.DyadicNegativeSobolev Bg.PeriodicFourier

noncomputable def testAverage {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : E2) (L : ℝ) (l : ℕ) (g : E2 → V) (i : CellIndex l) : V :=
  ∫ x, g x ∂fourierSquareMeasure (WithLp.toLp 2 (fun j => a j + cellSide L l * (i j : ℕ)))
    (cellSide L l)

theorem cellAverage_integral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : E2) {L : ℝ} (_hL : 0 < L) (l : ℕ) (g : E2 → V) (i : CellIndex l) :
    testAverage a L l g i = (cellSide L l ^ 2)⁻¹ • ∫ x in dyadicCell a L l i, g x := by
  have he : dyadicCell a L l i = fourierSquare
      (WithLp.toLp 2 (fun j => a j + cellSide L l * (i j : ℕ))) (cellSide L l) := by
    ext x
    rw [mem_cell_iff, square_eq_box]
    rfl
  rw [testAverage, fourierSquareMeasure, ← he, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)]

private theorem cellAverage_dist_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {g : E2 → V} {K : ℝ≥0} (hg : LipschitzWith K g)
    {a : E2} {L : ℝ} (hL : 0 < L) {l : ℕ} {i : CellIndex l} {x : E2}
    (hx : x ∈ dyadicCell a L l i) :
    ‖testAverage a L l g i - g x‖ ≤ K * (2 * cellSide L l) := by
  let c := (WithLp.toLp 2 (fun j => a j + cellSide L l * (i j : ℕ)) : E2)
  let μ := fourierSquareMeasure c (cellSide L l)
  let : IsProbabilityMeasure μ := squareMeasure_probability c (cellSide L l) (cellSide_pos hL l)
  have he : dyadicCell a L l i = fourierSquare c (cellSide L l) := by
    ext x; rw [mem_cell_iff, square_eq_box]; rfl
  have hmem : ∀ᵐ y ∂μ, y ∈ dyadicCell a L l i := by
    rw [he]
    exact Measure.ae_smul_measure (ae_restrict_mem (by
      simpa [fourierSquare] using cell_measurable c (cellSide L l) 0 (fun _ => 0))) _
  have hb : ∀ᵐ y ∂μ, ‖g y - g x‖ ≤ K * (2 * cellSide L l) := by
    filter_upwards [hmem] with y hy
    rw [← dist_eq_norm]
    exact (hg.dist_le_mul y x).trans
      (mul_le_mul_of_nonneg_left (cell_dist_bound hL hy hx) K.coe_nonneg)
  have hi : Integrable (fun y => g y - g x) μ :=
    Integrable.of_bound (hg.continuous.sub continuous_const).aestronglyMeasurable _ hb
  have hgi : Integrable g μ := by
    exact (hi.add (integrable_const (g x))).congr (Filter.Eventually.of_forall fun y =>
      sub_add_cancel (g y) (g x))
  have H := norm_integral_le_of_norm_le_const hb
  rw [integral_sub hgi (integrable_const _), integral_const, probReal_univ, one_smul,
    mul_one] at H
  exact H

@[expose] noncomputable def averagedTest (a : E2) (L : ℝ) (l : ℕ) (χ g : E2 → ℝ) : E2 → ℝ :=
  fun x => spatialStep a L l (testAverage a L l g) x * χ x

theorem averagedTest_eq_sum (a : E2) (L : ℝ) (l : ℕ) (χ g : E2 → ℝ) (hL : 0 < L) :
    averagedTest a L l χ g =
      ∑ i : CellIndex l, (∫ x in dyadicCell a L l i, g x) • cellTest a L χ l i := by
  funext x
  rw [Finset.sum_apply]
  by_cases hx : x ∈ fourierSquare a L
  · rw [← cell_iUnion a L hL l] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    classical
    rw [Finset.sum_eq_single i]
    · rw [averagedTest, spatialStep_of_mem hL _ hi, cellAverage_integral a hL]
      simp only [Pi.smul_apply, smul_eq_mul, cellTest, indicator_of_mem hi]
      ring
    · intro j _ hj
      have hn : x ∉ dyadicCell a L l j :=
        fun hj' => disjoint_left.mp (cell_disjoint a L hL l hj) hj' hi
      simp [cellTest, hn]
    · simp
  · rw [averagedTest, spatialStep_off_square hL _ hx, zero_mul]
    symm
    exact Finset.sum_eq_zero fun i _ => by
      have hi : x ∉ dyadicCell a L l i := fun hi => hx (cell_subset hL i hi)
      simp [cellTest, hi]

theorem averagedTest_uniform {a : E2} {L : ℝ} (hL : 0 < L) {χ g : E2 → ℝ}
    {K : ℝ≥0} (hg : LipschitzWith K g) (hχ : ∀ x, ‖χ x‖ ≤ 1)
    (hs : ∀ x ∉ fourierSquare a L, χ x = 0) (l : ℕ) (x : E2) :
    ‖averagedTest a L l χ g x - g x * χ x‖ ≤ K * (2 * cellSide L l) := by
  by_cases hx : x ∈ fourierSquare a L
  · rw [← cell_iUnion a L hL l] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    rw [averagedTest, spatialStep_of_mem hL _ hi, ← sub_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_left (hχ x) (norm_nonneg _)).trans
      (by rw [mul_one]; exact cellAverage_dist_le hg hL hi)
  · simp [averagedTest, hs x hx]
    exact mul_nonneg K.coe_nonneg (mul_nonneg (by norm_num) (cellSide_pos hL l).le)

theorem schwartz_lipschitz_real_imag (g : 𝓢(E2, ℂ)) :
    ∃ K : ℝ≥0, LipschitzWith K (fun x => (g x).re) ∧ LipschitzWith K (fun x => (g x).im) := by
  let K : ℝ≥0 := (SchwartzMap.seminorm ℝ 0 1 g).toNNReal
  have hK : (K : ℝ) = SchwartzMap.seminorm ℝ 0 1 g := Real.coe_toNNReal _ (apply_nonneg _ _)
  have hL : LipschitzWith K g := by
    refine lipschitzWith_of_nnnorm_fderiv_le g.differentiable fun x => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm, hK]
    simpa only [norm_iteratedFDeriv_one] using SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ g 1 x
  refine ⟨K, LipschitzWith.of_dist_le_mul fun x y => ?_,
    LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  · rw [Real.dist_eq, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (by rw [← dist_eq_norm]; exact hL.dist_le_mul x y)
  · rw [Real.dist_eq, ← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (by rw [← dist_eq_norm]; exact hL.dist_le_mul x y)

end SigmaModel.FieldPaths
