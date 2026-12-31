module

public import SigmaModel.Statements.FieldLimit.PathRates
public import SigmaModel.Proofs.Field.Paths.CellTests
public import SigmaModel.Proofs.Bg.Lattice.Cell.CutoffVariation

/-! Cell test normalization for FieldSpinSobolevBound (L8280–L8282).
The norm estimate generalizes this repository's `SigmaModel/Proofs/Field/Paths/CellTests.lean`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.FieldSobolev

open Bg Bg.DyadicNegativeSobolev Bg.PeriodicFourier FieldPaths

theorem cell_test_norms {a : E2} {L b : ℝ} (hL : 0 < L) (hb : 0 ≤ b)
    {χ : E2 → ℝ} (hχ : Continuous χ) (hbound : ∀ x, |χ x| ≤ b)
    (l : ℕ) (i : CellIndex l) :
    eLpNorm (cellTest a L χ l i) 1 volume ≤ ENNReal.ofReal b ∧
    eLpNorm (cellTest a L χ l i) 2 volume ≤ ENNReal.ofReal (b / L * (2 : ℝ) ^ l) := by
  let d := cellSide L l
  have hd : 0 < d := cellSide_pos hL l
  have hm (p : ℝ≥0∞) (hp : p ≠ 0) (hp' : p ≠ ∞) :
      eLpNorm (cellTest a L χ l i) p volume ≤
        ENNReal.ofReal ((d ^ 2)⁻¹ * b) * ENNReal.ofReal (d ^ 2) ^ (1 / p.toReal) := by
    have hK : 0 ≤ (d ^ 2)⁻¹ * b := by positivity
    calc
      _ ≤ eLpNorm ((dyadicCell a L l i).indicator fun _ : E2 => (d ^ 2)⁻¹ * b) p volume := by
        apply eLpNorm_mono
          (((continuous_const.mul hχ).aestronglyMeasurable).indicator (cell_measurable a L l i))
        intro x
        change ‖cellTest a L χ l i x‖ ≤ ‖(dyadicCell a L l i).indicator
          (fun _ : E2 => (d ^ 2)⁻¹ * b) x‖
        by_cases hx : x ∈ dyadicCell a L l i
        · rw [cellTest, indicator_of_mem hx, indicator_of_mem hx, norm_mul,
            Real.norm_of_nonneg hK, Real.norm_of_nonneg (by positivity : 0 ≤ (d ^ 2)⁻¹),
            Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hbound x) (by positivity)
        · simp only [cellTest, indicator_of_notMem hx, le_refl]
      _ = _ := by
        rw [eLpNorm_indicator_const (cell_measurable a L l i).nullMeasurableSet hp hp',
          cell_volume a hL, ← ofReal_norm, Real.norm_of_nonneg hK]
  constructor
  · refine (hm 1 (by norm_num) (by norm_num)).trans_eq ?_
    simp only [ENNReal.toReal_one, div_one, ENNReal.rpow_one]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [hd.ne']
  · refine (hm 2 (by norm_num) (by norm_num)).trans_eq ?_
    simp only [ENNReal.toReal_ofNat]
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg d) (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← Real.sqrt_eq_rpow, Real.sqrt_sq hd.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [d, cellSide]
    field_simp

/-- The same normalization constant works at all dyadic levels. -/
theorem cell_bv {a : E2} {L A : ℝ} (hL : 0 < L) :
    ∃ D : ℝ, 1 ≤ D ∧
      ∀ (χ : E2 → ℝ) (b : ℝ), 0 ≤ b → ContDiff ℝ 1 χ →
      (∀ x, |χ x| ≤ b ∧ ‖fderiv ℝ χ x‖ ≤ b) →
      (∀ x, A < ‖x‖ → χ x = 0) →
      ∀ l (i : CellIndex l), ∃ V, IsFieldBV (cellTest a L χ l i) A V ∧
        fieldBVSize (cellTest a L χ l i) V ≤ ENNReal.ofReal (b * D * (2 : ℝ) ^ l) := by
  obtain ⟨C, hC, hvar⟩ := CellCutoffVariation.proof
  let D := (1 + L⁻¹) * (1 + C)
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le
    (by linarith [inv_nonneg.mpr hL.le]) (by linarith)
  refine ⟨D, hD, ?_⟩
  intro χ b hb hχ hbound hs l i
  let d := cellSide L l
  have hd := cellSide_pos hL l
  let V := C * b * (1 + d⁻¹)
  have hV : 0 ≤ V := by positivity
  have he : cellTest a L χ l i =
      (planeCell (cellCorner a L l i) d).indicator (fun x => χ x / d ^ 2) := by
    rw [cellTest, cell_eq_square, square_eq_box]
    congr 1
    funext x
    ring
  obtain ⟨hi, h₂, _, _, hv⟩ := hvar χ b hχ hbound (cellCorner a L l i) d hd
  rw [← he] at hi h₂ hv
  refine ⟨V, ⟨?_, hi, h₂, hV, fun x hx => cellTest_supported (hs x hx), ?_, hv⟩, ?_⟩
  · exact (measurable_const.mul hχ.continuous.measurable).indicator (cell_measurable a L l i)
  · refine ⟨(d ^ 2)⁻¹ * b, fun x => ?_⟩
    by_cases hx : x ∈ dyadicCell a L l i
    · rw [cellTest, indicator_of_mem hx, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (d ^ 2)⁻¹)]
      exact mul_le_mul_of_nonneg_left (hbound x).1 (by positivity)
    · simp [cellTest, hx, show 0 ≤ (d ^ 2)⁻¹ * b by positivity]
  obtain ⟨h1, h2⟩ := cell_test_norms hL hb hχ.continuous (fun x => (hbound x).1) l i
  unfold fieldBVSize
  refine (add_le_add (add_le_add h1 h2) le_rfl).trans ?_
  rw [← ENNReal.ofReal_add hb (by positivity), ← ENNReal.ofReal_add (by positivity) hV]
  apply ENNReal.ofReal_le_ofReal
  have hx : 1 ≤ (2 : ℝ) ^ l := one_le_pow₀ (by norm_num)
  have hd' : d⁻¹ = L⁻¹ * (2 : ℝ) ^ l := by dsimp [d, cellSide]; field_simp
  dsimp [V, D]
  rw [hd', div_eq_mul_inv]
  nlinarith only [mul_le_mul_of_nonneg_left hx hb,
    mul_le_mul_of_nonneg_left hx (show 0 ≤ C * b by positivity)]

end SigmaModel.FieldSobolev
