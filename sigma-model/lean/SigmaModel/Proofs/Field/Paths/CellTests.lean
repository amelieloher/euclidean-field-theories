module

public import SigmaModel.Proofs.Field.Paths.Cells
public import SigmaModel.Defs.Dynamics
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! The cut-off cell averages and their test norms (L8280). -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.FieldPaths

open Bg Bg.DyadicNegativeSobolev

@[expose] noncomputable def cellTest (a : E2) (L : ℝ) (χ : E2 → ℝ) (l : ℕ)
    (i : CellIndex l) : E2 → ℝ :=
  (dyadicCell a L l i).indicator (fun x => (cellSide L l ^ 2)⁻¹ * χ x)

theorem cellTest_supported {a : E2} {L : ℝ} {χ : E2 → ℝ} {l : ℕ} {i : CellIndex l} {x : E2}
    (hx : χ x = 0) : cellTest a L χ l i x = 0 := by
  by_cases hi : x ∈ dyadicCell a L l i <;> simp [cellTest, hi, hx]

theorem cellTest_memLp {a : E2} {L : ℝ} {χ : E2 → ℝ}
    (hχ : MemLp χ 2 volume) (l : ℕ) (i : CellIndex l) : MemLp (cellTest a L χ l i) 2 volume :=
  (hχ.const_mul _).indicator (cell_measurable a L l i)

theorem cellTest_norm {a : E2} {L : ℝ} {χ : E2 → ℝ} (hχ : Continuous χ)
    (hL : 0 < L) (hb₁ : ∀ x, ‖χ x‖ ≤ 1) (hb₂ : ∀ x, ‖χ x‖ ≤ L)
    (l : ℕ) (i : CellIndex l) :
    eLpNorm (cellTest a L χ l i) 1 volume ≤ 1 ∧
      eLpNorm (cellTest a L χ l i) 2 volume ≤ ENNReal.ofReal ((2 : ℝ) ^ l) := by
  let d := cellSide L l
  have hd : 0 < d := cellSide_pos hL l
  have hvol := cell_volume a hL i
  have hm (p : ℝ≥0∞) (hp : p ≠ 0) (hp' : p ≠ ∞) {B : ℝ} (hB : 0 ≤ B)
      (hb : ∀ x, ‖χ x‖ ≤ B) :
      eLpNorm (cellTest a L χ l i) p volume ≤
        ENNReal.ofReal ((d ^ 2)⁻¹ * B) * ENNReal.ofReal (d ^ 2) ^ (1 / p.toReal) := by
    have hK : 0 ≤ (d ^ 2)⁻¹ * B := by positivity
    calc
      _ ≤ eLpNorm ((dyadicCell a L l i).indicator fun _ : E2 => (d ^ 2)⁻¹ * B) p volume := by
        apply eLpNorm_mono
          (((continuous_const.mul hχ).aestronglyMeasurable).indicator (cell_measurable a L l i))
        intro x
        change ‖cellTest a L χ l i x‖ ≤ ‖(dyadicCell a L l i).indicator
          (fun _ : E2 => (d ^ 2)⁻¹ * B) x‖
        by_cases hx : x ∈ dyadicCell a L l i
        · rw [cellTest, indicator_of_mem hx, indicator_of_mem hx, norm_mul,
            Real.norm_of_nonneg hK, Real.norm_of_nonneg (by positivity : 0 ≤ (d ^ 2)⁻¹)]
          exact mul_le_mul_of_nonneg_left (hb x) (by positivity)
        · simp only [cellTest, indicator_of_notMem hx, le_refl]
      _ = _ := by
        rw [eLpNorm_indicator_const (cell_measurable a L l i).nullMeasurableSet hp hp',
          hvol, ← ofReal_norm, Real.norm_of_nonneg hK]
  constructor
  · refine (hm 1 (by norm_num) (by norm_num) zero_le_one hb₁).trans_eq ?_
    simp only [ENNReal.toReal_one, div_one, ENNReal.rpow_one, mul_one]
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
  · refine (hm 2 (by norm_num) (by norm_num) hL.le hb₂).trans_eq ?_
    simp only [ENNReal.toReal_ofNat]
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg d) (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← Real.sqrt_eq_rpow,
      Real.sqrt_sq hd.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hds : d * (2 : ℝ) ^ l = L := div_mul_cancel₀ _ (by positivity)
    rw [← hds]
    field_simp


open Classical in
theorem cellTest_split (a : E2) {L : ℝ} (hL : 0 < L) (χ : E2 → ℝ) {l : ℕ}
    (i : CellIndex l) :
    cellTest a L χ l i = ∑ j ∈ Finset.univ.filter (fun j => cellParent j = i),
      (cellSide L (l + 1) ^ 2 / cellSide L l ^ 2) • cellTest a L χ (l + 1) j := by
  let I := Finset.univ.filter (fun j => cellParent j = i)
  have hU := cell_partition_parent a hL i
  have hd := cellSide_pos hL (l + 1)
  funext x
  change cellTest a L χ l i x = (∑ j ∈ I, _ • cellTest a L χ (l + 1) j) x
  rw [Finset.sum_apply]
  by_cases hx : x ∈ dyadicCell a L l i
  · rw [← hU] at hx
    obtain ⟨j, hj, hxj⟩ := mem_iUnion.mp hx |>.imp fun _ h => mem_iUnion.mp h
    rw [Finset.sum_eq_single_of_mem j hj]
    · have hhj : cellParent j = i := (Finset.mem_filter.mp hj).2
      have hx : x ∈ dyadicCell a L l i := hhj ▸ cell_subset_parent a hL j hxj
      simp only [cellTest, indicator_of_mem hx, indicator_of_mem hxj, Pi.smul_apply, smul_eq_mul]
      field_simp [hd.ne']
    · intro k _ hk
      have hnot : x ∉ dyadicCell a L (l + 1) k :=
        fun hc => disjoint_left.mp (cell_disjoint a L hL (l + 1) hk) hc hxj
      simp [cellTest, hnot]
  · rw [cellTest, indicator_of_notMem hx]
    symm
    refine Finset.sum_eq_zero fun j hj => ?_
    have hnot : x ∉ dyadicCell a L (l + 1) j := by
      intro h
      exact hx (hU ▸ mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj, h⟩⟩)
    simp [cellTest, hnot]

end SigmaModel.FieldPaths
