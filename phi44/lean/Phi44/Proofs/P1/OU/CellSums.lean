module

public import Phi44.Proofs.P1.OU.CellVolume
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Sums over the lattice cells

For `f_R(x) = R ∫_{⌊Ry⌋=x} f` (paper line 4935): `∫ f(y) R ψ(⌊Ry⌋) dy = ∑ₓ f_R(x) ψ(x)`, and
`R² ∑ₓ f_R(x)² ≤ ∫ f²`.
-/

open MeasureTheory Set
open scoped NNReal ENNReal

namespace Phi44.Proofs

/-- `f_R(x) = R ∫_{⌊Ry⌋=x} f(y) dy`. -/
@[expose] public noncomputable def ouCellCoef (f : SchwartzTestFn) (R : ℝ) (x : Site) : ℝ :=
  R * ∫ y in floorSite R ⁻¹' {x}, f y

private theorem ou_measurable_floor (R : ℝ) : Measurable (floorSite R) := by
  apply Measurable.of_eval
  intro i
  exact Int.measurable_floor.comp
    (continuous_const.mul (PiLp.continuous_apply 2 _ i)).measurable

private theorem ou_cells_disjoint (R : ℝ) :
    Pairwise (Function.onFun Disjoint fun x : Site => floorSite R ⁻¹' {x}) := by
  intro x x' hne
  exact Set.disjoint_left.2 fun y h1 h2 => hne (by
    have := h1.symm.trans h2
    exact this)

private theorem ou_cells_iUnion (R : ℝ) : (⋃ x : Site, floorSite R ⁻¹' {x}) = univ := by
  ext y; simp

/-- The space integral of a tested field is the sum over cells. -/
public theorem ou_hasSum_cells {f : SchwartzTestFn} {R : ℝ} {ψ : Site → ℝ}
    (hint : Integrable (fun y : Space => f y * (R * ψ (floorSite R y)))) :
    HasSum (fun x => ouCellCoef f R x * ψ x) (∫ y : Space, f y * (R * ψ (floorSite R y))) := by
  have h := hasSum_integral_iUnion (fun x : Site => ou_measurable_floor R (measurableSet_singleton x))
    (ou_cells_disjoint R) (μ := volume) (f := fun y : Space => f y * (R * ψ (floorSite R y)))
    (by rw [ou_cells_iUnion]; exact hint.integrableOn)
  rw [ou_cells_iUnion, Measure.restrict_univ] at h
  convert h using 2 with x
  have hcong : ∫ y in floorSite R ⁻¹' {x}, f y * (R * ψ (floorSite R y)) =
      ∫ y in floorSite R ⁻¹' {x}, f y * (R * ψ x) :=
    setIntegral_congr_fun (ou_measurable_floor R (measurableSet_singleton x)) fun y hy => by
      simp only [mem_preimage, mem_singleton_iff] at hy
      simp only [hy]
  rw [hcong, integral_mul_const]
  unfold ouCellCoef
  ring

private theorem ou_integrable_cell_sq (f : SchwartzTestFn) : Integrable (fun y : Space => f y ^ 2) :=
  (f.memLp 2 volume).integrable_sq

/-- Cauchy–Schwarz on a cell. -/
private theorem ou_cell_cs (f : SchwartzTestFn) {R : ℝ} (hR : 0 < R) (x : Site) :
    (∫ y in floorSite R ⁻¹' {x}, f y) ^ 2 ≤
      (R⁻¹) ^ 4 * ∫ y in floorSite R ⁻¹' {x}, f y ^ 2 := by
  set S := floorSite R ⁻¹' {x}
  have hV : (volume.restrict S).real univ = (R⁻¹) ^ 4 := by
    rw [Measure.real, Measure.restrict_apply_univ, ou_volume_cell hR, ENNReal.toReal_ofReal (by positivity)]
  have : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ, ou_volume_cell hR]; exact ENNReal.ofReal_lt_top⟩
  have hfi : Integrable f (volume.restrict S) := f.integrable.integrableOn
  have hf2 : Integrable (fun y : Space => f y ^ 2) (volume.restrict S) :=
    (ou_integrable_cell_sq f).integrableOn
  set V : ℝ := (R⁻¹) ^ 4 with hVdef
  have hVpos : 0 < V := by positivity
  set c : ℝ := (∫ y in S, f y) / V
  have h0 : 0 ≤ ∫ y in S, (f y - c) ^ 2 := integral_nonneg fun y => sq_nonneg _
  have : ∫ y in S, (f y - c) ^ 2 = (∫ y in S, f y ^ 2) - 2 * c * (∫ y in S, f y) + c ^ 2 * V := by
    have e : (fun y => (f y - c) ^ 2) = fun y => f y ^ 2 - 2 * c * f y + c ^ 2 := by
      funext y; ring
    have i1 : Integrable (fun y => f y ^ 2 - 2 * c * f y) (volume.restrict S) :=
      hf2.sub (hfi.const_mul (2 * c))
    rw [e, integral_add i1 (integrable_const _), integral_sub hf2 (hfi.const_mul (2 * c)),
      integral_const_mul, integral_const]
    simp [hV]; ring
  rw [this] at h0
  have hc : c * V = ∫ y in S, f y := by simp only [c]; field_simp
  nlinarith [hc]

/-- `R² ∑_{x∈F} f_R(x)² ≤ ∫ f²` (paper line 4946: `2R²|t−t'|‖f_R‖² ≤ 2|t−t'|‖f‖²_{L²}`). -/
public theorem ou_cellCoef_sq_le (f : SchwartzTestFn) {R : ℝ} (hR : 0 < R) (F : Finset Site) :
    R ^ 2 * ∑ x ∈ F, ouCellCoef f R x ^ 2 ≤ ∫ y : Space, f y ^ 2 := by
  have h := hasSum_integral_iUnion (fun x : Site => ou_measurable_floor R (measurableSet_singleton x))
    (ou_cells_disjoint R) (μ := volume) (f := fun y : Space => f y ^ 2)
    (by rw [ou_cells_iUnion]; exact (ou_integrable_cell_sq f).integrableOn)
  rw [ou_cells_iUnion, Measure.restrict_univ] at h
  have hle := sum_le_hasSum F (fun x _ => integral_nonneg fun y => sq_nonneg (f y)) h
  calc R ^ 2 * ∑ x ∈ F, ouCellCoef f R x ^ 2
      ≤ ∑ x ∈ F, ∫ y in floorSite R ⁻¹' {x}, f y ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        have := ou_cell_cs f hR x
        unfold ouCellCoef
        have h4 : R ^ 4 * (R⁻¹) ^ 4 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hR.ne']; simp
        calc R ^ 2 * (R * ∫ y in floorSite R ⁻¹' {x}, f y) ^ 2
            = R ^ 4 * (∫ y in floorSite R ⁻¹' {x}, f y) ^ 2 := by ring
          _ ≤ R ^ 4 * ((R⁻¹) ^ 4 * ∫ y in floorSite R ⁻¹' {x}, f y ^ 2) :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = ∫ y in floorSite R ⁻¹' {x}, f y ^ 2 := by rw [← mul_assoc, h4, one_mul]
    _ ≤ ∫ y : Space, f y ^ 2 := hle

end Phi44.Proofs
