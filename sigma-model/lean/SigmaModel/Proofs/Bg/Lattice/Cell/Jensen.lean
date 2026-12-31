module

public import SigmaModel.Statements.Bg.Lattice.CellPoincare
import SigmaModel.Proofs.Bg.Lattice.Cell.Geometry
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Jensen's inequality for cell masses

The square-summability estimate of Paper 1, L8109.
-/

public section

open MeasureTheory Set

namespace SigmaModel.Bg

/-- The unnormalized square-average inequality for a finite measure. -/
theorem Cell.integral_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {g : α → ℝ} (hg : Integrable g μ)
    (hg2 : Integrable (fun x => (g x) ^ 2) μ) (hm : 0 < μ.real univ) :
    (∫ x, g x ∂μ) ^ 2 ≤ μ.real univ * ∫ x, g x ^ 2 ∂μ := by
  let m := μ.real univ
  let G := ∫ x, g x ∂μ
  let c := G / m
  have hc : c * m = G := div_mul_cancel₀ _ hm.ne'
  have he : (∫ x, (g x - c) ^ 2 ∂μ) =
      (∫ x, g x ^ 2 ∂μ) - (2 * c) * G + m * c ^ 2 := by
    have e (x : α) : (g x - c) ^ 2 = (g x) ^ 2 - (2 * c) * g x + c ^ 2 := by ring
    simp_rw [e]
    have hmul : Integrable (fun x => (2 * c) * g x) μ := hg.const_mul _
    have hsub : Integrable (fun x => g x ^ 2 - (2 * c) * g x) μ := hg2.sub hmul
    rw [integral_add hsub (integrable_const (c ^ 2)),
      integral_sub hg2 hmul, integral_const_mul, integral_const, smul_eq_mul]
  have h0 : 0 ≤ ∫ x, (g x - c) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  rw [he] at h0
  have hh := mul_nonneg hm.le h0
  have hsame : m * ((2 * c) * G) - m * (m * c ^ 2) = G ^ 2 := by
    rw [← hc]
    ring
  change 0 ≤ m * _ at hh
  nlinarith only [hh, hsame]

theorem CellJensen.proof : CellJensen.Stmt := by
  intro f hf a h hh
  have hs : Integrable (fun x => |f x| ^ 2) := by
    simpa only [sq_abs] using hf.integrable_sq
  have hlocal (z : Lattice) : IntegrableOn f (gridCell a h z) := by
    let : IsFiniteMeasure (volume.restrict (gridCell a h z)) :=
      isFiniteMeasure_restrict.mpr (by
        rw [gridCell, Cell.volume_planeCell _ hh.le]
        exact ENNReal.ofReal_ne_top)
    exact (hf.mono_measure Measure.restrict_le_self).integrable (by norm_num)
  have hsq (z : Lattice) :
      cellMass f a h z ^ 2 ≤ h ^ 2 * ∫ x in gridCell a h z, |f x| ^ 2 := by
    let : IsFiniteMeasure (volume.restrict (gridCell a h z)) :=
      isFiniteMeasure_restrict.mpr (by
        rw [gridCell, Cell.volume_planeCell _ hh.le]
        exact ENNReal.ofReal_ne_top)
    have harea : (volume.restrict (gridCell a h z)).real univ = h ^ 2 := by
      rw [measureReal_restrict_apply_univ, gridCell, Cell.volumeReal_planeCell _ hh.le]
    have hbound := Cell.integral_sq_le (hlocal z) hf.integrable_sq.integrableOn (by
      rw [harea]
      positivity)
    simpa only [cellMass, harea, sq_abs] using hbound
  have hsum := (Cell.hasSum_gridIntegral a hh hs).mul_left (h ^ 2)
  have hmass := hsum.summable.of_nonneg_of_le (fun z => sq_nonneg (cellMass f a h z)) hsq
  exact ⟨hlocal, hmass, hsum.tsum_eq ▸ hmass.tsum_le_tsum hsq hsum.summable⟩

end SigmaModel.Bg
