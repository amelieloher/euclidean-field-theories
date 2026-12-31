module

public import KPZ.Defs.Plane
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Integral.Prod
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Algebra.Module.ZLattice.Basic
import KPZ.Proofs.Common.Cell
import KPZ.Proofs.Sec05.Value.Cell
import KPZ.Proofs.Common.CellDecomposition

/-!
# Translation of periodic integrals on the cell

The open cell is a fundamental domain up to a null set. Translation of a
fundamental domain is used in the contact shear in Step 2 of the proof of Proposition 5.13.
-/

open MeasureTheory Filter Set Metric Module
open scoped ENNReal Pointwise Topology

namespace KPZ.ContactSquare

/-- The transformation from two torus positions to their center and their short lifted
difference preserves the product integral. The difference is integrated in the original cell,
and the center is reduced modulo the period by translation invariance. -/
public theorem integral_cell_center_difference {l : ℝ≥0∞}
    (hl : 0 < l) (hlt : l < ⊤) {f : Plane × Plane → ℝ} (hf : Measurable f)
    (hper₁ : ∀ b ∈ lattice l, ∀ x y, f (x + b, y) = f (x, y))
    (hper₂ : ∀ b ∈ lattice l, ∀ x y, f (x, y + b) = f (x, y))
    {M : ℝ} (hM : ∀ p, |f p| ≤ M) :
    (∫ y in cell l, ∫ x in cell l, f (x, y)) =
      ∫ z in cell l, ∫ y in cell l, f (y + (1 / 2 : ℝ) • z, y - (1 / 2 : ℝ) • z) := by
  let μ := (volume : Measure Plane).restrict (cell l)
  have hc : volume (cell l) < ⊤ := (measure_mono
    (KPZ.cell_subset_ball hl hlt)).trans_lt (isCompact_closedBall _ _).measure_lt_top
  let : IsFiniteMeasure μ := ⟨by simpa only [μ, Measure.restrict_apply_univ] using hc⟩
  let F (y z : Plane) := f (z + y, y)
  have hF : Measurable (Function.uncurry F) :=
    hf.comp ((measurable_snd.add measurable_fst).prodMk measurable_fst)
  have hFi : Integrable (Function.uncurry F) (μ.prod μ) :=
    .of_bound hF.aestronglyMeasurable M (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]
      exact hM (p.2 + p.1, p.1))
  have hs (z y : Plane) : (y - (1 / 2 : ℝ) • z) + z = y + (1 / 2 : ℝ) • z := by
    module
  calc
    _ = ∫ y in cell l, ∫ z in cell l, F y z := by
      congr 1 with y
      exact (KPZ.ValueProof.integral_cell_translate hl hlt (f := fun x => f (x, y))
        (fun b hb x => hper₁ b hb x y) y).symm
    _ = ∫ z in cell l, ∫ y in cell l, F y z := integral_integral_swap hFi
    _ = _ := by
      congr 1 with z
      have hp (b : Plane) (hb : b ∈ lattice l) (y : Plane) : F (y + b) z = F y z := by
        unfold F
        rw [← add_assoc, hper₁ b hb, hper₂ b hb]
      have h := (KPZ.ValueProof.integral_cell_translate hl hlt (f := fun y => F y z) hp (-((1 / 2
        : ℝ) • z))).symm
      simpa only [F, ← sub_eq_add_neg, add_comm z, hs] using h

end KPZ.ContactSquare
