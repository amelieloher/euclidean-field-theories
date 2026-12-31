module

public import SigmaModel.Statements.Euclid.Inverse
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Ordered block projection and source decomposition for P2:L2507–2509. -/

public section

namespace SigmaModel.EuclidWeighted

open MeasureTheory Finset
open scoped ENNReal NNReal
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d j : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0}

@[expose] def siteTuple (A : EuclidIndex ι d j) : Fin j → ι := fun k => (A k).1

@[expose] def sourceBlock (y : Fin j → ι) (v : EuclidTensor ι d j) : EuclidTensor ι d j :=
  fun A => if siteTuple A = y then v A else 0

private def tupleEquiv : EuclidIndex ι d j ≃ ((Fin j → ι) × (Fin j → Fin d)) where
  toFun A := (siteTuple A, fun k => (A k).2)
  invFun x := fun k => (x.1 k, x.2 k)
  left_inv A := by funext k; exact Prod.eta _
  right_inv x := rfl

theorem memLp_toLp {I : Type*} [Fintype I] {r : ℝ≥0∞} {v : Ω → I → ℝ} :
    MemLp (fun z => (WithLp.toLp 2 (v z) : EuclideanSpace ℝ I)) r μ ↔
      ∀ i, MemLp (fun z => v z i) r μ := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)
  constructor
  · intro h
    exact memLp_pi_iff.mp (e.toContinuousLinearMap.comp_memLp' h)
  · intro h
    exact e.symm.toContinuousLinearMap.comp_memLp' (memLp_pi_iff.mpr h)

omit [DecidableEq ι] in
theorem block_norm_le (v : EuclidTensor ι d j) (x : Fin j → ι) :
    ‖euclidBlock v x‖ ≤ ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (EuclidIndex ι d j))‖ := by
  simp only [euclidBlock, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
  apply Real.sqrt_le_sqrt
  rw [← (tupleEquiv (ι := ι) (d := d) (j := j)).symm.sum_comp, Fintype.sum_prod_type]
  change (∑ a : Fin j → Fin d, v (fun k => (x k, a k)) ^ 2) ≤
    ∑ y : Fin j → ι, ∑ a : Fin j → Fin d, v (fun k => (y k, a k)) ^ 2
  exact single_le_sum (f := fun y => ∑ a : Fin j → Fin d,
    v (fun k => (y k, a k)) ^ 2) (fun y _ => sum_nonneg fun a _ => sq_nonneg _) (mem_univ x)

theorem source_norm (v : EuclidTensor ι d j) (y : Fin j → ι) :
    ‖(WithLp.toLp 2 (sourceBlock y v) : EuclideanSpace ℝ (EuclidIndex ι d j))‖ =
      ‖euclidBlock v y‖ := by
  simp only [euclidBlock, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
  congr 1
  rw [← (tupleEquiv (ι := ι) (d := d) (j := j)).symm.sum_comp, Fintype.sum_prod_type]
  change (∑ x : Fin j → ι, ∑ a : Fin j → Fin d,
    (if x = y then v (fun k => (x k, a k)) else 0)^2) = _
  rw [sum_congr rfl (fun x _ => show (∑ a : Fin j → Fin d,
    (if x = y then v (fun k => (x k, a k)) else 0)^2) =
      if x = y then ∑ a : Fin j → Fin d, v (fun k => (x k, a k)) ^ 2 else 0 by
        split <;> simp_all)]
  simp

theorem source_sum (v : EuclidTensor ι d j) :
    ∑ y : Fin j → ι, sourceBlock y v = v := by
  ext A
  simp [sourceBlock]

end
end SigmaModel.EuclidWeighted

