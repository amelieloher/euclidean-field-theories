module

public import SigmaModel.Statements.Lift.Expansion
public import SigmaModel.Proofs.Tools.SphereBasics.Geometry
public import SigmaModel.Proofs.Lift.CopySupport.Geometry
public import SigmaModel.Proofs.Tools.TorusDist.Distance

/-!
# The linear flat mean

L4038–L4042. The flat drift is a matrix on output coordinates;
copying to parents and projecting at the common pole preserve the
anchored absolute row bound.
-/

public section

open scoped Matrix

namespace SigmaModel.LiftInverseSource

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

/-- Copy a vector of output coordinates to the input sites. -/
def copyMatrix (parent : X → Y) : Matrix (X × Fin n) (Y × Fin n) ℝ :=
  open Classical in Matrix.of fun i j => if (parent i.1, i.2) = j then 1 else 0

omit [Fintype X] in
/-- Copying is the parent readout matrix. -/
theorem copyMatrix_mulVec (parent : X → Y) (w : Y × Fin n → ℝ) :
    copyMatrix parent *ᵥ w = fun i : X × Fin n => w (parent i.1, i.2) := by
  classical
  funext i
  simp [Matrix.mulVec, dotProduct, copyMatrix, Finset.sum_ite_eq]

/-- The matrix of the flat inverse mean for a covariance at the common pole. -/
@[expose] def flatMeanMatrix (D : LiftChart X Y n) (e : Sph n)
    (P : Matrix (X × Fin n) (X × Fin n) ℝ)
    (K : Matrix X X ℝ) : Matrix (X × Fin n) (Y × Fin n) ℝ :=
  -(P * D.tangent (fun _ => e) * Matrix.of (spinCovCoords n K) * copyMatrix D.parent)

theorem flatMeanMatrix_mulVec (D : LiftChart X Y n) (e : Sph n)
    (P : Matrix (X × Fin n) (X × Fin n) ℝ) (K : Matrix X X ℝ)
    (w : Y × Fin n → ℝ) :
    flatMeanMatrix D e P K *ᵥ w = liftGaussianMean P (D.flatDrift e K w) := by
  unfold flatMeanMatrix liftGaussianMean LiftChart.flatDrift
  rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, copyMatrix_mulVec]

omit [Fintype X] in
/-- Copying has one entry in every row. -/
theorem copyMatrix_weight (parent : X → Y) (v : Y × Fin n → ℝ) (i : X × Fin n) :
    ∑ j, |copyMatrix parent i j| * v j = v (parent i.1, i.2) := by
  classical
  simp [copyMatrix, apply_ite, Finset.sum_ite_eq]

omit [Fintype Y] in
/-- A block-diagonal tangent projection costs at most the coordinate multiplicity
in absolute rows, with no change of a site weight. -/
theorem tangent_weight (D : LiftChart X Y n) (e : Sph n)
    (u : X → ℝ) (hu : ∀ i, 0 ≤ u i) (i : X × Fin n) :
    ∑ j, |D.tangent (fun _ => e) i j| * u j.1 ≤ n * u i.1 := by
  classical
  have hentry (k : Fin n) :
      |Bg.spinProj e (EuclideanSpace.single k 1) i.2| ≤ 1 := by
    have h := Tools.spinProj_norm_le e (EuclideanSpace.single k 1)
    have hi : |Bg.spinProj e (EuclideanSpace.single k 1) i.2| ≤
        ‖Bg.spinProj e (EuclideanSpace.single k 1)‖ := by
      simpa only [Real.norm_eq_abs] using
        PiLp.norm_apply_le (Bg.spinProj e (EuclideanSpace.single k 1)) i.2
    exact hi.trans (h.trans (by simp))
  calc
    _ = ∑ k : Fin n, |Bg.spinProj e (EuclideanSpace.single k 1) i.2| * u i.1 := by
      simp only [LiftChart.tangent, Fintype.sum_prod_type, Matrix.of_apply, apply_ite, abs_zero,
        ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero]
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
    _ ≤ ∑ _k : Fin n, u i.1 := Finset.sum_le_sum fun k _ =>
      mul_le_of_le_one_left (hu i.1) (hentry k)
    _ = _ := by simp

/-- Lifting a scalar kernel independently in every coordinate does not increase
the absolute row budget. -/
theorem spinCovCoords_weight (K : Matrix X X ℝ) (u : X → ℝ) (i : X × Fin n) :
    ∑ j, |spinCovCoords n K i j| * u j.1 = ∑ y, |K i.1 y| * u y := by
  classical
  simp [spinCovCoords, Fintype.sum_prod_type, apply_ite, Finset.sum_ite_eq]

end

end SigmaModel.LiftInverseSource
