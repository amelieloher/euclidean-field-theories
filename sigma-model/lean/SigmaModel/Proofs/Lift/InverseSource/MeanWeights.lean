module

public import SigmaModel.Proofs.Lift.InverseSource.Weights
public import SigmaModel.Proofs.Lift.InverseSource.FlatMean
public import SigmaModel.Proofs.Lift.Chart.Kernel

/-!
# Weight bounds of the flat mean and covariance

L4042: the flat mean combines a decaying covariance with the folded kinetic
kernel, a site projection and copying from parent coordinates.
-/

public section

open scoped Matrix

namespace SigmaModel.LiftInverseSource

open Bg

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

/-- The full folded kinetic kernel retains the form's absolute exponential budget. -/
theorem fullKinetic_weighted {F : FormClass} (hF : IsForm F D.form) :
    KernelLe ((liftAux L D.strength).per 0).dist F.rate D.fullKinetic F.upper F.upper := by
  let f := fun z : Lattice => Real.exp (F.rate * euclNorm z) * |D.form z|
  have hf : ∀ z, 0 ≤ f z := fun z => by dsimp [f]; positivity
  have hs : Summable f := summable_of_sum_le hf hF.decay
  exact LiftChartBounds.fold_conv_bound _ F.rate_pos.le hs
    (Real.tsum_le_of_sum_le hf hF.decay)

/-- The exponential site-anchor ratios follow from the fine distance. -/
theorem inputWeight_ratio {a : ℝ} (ha : 0 ≤ a)
    (hT : ((liftAux L D.strength).per 0).IsCoarse D.grid
      ((liftAux L D.strength).per 1)) (Y : (liftAux L D.strength).Grp 1)
    (i j : D.InputCoord) :
    D.polyWeight a Y (.inl i) ≤
      Real.exp (a * ((liftAux L D.strength).per 0).dist i.1 j.1) *
        D.polyWeight a Y (.inl j) := by
  unfold LiftStepData.polyWeight
  simp only [Sum.elim_inl]
  rw [← Real.exp_add, ← mul_add]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Tools.parentDist_triangle _ D.grid 0 hT i.1 j.1 Y) ha)

/-- The parent's weight differs from the fine anchor weight by the block-size factor. -/
theorem copyWeight_ratio {a : ℝ} (ha : 0 ≤ a) {φ : ℝ → ℝ}
    (hgrid : D.grid = ordinaryGrid φ L) (hg : D.grid.IsLawful)
    (hT : ((liftAux L D.strength).per 0).IsCoarse D.grid
      ((liftAux L D.strength).per 1)) (Y : (liftAux L D.strength).Grp 1)
    (i : D.InputCoord) :
    D.polyWeight a Y (.inr (D.chart.parent i.1, i.2)) ≤
      Real.exp (a * L) * D.polyWeight a Y (.inl i) := by
  let X := liftAux L D.strength
  have hL : D.grid.side = L := by rw [hgrid]; rfl
  have hside : (0 : ℝ) < L := by rw [← hL]; exact_mod_cast hg.side_pos
  have h := Tools.blockOf_dist_le_parentDist X D.grid 0 hg hT i.1 i.1 Y
  have hzero : (X.per 0).dist i.1 i.1 = 0 := by
    apply le_antisymm _ (Tools.dist_nonneg _ _ _)
    exact (ObsTorus.dist_le (X.per 0) (z := 0) (by simp)).trans_eq (by simp [euclNorm])
  rw [hzero, zero_div, add_zero, hL] at h
  have hh : (L : ℝ) * (X.per 1).dist (D.chart.parent i.1) Y ≤
      L + X.liftParentDist D.grid 0 i.1 Y := by
    change (L : ℝ) * (X.per 1).dist ((X.per 0).blockOf D.grid (X.per 1) i.1) Y ≤ _
    nlinarith [mul_le_mul_of_nonneg_left h hside.le, div_mul_cancel₀
      (X.liftParentDist D.grid 0 i.1 Y) hside.ne']
  unfold LiftStepData.polyWeight
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [← Real.exp_add, mul_assoc, ← mul_add]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh ha)

/-- Weighted row budgets of the flat mean, with the same input and output
weights used in the polynomial source statement. -/
theorem flat_mean_weighted {a B K : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K)
    {φ : ℝ → ℝ} (hgrid : D.grid = ordinaryGrid φ L) (hg : D.grid.IsLawful)
    (hT : ((liftAux L D.strength).per 0).IsCoarse D.grid
      ((liftAux L D.strength).per 1))
    (P : Matrix D.InputCoord D.InputCoord ℝ)
    (hP : KernelLe (fun i j : D.InputCoord => ((liftAux L D.strength).per 0).dist i.1 j.1)
      a P B B)
    (hKin : KernelLe ((liftAux L D.strength).per 0).dist a D.fullKinetic K K)
    (Y : (liftAux L D.strength).Grp 1) (e : Sph n) (i : D.InputCoord) :
    ∑ j, |flatMeanMatrix D.chart e P D.fullKinetic i j| * D.polyWeight a Y (.inr j) ≤
      (B * n * K * Real.exp (a * L)) * D.polyWeight a Y (.inl i) := by
  let X := liftAux L D.strength
  let u : D.InputCoord → ℝ := fun i => D.polyWeight a Y (.inl i)
  let u₀ : X.Grp 0 → ℝ := fun x => Real.exp (a * X.liftParentDist D.grid 0 x Y)
  let v : D.OutputCoord → ℝ := fun j => D.polyWeight a Y (.inr j)
  have hu (i : D.InputCoord) : 0 ≤ u i := Real.exp_nonneg _
  have hv (j : D.OutputCoord) : 0 ≤ v j := Real.exp_nonneg _
  have hratio (i j : D.InputCoord) :
      u j ≤ Real.exp (a * (X.per 0).dist i.1 j.1) * u i := by
    rw [Tools.dist_symm]
    exact inputWeight_ratio D ha hT Y j i
  have hrow (i : D.InputCoord) : ∑ j, |P i j| * u j ≤ B * u i :=
    anchor_row P _ a B u hu hratio hP i
  have hproj (i : D.InputCoord) :
      ∑ j, |D.chart.tangent (fun _ => e) i j| * u j ≤ n * u i :=
    tangent_weight D.chart e u₀ (fun _ => Real.exp_nonneg _) i
  have hkin (i : D.InputCoord) :
      ∑ j, |Matrix.of (spinCovCoords n D.fullKinetic) i j| * u j ≤ K * u i := by
    change (∑ j, |spinCovCoords n D.fullKinetic i j| * u₀ j.1) ≤ K * u₀ i.1
    rw [spinCovCoords_weight]
    refine anchor_row D.fullKinetic _ a K u₀ (fun _ => Real.exp_nonneg _) ?_ hKin i.1
    intro x y
    change u₀ y ≤ Real.exp (a * (X.per 0).dist x y) * u₀ x
    dsimp only [u₀]
    rw [← Real.exp_add, ← mul_add, Tools.dist_symm]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Tools.parentDist_triangle X D.grid 0 hT y x Y) ha)
  have hcopy (i : D.InputCoord) :
      ∑ j, |copyMatrix D.chart.parent i j| * v j ≤ Real.exp (a * L) * u i := by
    rw [copyMatrix_weight]
    exact copyWeight_ratio D ha hgrid hg hT Y i
  have h₁ := anchor_row_mul P (D.chart.tangent (fun _ => e)) u u u B n hu (by positivity)
    hrow hproj
  have h₂ := anchor_row_mul (P * D.chart.tangent (fun _ => e))
    (Matrix.of (spinCovCoords n D.fullKinetic)) u u u (B * n) K hu hK h₁ hkin
  have h₃ := anchor_row_mul (P * D.chart.tangent (fun _ => e) *
    Matrix.of (spinCovCoords n D.fullKinetic)) (copyMatrix D.chart.parent)
    u u v (B * n * K) (Real.exp (a * L)) hv (Real.exp_nonneg _) h₂ hcopy i
  simpa only [flatMeanMatrix, Matrix.neg_apply, abs_neg, u, v] using h₃

end

end SigmaModel.LiftInverseSource
