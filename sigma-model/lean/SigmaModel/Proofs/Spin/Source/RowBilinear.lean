module

public import SigmaModel.Proofs.Spin.Source.BilinearMean

/-!
# Quadratic expectation of one weighted Gaussian row
L3494–L3498. The row covariance has the same scalar variance in every
ambient coordinate, so the quadratic expectation adds a scalar trace.
-/

public section

namespace SigmaModel.SpinSource

open Bg MeasureTheory

/-- The ambient coordinate vector obtained by a scalar weighted row. -/
@[expose] noncomputable def coordinateRow {X : Type} [Fintype X] {n : ℕ}
    (p : X → ℝ) (z : X × Fin n → ℝ) : Fin n → ℝ :=
  fun j => ∑ x, p x * z (x,j)

/-- The second moment of a row with an arbitrary Gaussian mean. -/
theorem coordinateRow_second {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    (C : X → X → ℝ) (hP : (spinCovCoords n C).PosSemidef)
    (u : X × Fin n → ℝ) (p : X → ℝ) (i j : Fin n) :
    let μ := gaussianCoords u (spinCovCoords n C)
    let v := ∑ x, ∑ y, p x * C x y * p y
    Integrable (fun z => coordinateRow p z i * coordinateRow p z j) μ ∧
      (∫ z, coordinateRow p z i * coordinateRow p z j ∂μ) =
        coordinateRow p u i * coordinateRow p u j + if i = j then v else 0 := by
  intro μ v
  have hi (x y : X) : Integrable (fun z => p x * p y * (z (x,i) * z (y,j))) μ :=
    (gaussian_coordinate_affine_second _ hP u (x,i) (y,j)).1.const_mul _
  have he (z : X × Fin n → ℝ) :
      coordinateRow p z i * coordinateRow p z j =
        ∑ x, ∑ y, p x * p y * (z (x,i) * z (y,j)) := by
    unfold coordinateRow
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun y _ => by ring)
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hi x y)), ?_⟩
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hi x y))]
  have hh (x : X) : (∫ z, ∑ y, p x * p y * (z (x,i) * z (y,j)) ∂μ) =
      ∑ y, p x * p y * (u (x,i) * u (y,j) + spinCovCoords n C (x,i) (y,j)) := by
    rw [integral_finsetSum _ (fun y _ => hi x y)]
    apply Finset.sum_congr rfl
    intro y _
    rw [integral_const_mul, (gaussian_coordinate_affine_second _ hP u (x,i) (y,j)).2]
  simp_rw [hh, mul_add, Finset.sum_add_distrib]
  change _ = _ + if i = j then (∑ x, ∑ y, p x * C x y * p y) else 0
  simp only [spinCovCoords]
  split_ifs with h
  · congr 1
    apply Finset.sum_congr rfl
    intro x _
    exact Finset.sum_congr rfl (fun y _ => by ring)
  · simp

/-- The expected bilinear row expression contains exactly its variance times the trace,
with the deterministic part evaluated at the row of the Gaussian mean. -/
theorem coordinateRow_bilinear {X E : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (C : X → X → ℝ) (hP : (spinCovCoords n C).PosSemidef)
    (u : X × Fin n → ℝ) (p : X → ℝ)
    (D : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] E) :
    let μ := gaussianCoords u (spinCovCoords n C)
    let v := ∑ x, ∑ y, p x * C x y * p y
    (∫ z, D (coordinateRow p z) (coordinateRow p z) ∂μ) =
      D (coordinateRow p u) (coordinateRow p u) +
        v • ∑ i : Fin n, D (Pi.single i 1) (Pi.single i 1) := by
  intro μ v
  let Eij := fun i j => D (Pi.single i 1) (Pi.single j 1)
  have h (i j : Fin n) :
      Integrable (fun z => (coordinateRow p z i * coordinateRow p z j) • Eij i j) μ :=
    (coordinateRow_second C hP u p i j).1.smul_const _
  rw [bilinear_coordinate_expansion D (coordinateRow p u) (coordinateRow p u)]
  rw [show (fun z : X × Fin n → ℝ => D (coordinateRow p z) (coordinateRow p z)) =
      (fun z => ∑ i, ∑ j, (coordinateRow p z i * coordinateRow p z j) • Eij i j) from
        funext fun z => bilinear_coordinate_expansion D _ _]
  change (∫ z, ∑ i, ∑ j, (coordinateRow p z i * coordinateRow p z j) • Eij i j ∂μ) =
    (∑ i, ∑ j, (coordinateRow p u i * coordinateRow p u j) • Eij i j) +
      v • ∑ i, Eij i i
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => h i j)]
  have hi (i : Fin n) :
      (∫ z, ∑ j, (coordinateRow p z i * coordinateRow p z j) • Eij i j ∂μ) =
        ∑ j, (coordinateRow p u i * coordinateRow p u j + if i = j then v else 0) • Eij i j := by
    rw [integral_finsetSum _ (fun j _ => h i j)]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_smul_const, (coordinateRow_second C hP u p i j).2]
  simp_rw [hi, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul]
  congr 1
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp

end SigmaModel.SpinSource
