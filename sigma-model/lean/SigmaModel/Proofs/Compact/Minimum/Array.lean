module

public import SigmaModel.Proofs.Spin.Output.Graph
public import SigmaModel.Defs.Compact.Energy
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Scalar coordinates and tangent projection (P2:L1049–1053)

Flattening ambient spin arrays gives the real scalar coordinates of the
weighted implicit function estimates. Projection works without bases
depending on the parameter.
-/

public section

namespace SigmaModel.CompactMinimumTools

open Compact

noncomputable section

variable {X : Type*} [Fintype X] {n : ℕ}

/-- Reading Euclidean spin components from a flattened scalar array. -/
@[expose] def ambientArray : (X × Fin n → ℝ) →L[ℝ] (X → Amb n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z x => WithLp.toLp 2 (fun i => z (x, i))
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

theorem ambientArray_apply (z : X × Fin n → ℝ) (x : X) (i : Fin n) :
    ambientArray z x i = z (x, i) := rfl

theorem ambientArray_single [DecidableEq X] (x : X) (i : Fin n) :
    ambientArray (Pi.single (x, i) (1 : ℝ)) =
      Pi.single x (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  ext y j
  by_cases h : y = x
  · subst y
    simp [ambientArray_apply, Pi.single_apply, EuclideanSpace.basisFun_apply]
  · simp [ambientArray_apply, h]

theorem ambientArray_norm_le (z : X × Fin n → ℝ) (x : X) :
    ‖ambientArray z x‖ ≤ n * ‖z‖ := by
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have h (i : Fin n) : ‖(ambientArray z x).ofLp i‖ ≤ ‖z‖ :=
    norm_le_pi_norm z (x, i)
  calc
    _ ≤ ∑ _ : Fin n, ‖z‖ ^ 2 := Finset.sum_le_sum fun i _ => by
      gcongr
      exact h i
    _ = (n : ℝ) * ‖z‖ ^ 2 := by simp
    _ ≤ _ := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (show n ≤ n ^ 2 by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · simpa [pow_two] using Nat.mul_le_mul_left n hn)

/-- The scalar encoding of an ambient field. -/
@[expose] def flattenArray : (X → Amb n) →L[ℝ] (X × Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v xi => v xi.1 xi.2
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

theorem flattenArray_apply (v : X → Amb n) (xi : X × Fin n) :
    flattenArray v xi = v xi.1 xi.2 := rfl

@[simp] theorem flatten_ambient (z : X × Fin n → ℝ) :
    flattenArray (ambientArray z) = z := rfl

@[simp] theorem ambient_flatten (v : X → Amb n) :
    ambientArray (flattenArray v) = v := rfl

/-- The linear tangent readout at a fixed pole field. -/
@[expose] def tangentArray (T : Config X n) : (X × Fin n → ℝ) →L[ℝ] TangentCoords T :=
  ContinuousLinearMap.pi fun x =>
    (SpinOutput.project (T x)).comp ((ContinuousLinearMap.proj x).comp ambientArray)

theorem tangentArray_apply (T : Config X n) (z : X × Fin n → ℝ) (x : X) :
    tangentArray T z x = SpinOutput.project (T x) (ambientArray z x) := rfl

theorem tangentArray_single [DecidableEq X] (T : Config X n) (x : X) (i : Fin n) :
    tangentArray T (Pi.single (x, i) (1 : ℝ)) =
      Pi.single x (SpinOutput.project (T x) (EuclideanSpace.basisFun (Fin n) ℝ i)) := by
  ext y
  rw [tangentArray_apply, ambientArray_single]
  by_cases h : y = x
  · subst y
    simp
  · simp [h]

theorem tangentArray_norm_le (T : Config X n) (z : X × Fin n → ℝ) (x : X) :
    ‖tangentArray T z x‖ ≤ n * ‖z‖ :=
  (SpinOutput.project_norm_le _ _).trans (ambientArray_norm_le z x)

end

end SigmaModel.CompactMinimumTools

