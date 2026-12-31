module

public import SigmaModel.Proofs.Drift.FiniteJoint.JointPhase
public import SigmaModel.Proofs.Drift.FiniteJoint.Coordinates
import SigmaModel.Proofs.Drift.FiniteJoint.Gaussian
import SigmaModel.Proofs.Drift.FiniteJoint.Quadratic
import SigmaModel.Proofs.Drift.FiniteJoint.Joint
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Change to the independent Gaussian coordinates, L2217 and L2221–2224 -/

public section

open MeasureTheory
open scoped Matrix Kronecker ENNReal

namespace SigmaModel.DriftFiniteJoint

open DriftTorus DriftMeanCoordinates

noncomputable section

@[expose] def freeSitesEquiv {X Y : Type} (j : Y) :
    FreeSites (Sum.inr j : X ⊕ Y) ≃ X ⊕ {y : Y // y ≠ j} where
  toFun x := match x.val, x.property with
    | .inl a, _ => .inl a
    | .inr b, h => .inr ⟨b, fun he => h (congrArg Sum.inr he)⟩
  invFun x := match x with
    | .inl a => ⟨.inl a, by simp⟩
    | .inr b => ⟨.inr b.val, by simpa using b.property⟩
  left_inv x := by
    obtain ⟨x,h⟩ := x
    cases x <;> rfl
  right_inv x := by cases x <;> rfl

@[expose] def jointCoordinateEquiv {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] (j : Y) (d : ℕ) (P : Matrix X Y ℝ) :
    (FreeOutput Y j d × ((X × Fin d) → ℝ)) ≃ₗ[ℝ] JointField X Y j d :=
  (predictedCoords j d P).trans
    ((LinearEquiv.piCongrLeft ℝ (fun _ : X ⊕ {y : Y // y ≠ j} => Amb d)
      (freeSitesEquiv (X := X) j)).symm.trans
      (LinearEquiv.piCongrRight fun _ => (tangentEquiv d).toLinearEquiv))

theorem jointCoordinate_fine {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] (j : Y) (d : ℕ) (P : Matrix X Y ℝ)
    (z : FreeOutput Y j d × ((X × Fin d) → ℝ)) :
    fineTangent (jointCoordinateEquiv j d P z) =
      fun x => predict P (unpin z.1) x + WithLp.toLp 2 (fun i => z.2 (x,i)) := by
  funext x
  simp [fineTangent, jointCoordinateEquiv, extendTangent, freeSitesEquiv, predictedCoords]
  rfl

theorem jointCoordinate_coarse {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] (j : Y) (d : ℕ) (P : Matrix X Y ℝ)
    (z : FreeOutput Y j d × ((X × Fin d) → ℝ)) :
    coarseTangent (jointCoordinateEquiv j d P z) = unpin z.1 := by
  funext y
  by_cases hy : y = j
  · subst y
    simp [coarseTangent_pin, unpin]
  · simp [coarseTangent, jointCoordinateEquiv, extendTangent, freeSitesEquiv,
      predictedCoords, unpin, hy]
    rfl

/-- An arbitrary linear chart change has a fixed positive Haar factor. -/
theorem jointCoordinate_volume {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] (j : Y) (d : ℕ) (P : Matrix X Y ℝ) :
    let L := jointCoordinateEquiv j d P
    let E := FreeOutput Y j d × ((X × Fin d) → ℝ)
    ∃ c : ℝ, 0 < c ∧
      (∀ f : JointField X Y j d → ℝ, (∫ u, f u) = c * ∫ z : E, f (L z)) ∧
      (∀ f : JointField X Y j d → ℝ, Integrable f volume →
        Integrable (fun z : E => f (L z)) volume) := by
  intro L E
  let A := L.toContinuousLinearEquiv
  let μ := (volume : Measure (JointField X Y j d)).map A.symm
  let ν := (volume : Measure E)
  have : μ.IsAddHaarMeasure := A.symm.isAddHaarMeasure_map _
  have : ν.IsAddHaarMeasure := by
    change ((volume : Measure (FreeOutput Y j d)).prod
      (volume : Measure ((X × Fin d) → ℝ))).IsAddHaarMeasure
    exact Measure.prod.instIsAddHaarMeasure _ _
  let c := Measure.addHaarScalarFactor μ ν
  have hc : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ ν
  have h : μ = (c : ℝ≥0∞) • ν := Measure.isAddLeftInvariant_eq_smul μ ν
  have hL : MeasurePreserving A.symm (volume : Measure (JointField X Y j d)) μ :=
    ⟨A.symm.continuous.measurable, rfl⟩
  refine ⟨c, by exact_mod_cast hc, ?_, ?_⟩
  · intro f
    calc
      _ = ∫ u, f (A (A.symm u)) := by simp
      _ = ∫ p, f (A p) ∂μ := hL.integral_comp
        A.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun p => f (A p))
      _ = _ := by rw [h, integral_smul_measure]; simp [A, ν, E, smul_eq_mul]
  · intro f hf
    have hL' : MeasurePreserving A μ (volume : Measure (JointField X Y j d)) :=
      hL.symm A.symm.toHomeomorph.toMeasurableEquiv
    have hi := (hL'.integrable_comp_emb A.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mpr hf
    rw [h, integrable_smul_measure (by exact_mod_cast hc.ne') ENNReal.coe_ne_top] at hi
    exact hi

theorem joint_quadratic_split {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] (j : Y) (d : ℕ) (K : Matrix X X ℝ) (Q : Matrix Y X ℝ)
    (hH : (K + Qᵀ * Q).PosDef) (z : FreeOutput Y j d × ((X × Fin d) → ℝ)) :
    let H := K + Qᵀ * Q
    let C := H⁻¹
    let P := C * Qᵀ
    let S := 1 - Q * C * Qᵀ
    let v := unpin z.1
    let u := fun x => predict P v x + WithLp.toLp 2 (fun i => z.2 (x,i))
    let A := Bg.pinnedMatrix S j ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)
    let B := H ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)
    driftFiniteQuadratic K u + (∑ y, ‖v y - ∑ x, Q y x • u x‖ ^ 2) / 2 =
      (z.1 ⬝ᵥ (A *ᵥ z.1)) / 2 + (z.2 ⬝ᵥ (B *ᵥ z.2)) / 2 := by
  intro H C P S v u A B
  let uc (k : Fin d) (x : X) : ℝ := u x k
  let vc (k : Fin d) (y : Y) : ℝ := v y k
  have hu (k : Fin d) : uc k - P *ᵥ vc k = fun x => z.2 (x,k) := by
    funext x
    simp [uc, vc, u, predict, Matrix.mulVec, dotProduct, WithLp.ofLp_sum]
  have hv (k : Fin d) : vc k j = 0 := by simp [vc, v, unpin]
  have hdisc : (∑ y, ‖v y - ∑ x, Q y x • u x‖ ^ 2) =
      ∑ k : Fin d, (vc k - Q *ᵥ uc k) ⬝ᵥ (vc k - Q *ᵥ uc k) := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, dotProduct,
      Pi.sub_apply, Matrix.mulVec, uc, vc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y _ => by
      simp [WithLp.ofLp_sum, Finset.sum_apply]
      ring
  have hpin (k : Fin d) :
      vc k ⬝ᵥ (S *ᵥ vc k) =
        (fun y : {y : Y // y ≠ j} => z.1 (y,k)) ⬝ᵥ
          (Bg.pinnedMatrix S j *ᵥ fun y => z.1 (y,k)) := by
    unfold dotProduct
    rw [Fintype.sum_eq_add_sum_subtype_ne _ j, hv, zero_mul, zero_add]
    apply Finset.sum_congr rfl
    intro y _
    rw [Matrix.mulVec_apply, dotProduct, Fintype.sum_eq_add_sum_subtype_ne _ j, hv,
      mul_zero, zero_add, Matrix.mulVec_apply, dotProduct]
    have hv' (x : {y : Y // y ≠ j}) : vc k x.val = z.1 (x,k) := by
      simp [vc, v, unpin, x.property]
    simp only [hv', Bg.pinnedMatrix, Matrix.row, Matrix.submatrix_apply]
  have h (k : Fin d) : uc k ⬝ᵥ (K *ᵥ uc k) +
      (vc k - Q *ᵥ uc k) ⬝ᵥ (vc k - Q *ᵥ uc k) =
      (fun x => z.2 (x,k)) ⬝ᵥ (H *ᵥ fun x => z.2 (x,k)) +
      (fun y : {y : Y // y ≠ j} => z.1 (y,k)) ⬝ᵥ
        (Bg.pinnedMatrix S j *ᵥ fun y => z.1 (y,k)) := by
    have hh := complete_square K Q (uc k) (vc k) hH
    dsimp only at hh
    rw [← Matrix.mul_assoc] at hh
    change _ = (uc k - P *ᵥ vc k) ⬝ᵥ (H *ᵥ (uc k - P *ᵥ vc k)) +
      vc k ⬝ᵥ (S *ᵥ vc k) at hh
    rw [hu, hpin] at hh
    exact hh
  rw [quadratic_components, hdisc]
  change (∑ k : Fin d, uc k ⬝ᵥ (K *ᵥ uc k)) / 2 + _ = _
  unfold A B
  rw [kronecker_components, kronecker_components, ← add_div, ← Finset.sum_add_distrib]
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun k _ => (h k).trans (add_comm _ _)

end

end SigmaModel.DriftFiniteJoint
