module

public import SigmaModel.Defs.Drift.Ward
public import SigmaModel.Proofs.Drift.OneStep.GaussianMoments
import SigmaModel.Proofs.Drift.OneStep.GaussianDegree
import SigmaModel.Proofs.Drift.Ward.Jets
import SigmaModel.Proofs.Bg.Gauss2.Wick.Step

/-!
# Finite prediction of a homogeneous action tensor

L2385, L2396 and L2402. The top derivative of the predicted action
diagonal is the product of predictions applied in the individual slots.
-/

public section

namespace SigmaModel.DriftMapOneStepBounds

open DriftWard

private theorem symmetric_diagonal_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (A : E [×m]→L[ℝ] ℝ) (hSym : ∀ v (p : Equiv.Perm (Fin m)), A (v ∘ p) = A v)
    (v : Fin m → E) : iteratedFDeriv ℝ m (diagonalTerm A) 0 v = A v := by
  have hs : ContDiffAt ℝ m (fun z => A (fun _ => z)) 0 :=
    (A.contDiff.comp (ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ E)).contDiff)
      |>.contDiffAt
  change iteratedFDeriv ℝ m (fun z => A (fun _ => z) / m.factorial) 0 v = A v
  simp_rw [div_eq_inv_mul]
  change iteratedFDeriv ℝ m (fun z => (m.factorial : ℝ)⁻¹ • A (fun _ => z)) 0 v = A v
  rw [iteratedFDeriv_const_smul_apply' hs, smul_apply,
    A.iteratedFDeriv_comp_diagonal]
  simp only [← Function.comp_def, hSym, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
  field_simp

private noncomputable def field_tensor {d m : ℕ} {X : Type} [Fintype X]
    (A : (Fin m → X) → (Amb d) [×m]→L[ℝ] ℝ) : (X → Amb d) [×m]→L[ℝ] ℝ :=
  ∑ J, (A J).compContinuousLinearMap (fun i => ContinuousLinearMap.proj (J i))

private theorem field_tensor_apply {d m : ℕ} {X : Type} [Fintype X]
    (A : (Fin m → X) → (Amb d) [×m]→L[ℝ] ℝ) (v : Fin m → X → Amb d) :
    field_tensor A v = ∑ J, A J (fun i => v i (J i)) := by
  simp [field_tensor]

private theorem field_tensor_symmetric {d m : ℕ} {X : Type} [Fintype X]
    (A : (Fin m → X) → (Amb d) [×m]→L[ℝ] ℝ)
    (hSym : ∀ J w (p : Equiv.Perm (Fin m)), A (J ∘ p) (w ∘ p) = A J w)
    (v : Fin m → X → Amb d) (p : Equiv.Perm (Fin m)) :
    field_tensor A (v ∘ p) = field_tensor A v := by
  rw [field_tensor_apply, field_tensor_apply]
  let e : (Fin m → X) ≃ (Fin m → X) := Equiv.arrowCongr p.symm (Equiv.refl X)
  have he (J : Fin m → X) : e J = J ∘ p := rfl
  symm
  apply Fintype.sum_equiv e
  intro J
  rw [he J]
  exact (hSym J (fun i => v i (J i)) p).symm

/-- The diagonal action produces the predicted tensor in the finite chart. -/
theorem finite_prediction_jet {d m : ℕ} {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (P : X → Y → ℝ) (T : DriftTensor d X m)
    (hT : ∀ J, ∃ A : (Amb d) [×m]→L[ℝ] ℝ, ∀ w, T J w = A w)
    (hSym : ∀ J w (p : Equiv.Perm (Fin m)), T (J ∘ p) (w ∘ p) = T J w)
    (I : Fin m → Y) (w : Fin m → Amb d) :
    driftDerivative (fun v : Y → Amb d => T.diag (fun x => ∑ y, P x y • v y) /
      m.factorial) I w = driftTensorPrediction P T I w := by
  classical
  choose A hA using hT
  let L : (Y → Amb d) →L[ℝ] (X → Amb d) :=
    ContinuousLinearMap.pi fun x => ∑ y, P x y • ContinuousLinearMap.proj y
  let B := (field_tensor A).compContinuousLinearMap (fun _ : Fin m => L)
  have hL (v : Y → Amb d) (x : X) : L v x = ∑ y, P x y • v y := by
    simp [L]
  have hDiag : (fun v : Y → Amb d => T.diag (fun x => ∑ y, P x y • v y) /
      m.factorial) = diagonalTerm B := by
    funext v
    simp only [diagonalTerm, B, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      field_tensor_apply, hL, DriftTensor.diag, hA]
  have hB (v : Fin m → Y → Amb d) (p : Equiv.Perm (Fin m)) : B (v ∘ p) = B v := by
    change field_tensor A ((fun i => L (v i)) ∘ p) = field_tensor A (fun i => L (v i))
    refine field_tensor_symmetric A (fun J u q => ?_) _ p
    rw [← hA, ← hA]
    exact hSym J u q
  rw [hDiag]
  unfold driftDerivative
  rw [symmetric_diagonal_jet B hB]
  simp only [B, ContinuousMultilinearMap.compContinuousLinearMap_apply, field_tensor_apply,
    hL, driftTensorPrediction, tsum_fintype]
  apply Finset.sum_congr rfl
  intro J _
  have hsingle (i : Fin m) : (∑ y, P (J i) y • Pi.single (I i) (w i) y) =
      P (J i) (I i) • w i := by
    simp [Pi.single_apply, Finset.sum_ite_eq', smul_ite]
  simp only [hsingle, ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, hA]


open MeasureTheory in
/-- Averaging a homogeneous action over the finite Gaussian shift does not
change its top predicted tensor. -/
theorem finite_gaussian_prediction_jet {d m : ℕ} {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (P : X → Y → ℝ)
    (S : Matrix (X × Fin d) (X × Fin d) ℝ) (T : DriftTensor d X m)
    (hT : ∀ J, ∃ A : (Amb d) [×m]→L[ℝ] ℝ, ∀ w, T J w = A w)
    (hSym : ∀ J w (p : Equiv.Perm (Fin m)), T (J ∘ p) (w ∘ p) = T J w)
    (I : Fin m → Y) (w : Fin m → Amb d) :
    driftDerivative (fun v : Y → Amb d =>
      (∫ z, T.diag (fun x => (∑ y, P x y • v y) + noiseField z x)
        ∂Bg.gaussianCoords 0 S) / m.factorial) I w =
      driftTensorPrediction P T I w := by
  classical
  choose A hA using hT
  let B := field_tensor A
  let μ := Bg.gaussianCoords 0 S
  let z (u : X × Fin d → ℝ) (_ : Fin m) := noiseField u
  let f (v : X → Amb d) := ∫ u, B ((fun _ => v) + z u) ∂μ
  let g (v : X → Amb d) := B (fun _ => v)
  let L : (Y → Amb d) →L[ℝ] (X → Amb d) :=
    ContinuousLinearMap.pi fun x => ∑ y, P x y • ContinuousLinearMap.proj y
  have hL (v : Y → Amb d) (x : X) : L v x = ∑ y, P x y • v y := by
    simp [L]
  have hB (v : X → Amb d) : B (fun _ => v) = T.diag v := by
    simp only [B, field_tensor_apply, DriftTensor.diag, hA]
  have hf : ContDiff ℝ ⊤ f := gaussian_shifted_tensor_smooth B S
  have hg : ContDiff ℝ ⊤ g := by
    let b : (X → Amb d) →L[ℝ] (Fin m → X → Amb d) :=
      ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ _
    exact B.contDiff.comp b.contDiff
  let _ : IsProbabilityMeasure μ := Bg.WickStep.coordsProbability _ _
  have hjet : iteratedFDeriv ℝ m f 0 = iteratedFDeriv ℝ m g 0 :=
    top_shifted_integral_fderiv B z μ (gaussian_tensor_integrable B S) hf.contDiffAt
  rw [← finite_prediction_jet P T (fun J => ⟨A J, hA J⟩) hSym]
  have h₁ (v : Y → Amb d) :
      (∫ u, T.diag (fun x => (∑ y, P x y • v y) + noiseField u x) ∂Bg.gaussianCoords 0 S) =
        f (L v) := by
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun u => ?_
    change T.diag _ = B (fun _ => L v + noiseField u)
    rw [hB]
    congr 1
    funext x
    simp [hL]
  have h₂ (v : Y → Amb d) : T.diag (fun x => ∑ y, P x y • v y) = g (L v) := by
    change _ = B (fun _ => L v)
    rw [hB]
    congr 1
    funext x
    exact (hL v x).symm
  simp only [driftDerivative, h₁, h₂, div_eq_inv_mul]
  let c := (m.factorial : ℝ)⁻¹
  change iteratedFDeriv ℝ m (fun v => c • (f ∘ L) v) 0 _ =
    iteratedFDeriv ℝ m (fun v => c • (g ∘ L) v) 0 _
  rw [iteratedFDeriv_const_smul_apply' ((hf.of_le le_top).comp L.contDiff).contDiffAt,
    iteratedFDeriv_const_smul_apply' ((hg.of_le le_top).comp L.contDiff).contDiffAt,
    L.iteratedFDeriv_comp_right hf 0 le_top, L.iteratedFDeriv_comp_right hg 0 le_top, map_zero,
    hjet]

end SigmaModel.DriftMapOneStepBounds
