module

public import SigmaModel.Proofs.Drift.OneStep.CorrectionFamily
public import SigmaModel.Proofs.Drift.OneStep.ScalarFamilyNeighborhood
import SigmaModel.Proofs.Drift.MapRegularity.ScalarEnvironment
import SigmaModel.Proofs.Drift.MapRegularity.TensorLineInputs

/-!
# Local correction family bounds

L2341–L2348. The full localized tensor input has an affine
coordinate family on the compatible quotients. The scalar
and tensor components have uniform weighted direction budgets.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapOneStepBounds

open FreeStep DriftMapRegularity

theorem correctionFamily_scalar {d : ℕ} {J : Type} [Fintype J]
    (A : DriftTensors d Lattice) (B : J → DriftTensors d Lattice)
    (k : Lattice → ℝ) (K : J → Lattice → ℝ)
    (hA : A.K = convKer k) (hB : ∀ j, (B j).K = convKer (K j)) (u : J → ℝ) :
    (correctionFamily A B u).K = convKer (scalarFamily k K u) := by
  funext x y
  simp [correctionFamily, scalarFamily, convKer, hA, hB, Finset.sum_apply]

theorem correctionFamily_fold {d : ℕ} {J X : Type} [Fintype J] [AddCommGroup X]
    (P : Periods X) {h : ℝ} (hh : 0 < h)
    (A : DriftTensors d Lattice) (B : J → DriftTensors d Lattice) (u : J → ℝ)
    (k : Lattice → ℝ) (K : J → Lattice → ℝ)
    (hA : A.K = convKer k) (hB : ∀ j, (B j).K = convKer (K j))
    (hk : Summable (fun x => |k x|)) (hK : ∀ j, Summable (fun x => |K j x|))
    (hAF : IsDriftTensor h A.F) (hAG : IsDriftTensor h A.G)
    (hBF : ∀ j, IsDriftTensor h (B j).F) (hBG : ∀ j, IsDriftTensor h (B j).G) :
    (correctionFamily A B u).fold P = correctionFamily (A.fold P) (fun j => (B j).fold P) u := by
  unfold DriftTensors.fold at *
  rw [correctionFamily_scalar A B k K hA hB]
  congr 1
  · funext x y
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, hA, hB]
    exact fold_conv_family P k K hk hK u x y
  · exact tensor_fold_family P hh A.F (fun j => (B j).F) hAF hBF u
  · exact tensor_fold_family P hh A.G (fun j => (B j).G) hAG hBG u

theorem correctionFamily_tensor_local {d : ℕ} {J : Type} [Fintype J]
    (A : DriftTensors d Lattice) (B : J → DriftTensors d Lattice) (u : J → ℝ)
    {h : ℝ} (hAF : IsDriftTensor h A.F) (hAG : IsDriftTensor h A.G)
    (hBF : ∀ j, IsDriftTensor h (B j).F) (hBG : ∀ j, IsDriftTensor h (B j).G) :
    IsDriftTensor h (correctionFamily A B u).F ∧ IsDriftTensor h (correctionFamily A B u).G :=
  ⟨tensor_add_local hAF (tensor_sum_local _ _ fun j _ => tensor_smul_local (hBF j) _),
    tensor_add_local hAG (tensor_sum_local _ _ fun j _ => tensor_smul_local (hBG j) _)⟩

theorem tensor_linear_budget {d m : ℕ} {J : Type} [Fintype J]
    (T : J → DriftTensor d Lattice m) (u : J → ℝ) {h : ℝ}
    (B : J → ℝ) (hB : ∀ j, 0 ≤ B j)
    (hT : ∀ j, driftTensorNorm (fun x y => euclNorm (y-x)) h (T j) ≤ ENNReal.ofReal (B j)) :
    driftTensorNorm (fun x y => euclNorm (y-x)) h (∑ j, u j • T j) ≤
      ENNReal.ofReal (∑ j, B j * |u j|) := by
  refine (tensorNorm_sum_le _ _ _ _).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (hB j) (abs_nonneg _))]
  apply Finset.sum_le_sum
  intro j _
  rw [mul_comm, ENNReal.ofReal_mul (abs_nonneg _)]
  exact (tensorNorm_smul_le _ _ _ _).trans (mul_le_mul_of_nonneg_left (hT j) zero_le)

/-- A short coordinate displacement has a small tensor norm. -/
theorem correctionFamily_tensor_distance {d : ℕ} {J : Type} [Fintype J]
    (A : DriftTensors d Lattice) (K : J → DriftTensors d Lattice) (u v : J → ℝ)
    {h : ℝ} (B : J → ℝ) (hB : ∀ j, 0 ≤ B j)
    (hF : ∀ j, driftTensorNorm (fun x y => euclNorm (y-x)) h (K j).F ≤ ENNReal.ofReal (B j))
    (hG : ∀ j, driftTensorNorm (fun x y => euclNorm (y-x)) h (K j).G ≤ ENNReal.ofReal (B j)) :
    let r := fun x y => euclNorm (y-x)
    let C := ENNReal.ofReal (∑ j, B j * |v j-u j|)
    driftTensorNorm r h ((correctionFamily A K v).F-(correctionFamily A K u).F) ≤ C ∧
    driftTensorNorm r h ((correctionFamily A K v).G-(correctionFamily A K u).G) ≤ C := by
  intro r C
  have he {m : ℕ} (a : DriftTensor d Lattice m) (b : J → DriftTensor d Lattice m) :
      a + ∑ j,v j • b j - (a + ∑ j,u j • b j) = ∑ j,(v j-u j) • b j := by
    funext I w
    simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      sub_mul, Finset.sum_sub_distrib]
    ring
  simp only [correctionFamily, he]
  exact ⟨tensor_linear_budget _ (v-u) B hB hF, tensor_linear_budget _ (v-u) B hB hG⟩

end SigmaModel.DriftMapOneStepBounds
