module

public import SigmaModel.Proofs.Drift.OneStep.InputAlgebra
public import SigmaModel.Proofs.Drift.OneStep.AffineSmooth
public import SigmaModel.Proofs.Drift.OneStep.SchurFamily
import SigmaModel.Proofs.Drift.MapRegularity.TensorLineInputs

/-!
# Affine correction families and their exact folds

L2341–L2348. Scalar and tensor input directions are linear in
finitely many coordinates. Absolute convergence allows the
coordinate sum to be moved across the quotient fold.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapOneStepBounds

@[expose] def correctionFamily {d : ℕ} {X J : Type} [Fintype J]
    (A : DriftTensors d X) (B : J → DriftTensors d X) (u : J → ℝ) : DriftTensors d X :=
  ⟨A.K + ∑ j, u j • (B j).K, A.F + ∑ j, u j • (B j).F, A.G + ∑ j, u j • (B j).G⟩

theorem correctionFamily_line {d : ℕ} {X J : Type} [Fintype J]
    (A : DriftTensors d X) (B : J → DriftTensors d X) (u v : J → ℝ) (t : ℝ) :
    correctionFamily A B (u + t • v) =
      (correctionFamily A B u).mix (correctionFamily A B (u+v)) t := by
  unfold correctionFamily DriftTensors.mix
  congr 1
  · funext x y
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      add_mul, Finset.sum_add_distrib]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    ring
  · funext I w
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      add_mul, Finset.sum_add_distrib]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    ring
  · funext I w
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      add_mul, Finset.sum_add_distrib]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    ring

theorem tensor_fold_family {d m : ℕ} {J X : Type} [Fintype J] [AddCommGroup X]
    (P : Periods X) {h : ℝ} (hh : 0 < h)
    (A : DriftTensor d Lattice (m+1)) (B : J → DriftTensor d Lattice (m+1))
    (hA : IsDriftTensor h A) (hB : ∀ j, IsDriftTensor h (B j)) (u : J → ℝ) :
    driftFoldTensor P (A + ∑ j, u j • B j) =
      driftFoldTensor P A + ∑ j, u j • driftFoldTensor P (B j) := by
  funext I w
  have hS := DriftMapRegularity.summable_fold_entry P hh hA I w
  have hS' (j : J) := (DriftMapRegularity.summable_fold_entry P hh (hB j) I w).mul_left (u j)
  unfold driftFoldTensor
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Summable.tsum_add hS (summable_sum (s := Finset.univ) fun j _ => hS' j),
    Summable.tsum_finsetSum (fun j _ => hS' j)]
  exact congrArg (fun r => _ + r) (Finset.sum_congr rfl fun j _ => tsum_mul_left)

theorem correctionFamily_affine {d : ℕ} {X J : Type} [Fintype J]
    (A : DriftTensors d X) (B : J → DriftTensors d X) (u : J → ℝ) :
    correctionFamily A B u =
      tensorAffine (fun j : Option J => match j with
        | none => A
        | some j => ⟨A.K+(B j).K,A.F+(B j).F,A.G+(B j).G⟩)
        (fun j : Option J => match j with | none => 1-∑ j,u j | some j => u j) := by
  classical
  unfold correctionFamily tensorAffine
  congr 1
  · funext x y
    simp only [Fintype.sum_option, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    ring
  · funext I w
    simp only [Fintype.sum_option, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    ring
  · funext I w
    simp only [Fintype.sum_option, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    ring

end SigmaModel.DriftMapOneStepBounds
