module

public import SigmaModel.Proofs.Drift.OneStep.ScalarPath
public import SigmaModel.Proofs.Drift.OneStep.TensorNorm
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

/-!
# Localized inputs and their finite linear combinations

L2341–L2348 and L2418. The norms of the finite linear combinations
of localized input directions are bounded by the sum of their
coefficient norms.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapOneStepBounds

open FreeStep

theorem tensorNorm_smul_le {d m : ℕ} {X : Type} (r : X → X → ℝ) (h a : ℝ)
    (T : DriftTensor d X m) :
    driftTensorNorm r h (a • T) ≤ ENNReal.ofReal |a| * driftTensorNorm r h T := by
  refine iSup_le fun I => iSup_le fun w => iSup_le fun hw => ?_
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, mul_left_comm _ |a|,
    ENNReal.ofReal_mul (abs_nonneg _)]
  exact mul_le_mul_of_nonneg_left
    (le_iSup_of_le I (le_iSup_of_le w (le_iSup_of_le hw le_rfl))) zero_le

theorem tensor_smul_local {d m : ℕ} {h : ℝ} {T : DriftTensor d Lattice m}
    (hT : IsDriftTensor h T) (a : ℝ) : IsDriftTensor h (a • T) := by
  refine ⟨(tensorNorm_smul_le _ _ _ _).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hT.1), ?_, ?_⟩
  · intro I
    obtain ⟨A, hA⟩ := hT.2.1 I
    exact ⟨a • A, fun w => by simp only [Pi.smul_apply, hA, smul_apply]⟩
  · intro x I w
    exact congrArg (a * ·) (hT.2.2 x I w)

theorem tensor_add_local {d m : ℕ} {h : ℝ} {T T' : DriftTensor d Lattice m}
    (hT : IsDriftTensor h T) (hT' : IsDriftTensor h T') : IsDriftTensor h (T + T') := by
  refine ⟨(tensorNorm_add_le _ _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hT.1,hT'.1⟩), ?_, ?_⟩
  · intro I
    obtain ⟨A, hA⟩ := hT.2.1 I
    obtain ⟨B, hB⟩ := hT'.2.1 I
    exact ⟨A+B, fun w => by simp only [Pi.add_apply, hA, hB, add_apply]⟩
  · intro x I w
    exact congrArg₂ (· + ·) (hT.2.2 x I w) (hT'.2.2 x I w)

theorem tensor_sum_local {d m : ℕ} {h : ℝ} {J : Type} (S : Finset J)
    (T : J → DriftTensor d Lattice m) (hT : ∀ j ∈ S, IsDriftTensor h (T j)) :
    IsDriftTensor h (∑ j ∈ S, T j) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨by simp [driftTensorNorm], fun _ => ⟨0, by simp⟩, by simp⟩
  | insert j S hj ih =>
    rw [Finset.sum_insert hj]
    exact tensor_add_local (hT j (Finset.mem_insert_self _ _))
      (ih fun k hk => hT k (Finset.mem_insert_of_mem hk))

theorem tensorNorm_sum_le {d m : ℕ} {X J : Type} (r : X → X → ℝ) (h : ℝ)
    (S : Finset J) (T : J → DriftTensor d X m) :
    driftTensorNorm r h (∑ j ∈ S, T j) ≤ ∑ j ∈ S, driftTensorNorm r h (T j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (tensorNorm_add_le _ _ _ _).trans (add_le_add le_rfl ih)

theorem scalar_sum_weighted {h : ℝ} {J : Type} (S : Finset J)
    (k : J → Lattice → ℝ)
    (hk : ∀ j ∈ S, Summable (fun x => |k j x| * Real.exp (h * latticeSize x))) :
    Summable (fun x => |(∑ j ∈ S, k j) x| * Real.exp (h * latticeSize x)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.sum_insert hj]
    exact scalar_weighted_add (hk j (Finset.mem_insert_self _ _))
      (ih fun k' hk' => hk k' (Finset.mem_insert_of_mem hk'))

theorem stripNorm_sum_le {h : ℝ} (hh : 0 < h) {J : Type} (S : Finset J)
    (k : J → Lattice → ℝ)
    (hk : ∀ j ∈ S, Summable (fun x => |k j x| * Real.exp (h * latticeSize x)))
    (he : ∀ j ∈ S, ∀ x, k j (-x) = k j x) :
    driftStripNorm (∑ j ∈ S, k j) h ≤ ∑ j ∈ S, driftStripNorm (k j) h := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [driftStripNorm, driftStripSymbol]
  | insert j S hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    refine (stripNorm_add_le hh (hk j (Finset.mem_insert_self _ _))
      (scalar_sum_weighted S k fun l hl => hk l (Finset.mem_insert_of_mem hl))
      (he j (Finset.mem_insert_self _ _)) ?_).trans (add_le_add le_rfl
        (ih (fun l hl => hk l (Finset.mem_insert_of_mem hl))
          (fun l hl => he l (Finset.mem_insert_of_mem hl))))
    intro x
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun l hl => he l (Finset.mem_insert_of_mem hl) x

/-- Weighted sum of absolute values in finitely many input coordinates. -/
@[expose] def coordinateBudget {J : Type} [Fintype J] (B : J → ℝ)
    (hB : ∀ j, 0 ≤ B j) : Seminorm ℝ (J → ℝ) :=
  Seminorm.of (fun u => ∑ j, B j * |u j|)
    (fun u v => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => by
        simp only [Pi.add_apply, ← mul_add]
        exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (hB j))
    (fun a u => by
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, Real.norm_eq_abs, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring)

end SigmaModel.DriftMapOneStepBounds
