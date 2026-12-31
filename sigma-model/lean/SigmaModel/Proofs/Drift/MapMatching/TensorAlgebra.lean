module

public import SigmaModel.Defs.Drift.Map
import SigmaModel.Proofs.Drift.MapContraction.Norms

/-!
# Linear operations on localized chart tensors, L2182–L2192

Finite linear combinations preserve localization, and absolute folding
commutes with those linear combinations.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapMatching

theorem local_const_zero (d m : ℕ) (h : ℝ) :
    IsDriftTensor h (0 : DriftTensor d Lattice m) := by
  refine ⟨by simp [driftTensorNorm], fun I => ⟨0, fun w => rfl⟩, fun x I w => rfl⟩

theorem local_smul {d m : ℕ} {h : ℝ} {T : DriftTensor d Lattice m}
    (hT : IsDriftTensor h T) (a : ℝ) : IsDriftTensor h (a • T) := by
  let N := driftTensorNorm (fun x y => euclNorm (y-x)) h T
  let B := N.toReal
  have hB : N = ENNReal.ofReal B := (ENNReal.ofReal_toReal hT.1.ne).symm
  refine ⟨?_,?_,fun x I w => congrArg (a * ·) (hT.2.2 x I w)⟩
  · refine lt_of_le_of_lt (b := ENNReal.ofReal (|a| * B)) ?_ ENNReal.ofReal_lt_top
    refine iSup_le fun I => iSup_le fun w => iSup_le fun hw => ENNReal.ofReal_le_ofReal ?_
    have he : Real.exp (h * ⨆ i, ⨆ l, euclNorm (I l-I i)) * |T I w| ≤ B := by
      apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
      rw [← hB]
      exact le_iSup_of_le I (le_iSup_of_le w (le_iSup_of_le hw le_rfl))
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left he (abs_nonneg _)
  · intro I
    obtain ⟨A,hA⟩ := hT.2.1 I
    exact ⟨a • A, fun w => by rw [Pi.smul_apply, Pi.smul_apply, hA]; rfl⟩

theorem local_sum {d m : ℕ} {h : ℝ} {ι : Type*} (s : Finset ι)
    (T : ι → DriftTensor d Lattice m) (hT : ∀ i ∈ s, IsDriftTensor h (T i)) :
    IsDriftTensor h (∑ i ∈ s, T i) := by
  classical
  let B (i : ι) := (driftTensorNorm (fun x y => euclNorm (y-x)) h (T i)).toReal
  have hB (i : ι) (hi : i ∈ s) :
      driftTensorNorm (fun x y => euclNorm (y-x)) h (T i) = ENNReal.ofReal (B i) :=
    (ENNReal.ofReal_toReal (hT i hi).1.ne).symm
  refine ⟨?_,?_,?_⟩
  · refine lt_of_le_of_lt (b := ENNReal.ofReal (∑ i ∈ s, B i)) ?_ ENNReal.ofReal_lt_top
    refine iSup_le fun I => iSup_le fun w => iSup_le fun hw => ENNReal.ofReal_le_ofReal ?_
    let W := Real.exp (h * ⨆ i, ⨆ l, euclNorm (I l-I i))
    have he (i : ι) (hi : i ∈ s) : W * |T i I w| ≤ B i := by
      apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
      rw [← hB i hi]
      exact le_iSup_of_le I (le_iSup_of_le w (le_iSup_of_le hw le_rfl))
    simp only [Finset.sum_apply]
    change W * |∑ i ∈ s, T i I w| ≤ _
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum he
  · intro I
    let A (i : ι) : (Amb d) [×m]→L[ℝ] ℝ :=
      if hi : i ∈ s then ((hT i hi).2.1 I).choose else 0
    refine ⟨∑ i ∈ s, A i, fun w => ?_⟩
    simp only [Finset.sum_apply, sum_apply]
    exact Finset.sum_congr rfl fun i hi => by
      simpa only [A, dite_eq_left hi] using ((hT i hi).2.1 I).choose_spec w
  · intro x I w
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i hi => (hT i hi).2.2 x I w

theorem local_add {d m : ℕ} {h : ℝ} {T U : DriftTensor d Lattice m}
    (hT : IsDriftTensor h T) (hU : IsDriftTensor h U) : IsDriftTensor h (T+U) := by
  have H := local_sum Finset.univ (![T,U] : Fin 2 → DriftTensor d Lattice m)
    (fun i _ => by
      fin_cases i
      · exact hT
      · exact hU)
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using H

theorem fold_local_smul {d m : ℕ} {X : Type} [AddCommGroup X]
    (P : Periods X) (a : ℝ) (T : DriftTensor d Lattice (m+1)) :
    driftFoldTensor P (a • T) = a • driftFoldTensor P T := by
  funext I w
  unfold driftFoldTensor
  simp only [Pi.smul_apply, smul_eq_mul, tsum_mul_left]

theorem fold_local_sum {d m : ℕ} {X : Type} [AddCommGroup X] {ι : Type*}
    (P : Periods X) (s : Finset ι) (T : ι → DriftTensor d Lattice (m+1))
    {h : ℝ} (hh : 0 < h) (hT : ∀ i ∈ s, IsDriftTensor h (T i)) :
    driftFoldTensor P (∑ i ∈ s, T i) = ∑ i ∈ s, driftFoldTensor P (T i) := by
  funext I w
  unfold driftFoldTensor
  simp only [Finset.sum_apply]
  rw [Summable.tsum_finsetSum]
  intro i hi
  let e : (∀ a : Fin m, {z : Lattice // P.proj z = I a.succ}) → (Fin m → Lattice) :=
    fun z a => (z a).val
  have he : Function.Injective e := fun x y h => funext fun a => Subtype.ext (congrFun h a)
  exact (DriftMapContraction.summable_tensor_anchor hh (hT i hi) (P.lift (I 0)) w).of_abs
    |>.comp_injective he

theorem fold_local_add {d m : ℕ} {X : Type} [AddCommGroup X]
    (P : Periods X) {T U : DriftTensor d Lattice (m+1)} {h : ℝ}
    (hh : 0 < h) (hT : IsDriftTensor h T) (hU : IsDriftTensor h U) :
    driftFoldTensor P (T+U) = driftFoldTensor P T + driftFoldTensor P U := by
  have H := fold_local_sum P Finset.univ (![T,U] : Fin 2 → DriftTensor d Lattice (m+1)) hh
    (fun i _ => by
      fin_cases i
      · exact hT
      · exact hU)
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using H

end SigmaModel.DriftMapMatching

