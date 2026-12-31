module

public import SigmaModel.Proofs.Drift.MapMatching.VertexFamily
import all SigmaModel.Proofs.Drift.MapMatching.LocalVertex
import SigmaModel.Proofs.Drift.PlaneMap.TensorLimit

/-!
# Localization of a vertex family, L2275

Exponential diameter weights on the label patterns dominate the entries
of their translation sums.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapMatching

noncomputable section

variable {R J : Type} [Fintype J] [Nonempty J]

/-- Diameter of a finite pattern of lattice labels. -/
def vertexDiameter (η : J → Lattice) : ℝ := ⨆ x, ⨆ y, euclNorm (η y - η x)

theorem vertexDiameter_nonneg (η : J → Lattice) : 0 ≤ vertexDiameter η := by
  let j : J := Classical.choice inferInstance
  exact (Real.sqrt_nonneg _).trans
    ((Finite.le_ciSup (fun y => euclNorm (η y-η j)) j).trans
      (Finite.le_ciSup (fun x => ⨆ y, euclNorm (η y-η x)) j))

private theorem vertex_weighted_entry {d m : ℕ} (η : J → Lattice)
    (D : DriftTensor d J (m+1)) {h C : ℝ} (hh : 0 ≤ h)
    (hD : ∀ U w, (∀ i, ‖w i‖ ≤ 1) → |D U w| ≤ C)
    (I : Fin (m+1) → Lattice) (w : Fin (m+1) → Amb d)
    (hw : ∀ i, ‖w i‖ ≤ 1) :
    Real.exp (h * ⨆ i, ⨆ j, euclNorm (I j-I i)) * |localVertexTensor η D I w| ≤
      (Fintype.card (Fin (m+1) → J) : ℝ) * C * Real.exp (h * vertexDiameter η) := by
  classical
  let W := Real.exp (h * ⨆ i, ⨆ j, euclNorm (I j-I i))
  have hC : 0 ≤ C := (abs_nonneg _).trans (hD (fun _ => Classical.choice inferInstance)
    w hw)
  have he (U : Fin (m+1) → J) :
      W * |if ∀ i, I i-I 0 = η (U i)-η (U 0) then D U w else 0| ≤
        C * Real.exp (h * vertexDiameter η) := by
    by_cases hu : ∀ i, I i-I 0 = η (U i)-η (U 0)
    · rw [ite_eq_left hu]
      have hdiam : (⨆ i, ⨆ j, euclNorm (I j-I i)) ≤ vertexDiameter η := by
        apply ciSup_le
        intro i
        apply ciSup_le
        intro j
        have hrel : I j-I i = η (U j)-η (U i) := by
          calc
            _ = I j-I 0 - (I i-I 0) := by abel
            _ = _ := by rw [hu j, hu i]; abel
        rw [hrel]
        exact (Finite.le_ciSup (fun y => euclNorm (η y-η (U i))) (U j)).trans
          (Finite.le_ciSup (fun x => ⨆ y, euclNorm (η y-η x)) (U i))
      calc
        _ ≤ Real.exp (h * vertexDiameter η) * C :=
          mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdiam hh))
            (hD U w hw) (abs_nonneg _) (Real.exp_nonneg _)
        _ = _ := mul_comm _ _
    · rw [ite_eq_right hu, abs_zero, mul_zero]
      positivity
  unfold localVertexTensor
  calc
    _ ≤ W * ∑ U : Fin (m+1) → J,
        |if ∀ i, I i-I 0 = η (U i)-η (U 0) then D U w else 0| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (Real.exp_nonneg _)
    _ ≤ (Fintype.card (Fin (m+1) → J) : ℝ) * C * Real.exp (h * vertexDiameter η) := by
      rw [Finset.mul_sum]
      calc
        _ ≤ ∑ _U : Fin (m+1) → J, C * Real.exp (h * vertexDiameter η) :=
          Finset.sum_le_sum fun U _ => he U
        _ = _ := by simp [mul_assoc]

/-- Weighted summability of label patterns yields a localized entry tensor. -/
theorem vertex_family_local {d m : ℕ} (a : R → ℝ) (η : R → J → Lattice)
    (D : DriftTensor d J (m+1)) {h : ℝ} (hh : 0 ≤ h)
    (ha : Summable fun r => |a r| * Real.exp (h * vertexDiameter (η r)))
    (hD : ∀ U, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin (m+1) => Amb d) ℝ,
      ∀ w, D U w = A w) :
    IsDriftTensor h (vertexFamilyTensor a η D) := by
  classical
  choose A hA using hD
  let C := ∑ U, ‖A U‖
  let B := (Fintype.card (Fin (m+1) → J) : ℝ) * C
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hB : 0 ≤ B := by positivity
  have hAbs : Summable (fun r => |a r|) := ha.of_nonneg_of_le (fun _ => abs_nonneg _) fun r =>
    le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp
      (mul_nonneg hh (vertexDiameter_nonneg _)))
  have hD' (U : Fin (m+1) → J) (w : Fin (m+1) → Amb d) (hw : ∀ i, ‖w i‖ ≤ 1) :
      |D U w| ≤ C := by
    rw [hA, ← Real.norm_eq_abs]
    have h := (A U).le_opNorm_mul_prod_of_le (b := fun _ => 1) hw
    simp only [Finset.prod_const_one, mul_one] at h
    exact h.trans (Finset.single_le_sum (f := fun U => ‖A U‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ U))
  refine ⟨?_, ?_, ?_⟩
  · refine lt_of_le_of_lt (b := ENNReal.ofReal
      (B * ∑' r, |a r| * Real.exp (h * vertexDiameter (η r)))) ?_ ENNReal.ofReal_lt_top
    apply iSup_le
    intro I
    apply iSup_le
    intro w
    apply iSup_le
    intro hw
    apply ENNReal.ofReal_le_ofReal
    let W := Real.exp (h * ⨆ i, ⨆ j, euclNorm (I j-I i))
    have hs := vertex_family_summable a hAbs η D I w
    have hsumAbs : Summable (fun r => |a r * localVertexTensor (η r) D I w|) := hs.abs
    have hnorm : |∑' r, a r * localVertexTensor (η r) D I w| ≤
        ∑' r, |a r * localVertexTensor (η r) D I w| := by
      simpa only [Real.norm_eq_abs] using
        (norm_tsum_le_tsum_norm (f := fun r => a r * localVertexTensor (η r) D I w)
          (by simpa only [Real.norm_eq_abs] using hsumAbs))
    calc
      _ ≤ W * (∑' r, |a r * localVertexTensor (η r) D I w|) :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = ∑' r, W * |a r * localVertexTensor (η r) D I w| := (tsum_mul_left).symm
      _ ≤ ∑' r, B * (|a r| * Real.exp (h * vertexDiameter (η r))) := by
        apply (hsumAbs.mul_left W).tsum_le_tsum _ (ha.mul_left B)
        intro r
        rw [abs_mul, ← mul_left_comm]
        exact (mul_le_mul_of_nonneg_left (vertex_weighted_entry _ _ hh hD' I w hw)
          (abs_nonneg _)).trans_eq (by dsimp [B]; ring)
      _ = B * ∑' r, |a r| * Real.exp (h * vertexDiameter (η r)) := tsum_mul_left
  · intro I
    let L (r : R) := a r • ∑ U : Fin (m+1) → J,
      if ∀ i, I i - I 0 = η r (U i) - η r (U 0) then A U else 0
    have hL (r : R) : ‖L r‖ ≤ |a r| * C := by
      simp only [L, norm_smul, Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun U _ => by split_ifs <;> simp)
    have hs : Summable L := Summable.of_norm
      ((hAbs.mul_right C).of_nonneg_of_le (fun _ => norm_nonneg _) hL)
    refine ⟨∑' r, L r, fun w => ?_⟩
    rw [ContinuousMultilinearMap.tsum_eval hs]
    apply tsum_congr
    intro r
    simp only [L, localVertexTensor, smul_apply, sum_apply, smul_eq_mul, hA]
    congr 1
    apply Finset.sum_congr rfl
    intro U _
    split_ifs <;> simp
  · intro x I w
    unfold vertexFamilyTensor
    exact tsum_congr fun r => congrArg (a r * ·) (localVertex_translate (η r) D x I w)

end
end SigmaModel.DriftMapMatching
