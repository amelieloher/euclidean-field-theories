module

public import Phi44Eps.Proofs.S7.Coupling.Kernel

/-!
# Testing the remainders against the contact kernel

The Lipschitz and bounded Lipschitz norms of paper lines 1911–1917 control
the contact pairings in lines 2032 and 2044.
-/

public section

open Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.Coupling

private theorem scaledSite_sub_test (R : ℝ) (x y : Site) :
    scaledSite R (x - y) = scaledSite R x - scaledSite R y := by
  ext i
  simp [scaledSite, siteToSpace, mul_sub]

private theorem isLipschitzTest_neg {m : ℕ} {f : (Fin m → Space) → ℝ} (hf : IsLipschitzTest f) :
    IsLipschitzTest (fun z => -f z) := by
  refine ⟨fun z c => congrArg Neg.neg (hf.1 z c), fun z z' => ?_⟩
  simpa only [neg_sub_neg, abs_sub_comm (f z') (f z)] using hf.2 z z'

private theorem contact_test {D : NNReal} (hD : 0 < D) {f : Space → ℝ}
    (hL : LipschitzWith D f) (hf : ∀ z, |f z| ≤ (D : ℝ)) {m : ℕ}
    (i j : Fin m) (hij : i ≠ j) :
    let T := fun z : Fin m → Space => f (z i - z j) / (D : ℝ)
    IsLipschitzTest T ∧ ∀ z, |T z| ≤ 1 := by
  have hD' : 0 < (D : ℝ) := hD
  constructor
  · constructor
    · intro z c
      simp only [add_sub_add_right_eq_sub]
    · intro z z'
      change |f (z i - z j) / (D : ℝ) - f (z' i - z' j) / (D : ℝ)| ≤ _
      rw [← sub_div, abs_div, abs_of_pos hD', div_le_iff₀ hD']
      have h := hL.dist_le_mul (z i - z j) (z' i - z' j)
      rw [Real.dist_eq, dist_eq_norm] at h
      refine h.trans ?_
      have he : z i - z j - (z' i - z' j) = (z i - z' i) - (z j - z' j) := by abel
      rw [he, mul_comm _ (D : ℝ)]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le (z i - z' i) (z j - z' j)).trans ?_) hD'.le
      calc
        ‖z i - z' i‖ + ‖z j - z' j‖ = ∑ n ∈ ({i, j} : Finset (Fin m)), ‖z n - z' n‖ :=
          (sum_pair (f := fun n => ‖z n - z' n‖) hij).symm
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun n _ _ => norm_nonneg _
  · intro z
    change |f (z i - z j) / (D : ℝ)| ≤ 1
    rw [abs_div, abs_of_pos hD', div_le_one hD']
    exact hf _

/-- A contact estimate when the relevant class of normalized tests is bounded. -/
theorem abs_contact_le {R : ℝ} {D : NNReal} (hD : 0 < D) {f : Space → ℝ}
    (hL : LipschitzWith D f) (hf : ∀ z, |f z| ≤ (D : ℝ))
    (hEq : ∀ x, f (scaledSite R x) = scaledKernel R x) {m : ℕ}
    (w : (Fin m → Site) → ℝ) (i j : Fin m) (hij : i ≠ j) {B : ℝ} (hB : 0 ≤ B)
    (hbound : (lipNorm R w ≤ ENNReal.ofReal B) ∨ (blNorm R w ≤ ENNReal.ofReal B)) :
    |∑' x : PinnedFamily Site m, scaledKernel R (x.1 i - x.1 j) * w x.1| ≤ (D : ℝ) * B := by
  let T (z : Fin m → Space) := f (z i - z j) / (D : ℝ)
  obtain ⟨hT, hTb⟩ := contact_test hD hL hf i j hij
  have htest (F : (Fin m → Space) → ℝ) (hF : IsLipschitzTest F) (hFb : ∀ z, |F z| ≤ 1) :
      shapeIntegral R w F ≤ B := by
    apply (ENNReal.ofReal_le_ofReal_iff hB).mp
    rcases hbound with h | h
    · exact (le_iSup_of_le F (le_iSup_of_le hF le_rfl) : _ ≤ lipNorm R w).trans h
    · exact (le_iSup_of_le F (le_iSup_of_le ⟨hF, hFb⟩ le_rfl) : _ ≤ blNorm R w).trans h
  have hneg : shapeIntegral R w (fun z => -T z) = -shapeIntegral R w T := by
    simp only [shapeIntegral, mul_neg, tsum_neg]
  have hN := htest (fun z => -T z) (isLipschitzTest_neg hT)
    (fun z => by simpa only [abs_neg] using hTb z)
  rw [hneg] at hN
  have hI : |shapeIntegral R w T| ≤ B :=
    abs_le.mpr ⟨neg_le.mp hN, htest T hT hTb⟩
  have hD' : 0 < (D : ℝ) := hD
  have he : (∑' x : PinnedFamily Site m, scaledKernel R (x.1 i - x.1 j) * w x.1) =
      (D : ℝ) * shapeIntegral R w T := by
    rw [shapeIntegral, ← tsum_mul_left]
    refine tsum_congr fun x => ?_
    dsimp only [T]
    rw [← scaledSite_sub_test, hEq]
    field_simp [hD'.ne']
  rw [he, abs_mul, abs_of_pos hD']
  exact mul_le_mul_of_nonneg_left hI hD'.le

end Phi44Eps.Proofs.Coupling
