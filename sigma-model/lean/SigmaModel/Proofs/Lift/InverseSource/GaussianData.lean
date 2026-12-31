module

public import SigmaModel.Proofs.Lift.InverseSource.LinearBounds
public import SigmaModel.Proofs.Lift.InverseSource.Spectrum
public import SigmaModel.Proofs.Tools.AngleGrowth.Factor

/-!
# Covariance, mean and sample comparison jets

L3958–L3967 and L4036–L4039. The perturbation of the precision and linear
term preserves its small factor after the finite covariance polynomial
and matrix action. All powers are fixed before the inverse order.
-/

public section

open scoped Matrix Matrix.Norms.Elementwise

namespace SigmaModel.LiftInverseSource

open Bg LiftFlatScore Tools

noncomputable section

/-- Pointwise two-jet comparison of Gaussian data with a constant precision
and a varying affine mean. The coordinate count and jet size enter only
through a fixed polynomial. -/
theorem gaussian_data_jets (c C : ℝ) (hc : 0 < c) (hcC : c ≤ C) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
      {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (s T η : ℝ) (H : E → Matrix I I ℝ) (H₀ : Matrix I I ℝ)
      (l l₀ : E → I → ℝ) (w : E), 1 ≤ T → 0 ≤ η → η ≤ 1 →
      MatrixInSpectralInterval c C (H w) → MatrixInSpectralInterval c C H₀ →
      JetAt 2 H w T → JetAt 2 (fun _ => H₀) w T →
      JetAt 2 (fun y => H y - H₀) w (η * T) →
      JetAt 2 l w T → JetAt 2 l₀ w T → JetAt 2 (fun y => l y - l₀ y) w (η * T) →
      let P := fun y => liftGaussianCov s C (H y)
      let P₀ := liftGaussianCov s C H₀
      let m := fun y => liftGaussianMean (P y) (l y)
      let m₀ := fun y => liftGaussianMean P₀ (l₀ y)
      let R := fun y => gaussianSampleFactor c⁻¹ (P y)
      let W := ((Fintype.card I : ℝ) ^ 2 * T)
      JetAt 2 P w (K * W ^ 8) ∧ JetAt 2 (fun _ => P₀) w (K * W ^ 8) ∧
      JetAt 2 (fun y => P y - P₀) w (η * K * W ^ 8) ∧
      JetAt 2 m w (K * W ^ 8) ∧ JetAt 2 m₀ w (K * W ^ 8) ∧
      JetAt 2 (fun y => m y - m₀ y) w (η * K * W ^ 8) ∧
      JetAt 2 R w (K * W ^ 8) := by
  obtain ⟨Kc, hKc, hcmp⟩ := covariance_matrix_compare c C hc hcC 2
  have hC := hc.trans_le hcC
  have hc' : 0 < C⁻¹ := inv_pos.mpr hC
  have hC' : C⁻¹ ≤ c⁻¹ := inv_anti₀ hc hcC
  obtain ⟨Kr, hKr, hroot⟩ := gaussianSampleFactor_matrix_jet hc' hC' 2
  let B := 1 + Kc + c⁻¹
  let K := B + 4 * B + Kr * B ^ 2
  have hB : 1 ≤ B := by dsimp [B]; linarith [inv_pos.mpr hc]
  have hK : 1 ≤ K := by dsimp [K]; nlinarith [mul_nonneg hKr.le (sq_nonneg B)]
  refine ⟨K, hK, ?_⟩
  intro I _ _ _ E _ _ s T η H H₀ l l₀ w hT hη hη₁ hH hH₀ hHj hH₀j hHd hl hl₀ hld
    P P₀ m m₀ R W
  let N : ℝ := Fintype.card I
  have hN : 1 ≤ N := by
    dsimp [N]
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Fintype.card_ne_zero : Fintype.card I ≠ 0))
  have hN₂ : N ≤ N ^ 2 := le_self_pow₀ hN (by decide)
  have hW : 1 ≤ W := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hN) hT
  have hNW : N ≤ W := hN₂.trans (le_mul_of_one_le_right (by positivity) hT)
  have hTW : T ≤ W := le_mul_of_one_le_left (zero_le_one.trans hT) (one_le_pow₀ hN)
  have hW₀ : 0 ≤ W := zero_le_one.trans hW
  have hWd : N ^ 2 ≤ W := le_mul_of_one_le_right (by positivity) hT
  have hPd : JetAt 2 (fun y => P y - P₀) w (η * Kc * W ^ 3) := by
    refine (hcmp s T (η * T) H (fun _ => H₀) w hT hH hH₀ hHj hH₀j hHd).mono ?_
    change Kc * W ^ 2 * (N ^ 2 * (η * T)) ≤ η * Kc * W ^ 3
    dsimp [W, N]
    ring_nf
    exact le_rfl
  have hPs := covariance_spectrum hc hcC (H w) hH s
  have hP₀s := covariance_spectrum hc hcC H₀ hH₀ s
  have hP₀v : ‖P₀‖ ≤ c⁻¹ := spectral_entry_norm hc' hC' _ hP₀s
  have hP₀j := (JetAt.const 2 P₀ w).mono hP₀v
  have hPj : JetAt 2 P w (B * W ^ 3) := by
    refine ((hPd.add hP₀j).mono ?_).congr (Filter.Eventually.of_forall fun y => by simp)
    have h₁ : η * Kc * W ^ 3 ≤ Kc * W ^ 3 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hη₁) (mul_nonneg hKc.le (pow_nonneg hW₀ 3))]
    have h₂ : c⁻¹ ≤ c⁻¹ * W ^ 3 :=
      le_mul_of_one_le_right (inv_nonneg.mpr hc.le) (one_le_pow₀ hW)
    dsimp [B]
    nlinarith
  have hP₀j' : JetAt 2 (fun _ => P₀) w (B * W ^ 3) := by
    refine hP₀j.mono ((le_mul_of_one_le_right (inv_nonneg.mpr hc.le)
      (one_le_pow₀ (n := 3) hW)).trans ?_)
    dsimp [B]
    gcongr
    linarith
  have hm : JetAt 2 m w (4 * B * W ^ 5) := by
    have h := (mulVec_jet hPj hl).smul (-1)
    refine (h.mono ?_).congr (Filter.Eventually.of_forall fun y => by
      simp [m, liftGaussianMean, neg_smul])
    simp only [norm_neg, norm_one, one_mul]
    calc
      _ ≤ 4 * W * (B * W ^ 3) * W := by gcongr; norm_num
      _ = _ := by ring
  have hm₀ : JetAt 2 m₀ w (4 * B * W ^ 5) := by
    have h := (mulVec_jet hP₀j' hl₀).smul (-1)
    refine (h.mono ?_).congr (Filter.Eventually.of_forall fun y => by
      simp [m₀, liftGaussianMean, neg_smul])
    simp only [norm_neg, norm_one, one_mul]
    calc
      _ ≤ 4 * W * (B * W ^ 3) * W := by gcongr; norm_num
      _ = _ := by ring
  have hmd : JetAt 2 (fun y => m y - m₀ y) w (η * (4 * B) * W ^ 5) := by
    have h := ((mulVec_jet hPd hl).add (mulVec_jet hP₀j hld)).smul (-1)
    refine (h.mono ?_).congr ?_
    · simp only [norm_neg, norm_one, one_mul]
      calc
        _ ≤ 4 * W * (η * Kc * W ^ 3) * W + 4 * W * c⁻¹ * (η * W) := by gcongr <;> norm_num
        _ ≤ 4 * W * (η * Kc * W ^ 3) * W +
            4 * W * (c⁻¹ * W ^ 3) * (η * W) := by
          gcongr
          exact le_mul_of_one_le_right (inv_nonneg.mpr hc.le) (one_le_pow₀ hW)
        _ = 4 * η * (Kc + c⁻¹) * W ^ 5 := by ring
        _ ≤ _ := by dsimp [B]; nlinarith [mul_nonneg hη (pow_nonneg hW₀ 5)]
    · exact Filter.Eventually.of_forall fun y => by
        dsimp [m, m₀, liftGaussianMean]
        rw [Matrix.sub_mulVec, Matrix.mulVec_sub, neg_smul]
        simp
        abel
  have hR : JetAt 2 R w (Kr * B ^ 2 * W ^ 8) := by
    refine (hroot P w (B * W ^ 3) (one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hW))
      hPs hPj).mono ?_
    calc
      _ ≤ Kr * (W * (B * W ^ 3)) ^ 2 := by gcongr
      _ = _ := by ring
  have hKB : B ≤ K := by dsimp [K]; linarith [mul_nonneg hKr.le (sq_nonneg B)]
  have hK4 : 4 * B ≤ K := by dsimp [K]; linarith [mul_nonneg hKr.le (sq_nonneg B)]
  have hKr' : Kr * B ^ 2 ≤ K := by dsimp [K]; linarith
  have hKc' : Kc ≤ K := by dsimp [K, B]; linarith
  refine ⟨hPj.mono ?_, hP₀j'.mono ?_, hPd.mono ?_, hm.mono ?_, hm₀.mono ?_,
    hmd.mono ?_, hR.mono ?_⟩ <;> gcongr <;> norm_num

end

end SigmaModel.LiftInverseSource

