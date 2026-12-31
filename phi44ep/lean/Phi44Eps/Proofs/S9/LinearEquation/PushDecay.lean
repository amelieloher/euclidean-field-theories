module

public import Phi44Eps.Proofs.S9.LinearEquation.Push
import Phi44Eps.Proofs.S9.BackwardPath.Extension
import Phi44Eps.Proofs.S9.Derivatives.Finite

/-!
# The decay of the weight of the forcing

Paper `paper/phi44eps.tex`, line 3272. The weight `pushWeight` decays exponentially, with constants that depend on the family and on the source. This is only used for the convergence of integrals.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.LinearEq

open KernelNorm BackPath

variable {K c : ℝ} {k : ℕ}

private theorem blur_le_tail (hK : 0 ≤ K) {c₁ : ℝ} (h0 : 0 ≤ c₁) (h1 : c₁ ≤ 1 / 2) (h2 : c₁ ≤ c) (γ : ℝ) (hk : 0 < k) (b : Fin k → Space) (z : Space) :
    blur K c γ (join b z) ≤ ENNReal.ofReal (K * (((1 / 2 : ℝ) ^ 3)⁻¹ * tailInt)) * tail c₁ (z - b ⟨0, hk⟩) := by
  have hT := tailInt_pos
  set p := b ⟨0, hk⟩ with hp
  rw [blur_join]
  have h3 (y : Space) : tail 1 (z - y) * cum K c γ (join b y) ≤ ENNReal.ofReal K * tail c₁ (z - p) * tail (1 / 2) (z - y) := by
    refine (mul_le_mul_right (cum_le_exp hK c γ _) _).trans ?_
    rw [tail, tail, tail, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hK, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_left_comm, mul_assoc K, ← Real.exp_add, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK
    have h4 : ‖p - y‖ ≤ configDiam (join b y) := dist_join_le b y ⟨0, hk⟩
    have h5 : ‖z - p‖ ≤ ‖z - y‖ + ‖p - y‖ := (norm_sub_le_norm_sub_add_norm_sub z y p).trans_eq (by rw [norm_sub_rev y p])
    have h6 := norm_nonneg (z - y)
    have h7 := norm_nonneg (p - y)
    have h8 := mul_le_mul_of_nonneg_left h5 h0
    have h9 := mul_le_mul_of_nonneg_right h1 h6
    have h10 := mul_le_mul_of_nonneg_right h2 h7
    have h11 := mul_le_mul_of_nonneg_left h4 (h0.trans h2)
    rw [mul_add] at h8
    linarith
  refine (lintegral_mono h3).trans ?_
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (tail_ne_top _ _)), lintegral_sub_left_eq_self (tail (1 / 2)) z, lintegral_tail (by norm_num), ENNReal.ofReal_mul hK]
  exact le_of_eq (by ring)

private theorem prod_tail_split {ca : ℝ} (hca : 0 < ca) (j : Fin k) (b : Fin k → Space) : ∏ s, tail ca (b s) ≤ (∏ s, tail (ca / 2) (b s)) * tail (ca / 2) (b j) := by
  have h (x : Space) : tail ca x = tail (ca / 2) x * tail (ca / 2) x := by
    rw [tail, tail, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  simp only [h]
  rw [prod_mul_distrib]
  refine mul_le_mul_right ?_ _
  rw [← mul_prod_erase univ (fun s => tail (ca / 2) (b s)) (mem_univ j)]
  exact mul_le_of_le_one_right' (prod_le_one fun s _ => tail_le_one (by linarith) _)

/-- **The weight decays exponentially.** -/
theorem exists_pushWeight_le (hK : 0 ≤ K) (hc : 0 < c) (γ : ℝ) (hk : 0 < k) {f : Space → ℝ} (hf : IsC2Source f) {a : Fin k → Space → ℝ} {q : Fin k → Space → Space → ℝ} (haq : IsFamily a q) :
    ∃ A c' : ℝ, 0 ≤ A ∧ 0 < c' ∧ ∀ z, pushWeight K c γ hk f a z ≤ ENNReal.ofReal (A * Real.exp (-(c' * ‖z‖))) := by
  obtain ⟨A, ca, hca, ha⟩ := haq.decay
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 40 := ⟨_, rfl⟩
  obtain ⟨P, hP, hPe⟩ := Derivatives.exists_pow_mul_exp_le (κ := ca / 4) (by linarith) n
  have hT := tailInt_pos
  let c₁ : ℝ := min (1 / 2) c
  let c₂ : ℝ := min c₁ (ca / 4)
  have hc₁ : 0 < c₁ := lt_min (by norm_num) hc
  have hc₂ : 0 < c₂ := lt_min hc₁ (by linarith)
  let j : Fin k := ⟨0, hk⟩
  let α₀ : ℝ := (1 + c2Amplitude f 0) ^ n
  have hα₀ : 0 ≤ α₀ := pow_nonneg (by linarith [c2Amplitude_nonneg f 0]) _
  let L : ℝ := K * (((1 / 2 : ℝ) ^ 3)⁻¹ * tailInt)
  have hL : 0 ≤ L := by positivity
  let T : ℝ := (((ca / 2) ^ 3)⁻¹ * tailInt) ^ k
  have hT0 : 0 ≤ T := by positivity
  refine ⟨|A| ^ k * α₀ * L * P * T, c₂, by positivity, hc₂, fun z => ?_⟩
  have h1 (b : Fin k → Space) : (∏ s, ENNReal.ofReal |a s (b s)|) * (firstAmp f hk b * blur K c γ (join b z)) ≤
      ENNReal.ofReal (|A| ^ k * α₀ * L * P * Real.exp (-(c₂ * ‖z‖))) * ∏ s, tail (ca / 2) (0 - b s) := by
    have h2 : ∏ s, ENNReal.ofReal |a s (b s)| ≤ ENNReal.ofReal (|A| ^ k) * ((∏ s, tail (ca / 2) (b s)) * tail (ca / 2) (b j)) := by
      refine le_trans (prod_le_prod (g := fun s => ENNReal.ofReal |A| * tail ca (b s)) fun s _ => ?_) ?_
      · rw [tail, ← ENNReal.ofReal_mul (abs_nonneg A)]
        exact ENNReal.ofReal_le_ofReal ((ha s (b s)).trans (mul_le_mul_of_nonneg_right (le_abs_self A) (Real.exp_pos _).le))
      · rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (abs_nonneg A)]
        exact mul_le_mul_right (prod_tail_split hca j b) _
    have h3 : firstAmp f hk b ≤ ENNReal.ofReal (α₀ * (1 + ‖b j‖) ^ n) := by
      rw [firstAmp, ← hn]
      refine ENNReal.ofReal_le_ofReal ?_
      have h4 := one_add_amplitude_shift hf (b j) 0
      rw [sub_zero] at h4
      refine (pow_le_pow_left₀ (by linarith [c2Amplitude_nonneg f (b j)]) h4 n).trans_eq ?_
      rw [mul_pow, mul_comm]
    have h5 := blur_le_tail (K := K) (c := c) hK hc₁.le (min_le_left _ _ : c₁ ≤ 1 / 2) (min_le_right _ _) γ hk b z
    have h6 : tail (ca / 2) (b j) * (ENNReal.ofReal (α₀ * (1 + ‖b j‖) ^ n) * tail c₁ (z - b j)) ≤ ENNReal.ofReal (α₀ * P * Real.exp (-(c₂ * ‖z‖))) := by
      have hnj := norm_nonneg (b j)
      have hW : 0 ≤ (1 + ‖b j‖) ^ n := pow_nonneg (by linarith) _
      rw [tail, tail, ← ENNReal.ofReal_mul (mul_nonneg hα₀ hW), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have h7 : Real.exp (-(ca / 2 * ‖b j‖)) * Real.exp (-(c₁ * ‖z - b j‖)) ≤ Real.exp (-(ca / 4 * ‖b j‖)) * Real.exp (-(c₂ * ‖z‖)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h8 : ‖z‖ ≤ ‖z - b j‖ + ‖b j‖ := by simpa using norm_add_le (z - b j) (b j)
        have h9 := mul_le_mul_of_nonneg_left h8 hc₂.le
        have h10 := mul_le_mul_of_nonneg_right (min_le_left c₁ (ca / 4)) (norm_nonneg (z - b j))
        have h11 := mul_le_mul_of_nonneg_right (min_le_right c₁ (ca / 4)) hnj
        change c₂ * _ ≤ _ at h10
        change c₂ * _ ≤ _ at h11
        linarith
      set W := (1 + ‖b j‖) ^ n
      have h12 : W * Real.exp (-(ca / 4 * ‖b j‖)) ≤ P := hPe _ hnj
      calc _ = α₀ * W * (Real.exp (-(ca / 2 * ‖b j‖)) * Real.exp (-(c₁ * ‖z - b j‖))) := by ring
        _ ≤ α₀ * W * (Real.exp (-(ca / 4 * ‖b j‖)) * Real.exp (-(c₂ * ‖z‖))) := mul_le_mul_of_nonneg_left h7 (mul_nonneg hα₀ hW)
        _ = α₀ * (W * Real.exp (-(ca / 4 * ‖b j‖))) * Real.exp (-(c₂ * ‖z‖)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h12 hα₀) (Real.exp_pos _).le
    have h13 (s : Fin k) : tail (ca / 2) (0 - b s) = tail (ca / 2) (b s) := by rw [tail, tail, zero_sub, norm_neg]
    simp only [h13]
    refine (mul_le_mul' h2 (mul_le_mul' h3 h5)).trans ?_
    set Q := ∏ s, tail (ca / 2) (b s)
    calc _ = ENNReal.ofReal (|A| ^ k) * ENNReal.ofReal L * Q * (tail (ca / 2) (b j) * (ENNReal.ofReal (α₀ * (1 + ‖b j‖) ^ n) * tail c₁ (z - b j))) := by ring
      _ ≤ ENNReal.ofReal (|A| ^ k) * ENNReal.ofReal L * Q * ENNReal.ofReal (α₀ * P * Real.exp (-(c₂ * ‖z‖))) := mul_le_mul_right h6 _
      _ = ENNReal.ofReal (|A| ^ k) * ENNReal.ofReal L * ENNReal.ofReal (α₀ * P * Real.exp (-(c₂ * ‖z‖))) * Q := by ring
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_prod_tail (half_pos hca) fun _ => 0, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by simp only [T]; ring))

end Phi44Eps.Proofs.LinearEq
