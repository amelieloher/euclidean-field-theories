module

public import SigmaModel.Proofs.Spin.Prediction.Basic
public import SigmaModel.Proofs.Spin.Prediction.InductionBounds
public import SigmaModel.Proofs.Spin.Cutoff.Closed.SpinCutoff
public import SigmaModel.Proofs.Spin.Linear.Window
public import SigmaModel.Proofs.Bg.Gauss.Cutoff.FlatCutoff

/-!
# Global bounds on the final test
L3406–L3416 and L3535. The logarithmic loss belongs to the cutoff remainder.
-/

public section

namespace SigmaModel.SpinPredictionBounds

open Bg SpinContraction
open scoped ENNReal

theorem cutoff_bounds (n l : ℕ) (hn : 3 ≤ n) (hl : 1 ≤ l) (J C₀ : ℝ)
    (hJ : 1 ≤ J) (hC₀ : 0 < C₀) :
    ∃ C b₀ : ℝ, ∃ K : ℕ, 0 < C ∧ 1 < b₀ ∧
    ∀ b ≥ b₀, ∀ o : Lattice,
      let S := spinWindow o (spinRadius 1 b)
      ∀ Y : S, Y.1 = o → ∀ R : (S → Amb n) → Tensor n l,
        SpinTestNear b R → SpinEquivariant R → (∀ e : Sph n, R (fun _ => e) = 0) →
        spinSemi Y b J 6 R ≤ ENNReal.ofReal (C₀ * spinNoise b ^ 3) →
        let F := fun q => spinChordCutoff (descendingCutoff 1 2) b q • R q
        (∃ U : Set (S → Amb n), IsOpen U ∧ ContDiffOn ℝ 1 F U ∧
          ∀ q : Config S n, ambientConfig q ∈ U) ∧
        ∀ q : Config S n, ‖F (ambientConfig q)‖ ≤ C * spinNoise b ^ 3 * (1 + Real.log b) ^ K ∧
          ∀ y : S, spinSiteDeriv F q y ≤
            ENNReal.ofReal (C * spinNoise b ^ 2 * (1 + Real.log b) ^ K) := by
  obtain ⟨_, _, H⟩ := RescaledCutoff.proof 1
  obtain ⟨hχ, hr, h₁, h₂, _⟩ := H 1 2 (by norm_num)
  obtain ⟨C, b₀, K, hC, hb₀, hcut⟩ := SpinCutoff.proof n l 6 hn hl _ hχ hr h₁ h₂ J hJ
  refine ⟨C * C₀, b₀, K, by positivity, hb₀, ?_⟩
  intro b hb o S Y hY R hR he hA hsemi F
  obtain ⟨hcont, hbound⟩ := hcut b hb o Y hY R hR he hA
  have hg : 0 < spinNoise b := inv_pos.mpr (Real.sqrt_pos.mpr (by linarith [hb₀]))
  have hlog : 0 ≤ 1 + Real.log b := by linarith [Real.log_nonneg (by linarith [hb₀] : 1 ≤ b)]
  refine ⟨hcont, fun q => ?_⟩
  have h := (hbound q).trans (mul_le_mul_right hsemi _)
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ C * (1 + Real.log b) ^ K)] at h
  have hv : ENNReal.ofReal ‖F (ambientConfig q)‖ ≤
      ENNReal.ofReal ((C * C₀) * spinNoise b ^ 3 * (1 + Real.log b) ^ K) := by
    exact (le_self_add.trans h).trans (ENNReal.ofReal_le_ofReal (by ring_nf; rfl))
  refine ⟨(ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hv, fun y => ?_⟩
  have hsum : ENNReal.ofReal (spinNoise b) * spinSiteDeriv F q y ≤
      ENNReal.ofReal (C * (1 + Real.log b) ^ K * (C₀ * spinNoise b ^ 3)) := by
    exact ((mul_le_mul_right (Finset.single_le_sum
      (fun z _ => (show 0 ≤ spinSiteDeriv F q z from zero_le))
      (Finset.mem_univ y)) _).trans le_add_self).trans h
  have heq : ENNReal.ofReal (C * (1 + Real.log b) ^ K * (C₀ * spinNoise b ^ 3)) =
      ENNReal.ofReal (spinNoise b) *
        ENNReal.ofReal ((C * C₀) * spinNoise b ^ 2 * (1 + Real.log b) ^ K) := by
    rw [← ENNReal.ofReal_mul hg.le]
    congr 1
    ring
  rw [heq] at hsum
  exact (ENNReal.mul_le_mul_iff_right (ne_of_gt (ENNReal.ofReal_pos.mpr hg))
    ENNReal.ofReal_ne_top).1 hsum

/-- Exponential derivative localization fits the polynomial profile. -/
theorem decay_exp (c : ℝ) (hc : 0 < c) :
    ∃ D : ℝ, 0 < D ∧ ∀ t ≥ 0, Real.exp (-c * t) ≤ D * spinDecay t := by
  refine ⟨Real.exp c * ((Nat.factorial 10 : ℝ) / c ^ 10), by positivity, ?_⟩
  intro t ht
  have h := Real.pow_div_factorial_le_exp (c * (1+t)) (by positivity) 10
  have hpow : (1+t)^10 ≤ ((Nat.factorial 10 : ℝ) / c ^ 10) *
      Real.exp (c * (1+t)) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (pow_pos hc _)).2
    rw [mul_pow] at h
    have H := (div_le_iff₀ (by positivity : 0 < (Nat.factorial 10 : ℝ))).1 h
    nlinarith only [H]
  unfold spinDecay
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity : 0 < (1+t)^10)).2
  refine (mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg _)).trans_eq ?_
  calc
    _ = ((Nat.factorial 10 : ℝ) / c ^ 10) *
        (Real.exp (-c * t) * Real.exp (c * (1+t))) := by ring
    _ = _ := by rw [← Real.exp_add, show -c*t + c*(1+t) = c by ring]; ring

theorem site_add_le {S : Finset Lattice} {n l : ℕ} (q : Config S n)
    (G R : (S → Amb n) → Tensor n l)
    (hG : DifferentiableAt ℝ G (ambientConfig q))
    (hR : DifferentiableAt ℝ R (ambientConfig q)) (y : S) :
    spinSiteDeriv (G + R) q y ≤ spinSiteDeriv G q y + spinSiteDeriv R q y := by
  unfold spinSiteDeriv
  refine iSup_le fun v => iSup_le fun hv => iSup_le fun htan => ?_
  rw [fderiv_add hG hR, add_apply]
  refine (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans ?_
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact add_le_add (le_iSup_of_le v (le_iSup_of_le hv (le_iSup_of_le htan le_rfl)))
    (le_iSup_of_le v (le_iSup_of_le hv (le_iSup_of_le htan le_rfl)))

theorem noise_decay_uniform (K : ℕ) :
    ∃ b₀ : ℝ, 1 < b₀ ∧ ∀ b ≥ b₀, ∀ o : Lattice, ∀ y : spinWindow o (spinRadius 1 b),
      spinNoise b ^ 2 * (1 + Real.log b) ^ K ≤ spinDecay (euclNorm (y.1 - o)) := by
  obtain ⟨b₀, hb₀, H⟩ := SpinLinearBounds.eventual_noise_log_pow_small (K + 100)
    (ε := (2 ^ K * 5 ^ (10 : ℕ))⁻¹) (by positivity)
  refine ⟨b₀, hb₀, fun b hb o y => ?_⟩
  obtain ⟨hlog, hsmall⟩ := H b hb
  have hg : 0 < spinNoise b := inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hg₁ : spinNoise b ≤ 1 := by
    unfold spinNoise
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith))
  have hr := SpinLinearBounds.radius_le_of_log_ge_one hlog
  have hyd := SpinLinearBounds.window_distance y
  have hdt : 1 + euclNorm (y.1-o) ≤ 5 * Real.log b ^ 10 := by
    have hpow : 1 ≤ Real.log b ^ 10 := one_le_pow₀ hlog
    linarith
  have hd₀ : 0 ≤ euclNorm (y.1-o) := Real.sqrt_nonneg _
  unfold spinDecay
  rw [← one_div, le_div_iff₀ (by positivity : 0 < (1 + euclNorm (y.1 - o)) ^ 10)]
  calc
    _ ≤ (spinNoise b * 1) * (2 * Real.log b)^K * (5 * Real.log b^10)^10 := by
      rw [pow_two]
      gcongr
      linarith
    _ = (2 ^ K * 5 ^ (10 : ℕ)) * (spinNoise b * Real.log b ^ (K + 100)) := by
      rw [mul_pow, mul_pow, ← pow_mul, pow_add]
      norm_num
      ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ (2 : ℝ)^K * 5^10)
      simpa only [mul_inv_cancel₀ (by positivity : (2 : ℝ)^K * 5^10 ≠ 0)] using h

end SigmaModel.SpinPredictionBounds
