module

public import SigmaModel.Statements.Exp.Scales

/-! Large-scale absorption for EnergyLowerAt (L1294–L1297). -/

public section

namespace SigmaModel.EnergyLowerAt

private theorem cut_floor (M : ℕ) (hM : 2000000 ≤ (M : ℝ)) :
    (M : ℝ) / 2000000 ≤ cutRange M := by
  have hm : 2000000 ≤ M := by exact_mod_cast hM
  have he : cutRange M = M / 1000000 := by
    unfold cutRange
    rw [Nat.div_div_eq_div_mul]
    norm_num
  have hn : M ≤ 2000000 * cutRange M := by
    rw [he]
    omega
  have hh : (M : ℝ) ≤ 2000000 * (cutRange M : ℝ) := by exact_mod_cast hn
  linarith

theorem cutoff_tail (X : StepData) {c K : ℝ}
    (hc : 0 < c) (hs : (0 : ℝ) < X.g.side)
    (hK : 1 ≤ K) (hK' : 2000000 * X.g.side / c ≤ K) (hM : 2000000 ≤ (X.M : ℝ)) :
    Real.exp (-(c / X.g.side) * cutRange X.M) ≤ Real.exp (-(X.M : ℝ) / K) := by
  apply Real.exp_le_exp.mpr
  have h₁ : 2000000 * X.g.side ≤ K * c := (div_le_iff₀ hc).mp hK'
  have h₂ : 1 / K ≤ c / (2000000 * X.g.side) := by
    apply (div_le_div_iff₀ (by linarith) (by positivity)).mpr
    simpa [mul_comm] using h₁
  have h₃ := mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) X.M)
  have h₄ := mul_le_mul_of_nonneg_left (cut_floor X.M hM) (div_nonneg hc.le hs.le)
  calc
    _ ≤ -(c / X.g.side) * ((X.M : ℝ) / 2000000) := by linarith only [h₄]
    _ = -(c / (2000000 * X.g.side)) * X.M := by ring
    _ ≤ -(1 / K) * X.M := by linarith only [h₃]
    _ = _ := by ring

theorem scale_absorb (X : StepData) {K τ : ℝ} (hK : 1 ≤ K)
    (h : X.IsLarge 3 K) (hτ : τ ≤ Real.exp (-(X.M : ℝ) / K)) :
    K * (X.M : ℝ) ^ 2 * X.u ≤ 2 ∧ K * (X.M : ℝ) ^ 2 * τ ≤ 2 * X.u := by
  have hM : (0 : ℝ) ≤ X.M := Nat.cast_nonneg _
  have hp : 1 ≤ X.p := h.one_le_p
  have hbig : 1 ≤ X.big := h.normal.big
  have hbigM : (X.M : ℝ) ≤ X.big := by unfold StepData.big; linarith
  have hbigP : X.p ≤ X.big := by unfold StepData.big; linarith
  have hpow : (X.M : ℝ) ^ 2 * X.p ≤ X.big ^ 3 := by
    calc
      _ ≤ X.big ^ 2 * X.big := by gcongr
      _ = _ := by ring
  have hK₀ : 0 ≤ K := by linarith
  have hε : 0 ≤ X.eps := by unfold StepData.eps; positivity
  have h₁ : K * (X.M : ℝ) ^ 2 * X.u ≤ 2 := by
    calc
      _ ≤ K * (X.M : ℝ) ^ 2 * (2 * (X.eps * X.p)) := by gcongr; exact h.window.2
      _ = 2 * (K * ((X.M : ℝ) ^ 2 * X.p) * X.eps) := by ring
      _ ≤ 2 * (K * X.big ^ 3 * X.eps) := by gcongr
      _ ≤ _ := by linarith [h.small]
  have hM2 : (X.M : ℝ) ^ 2 ≤ X.big ^ 3 := by
    calc
      _ ≤ X.big ^ 2 := by gcongr
      _ ≤ _ := pow_le_pow_right₀ hbig (by norm_num)
  have hb : 1 ≤ X.b := h.normal.strength
  have hroot : √X.b ≤ X.b ^ 3 := by
    have hh : √X.b ≤ X.b := (Real.sqrt_le_iff).2
      ⟨by linarith, by
        nlinarith [mul_nonneg (show 0 ≤ X.b by linarith) (show 0 ≤ X.b - 1 by linarith)]⟩
    exact hh.trans (by simpa using pow_le_pow_right₀ hb (by norm_num : 1 ≤ 3))
  have htail : K * (X.M : ℝ) ^ 2 * √X.b * Real.exp (-(X.M : ℝ) / K) ≤ 1 := by
    refine le_trans ?_ h.tail
    gcongr
  have hε₂ : X.eps ≤ 2 * X.u := by
    exact (le_mul_of_one_le_right hε hp).trans h.window.1
  have he : √X.b * X.eps = 1 := by
    unfold StepData.eps
    exact mul_inv_cancel₀ (Real.sqrt_pos.2 (by linarith)).ne'
  have h₂ : K * (X.M : ℝ) ^ 2 * Real.exp (-(X.M : ℝ) / K) ≤ 2 * X.u := by
    calc
      _ = (K * (X.M : ℝ) ^ 2 * Real.exp (-(X.M : ℝ) / K)) * (√X.b * X.eps) := by
        rw [he, mul_one]
      _ = (K * (X.M : ℝ) ^ 2 * √X.b * Real.exp (-(X.M : ℝ) / K)) * X.eps := by ring
      _ ≤ X.eps := by simpa using mul_le_mul_of_nonneg_right htail hε
      _ ≤ _ := hε₂
  exact ⟨h₁, (mul_le_mul_of_nonneg_left hτ (by positivity)).trans h₂⟩

theorem error_absorb (X : StepData) {K τ E t : ℝ} (hK : 1 ≤ K)
    (hE : 0 ≤ E) (ht : 0 < t) (hK' : 8 * E / t ≤ K)
    (h : X.IsLarge 3 K) (hτ : τ ≤ Real.exp (-(X.M : ℝ) / K)) :
    E * (X.M : ℝ) ^ 2 * (X.u * τ + X.u ^ 3) ≤ t / 2 * X.u ^ 2 := by
  obtain ⟨h₁, h₂⟩ := scale_absorb X hK h hτ
  have hu := h.ratioU.1
  have hK₀ : 0 < K := by linarith
  have h' : K * (X.M : ℝ) ^ 2 * (X.u * τ + X.u ^ 3) ≤ 4 * X.u ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg X.u),
      mul_le_mul_of_nonneg_right h₂ hu.le]
  have h'' : 8 * E ≤ K * t := (div_le_iff₀ ht).mp hK'
  apply (le_of_mul_le_mul_left ?_ hK₀)
  calc
    _ = E * (K * (X.M : ℝ) ^ 2 * (X.u * τ + X.u ^ 3)) := by ring
    _ ≤ E * (4 * X.u ^ 2) := mul_le_mul_of_nonneg_left h' hE
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right h'' (sq_nonneg X.u)]

end SigmaModel.EnergyLowerAt
