module

public import SigmaModel.Proofs.Tools.StepScale.Scales

/-! Scale absorption for the sixth-order remainder of ModelTaylor (L2086–L2095). -/

public section

namespace SigmaModel.ModelTaylorAux

/-- The sixth power of the noise equals the inverse cube of the strength. -/
theorem eps_six {X : StepData} (hb : 0 < X.b) : X.eps ^ 6 * X.b ^ 3 = 1 := by
  unfold StepData.eps
  rw [inv_pow, show (6 : ℕ) = 2 * 3 by decide, pow_mul,
    Real.sq_sqrt hb.le, inv_mul_cancel₀ (pow_ne_zero _ hb.ne')]

/-- A fixed polynomial loss times an exponential tail in the output radius is sixth order. -/
theorem output_tailAbsorb (X : StepData) {q s : ℕ} {A c K : ℝ}
    (hc : 0 < c) (_hA : 0 ≤ A) (hK : 1 ≤ K) (hAK : A ≤ K)
    (hCK : 2 / c ≤ K) (hq : q + 3 ≤ s) (h : X.IsLarge s K) :
    A * X.b ^ q * Real.exp (-c * X.M') ≤ X.eps ^ 6 := by
  have hb := h.normal.strength
  have hb' := zero_lt_one.trans_le hb
  have hK' := zero_lt_one.trans_le hK
  have hrate := (div_le_iff₀ hc).mp hCK
  have he : Real.exp (-c * X.M') ≤ Real.exp (-(X.M : ℝ) / K) := by
    apply Real.exp_le_exp.mpr
    apply (le_div_iff₀ hK').mpr
    nlinarith only [h.ratioM.2, mul_le_mul_of_nonneg_right hrate
      (Nat.cast_nonneg (α := ℝ) X.M')]
  apply le_of_mul_le_mul_right _ (pow_pos hb' 3)
  calc
    _ = A * X.b ^ (q + 3) * Real.exp (-c * X.M') := by rw [pow_add]; ring
    _ ≤ K * X.b ^ s * Real.exp (-(X.M : ℝ) / K) := by gcongr
    _ ≤ K * X.big ^ s * X.b ^ s * Real.exp (-(X.M : ℝ) / K) := by
      have hpow := one_le_pow₀ (n := s) h.normal.big
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hK'.le hpow) (pow_nonneg hb'.le _)) (Real.exp_nonneg _)
    _ ≤ 1 := h.tail
    _ = X.eps ^ 6 * X.b ^ 3 := (eps_six hb').symm

/-- The unweighted tail at a fixed fraction of the output radius is sixth order. -/
theorem output_tail_fraction (X : StepData) {s : ℕ} {K S d : ℝ}
    (hK : 0 < K) (hd : 0 < d) (hS : 1 ≤ S) (hRate : 2 * d * K ≤ S)
    (hs : 3 ≤ s) (h : X.IsLarge s S) :
    Real.exp (-K⁻¹ * ((X.M' : ℝ) / d)) ≤ X.eps ^ 6 := by
  have hc : 0 < K⁻¹ / d := div_pos (inv_pos.mpr hK) hd
  have hrate : 2 / (K⁻¹ / d) ≤ S := by
    rw [show (2 : ℝ) / (K⁻¹ / d) = 2 * d * K by
      field_simp [hK.ne', hd.ne']]
    exact hRate
  have hh := output_tailAbsorb X (q := 0) hc (A := 1) (by norm_num) hS hS hrate hs h
  rw [show -K⁻¹ * ((X.M' : ℝ) / d) = -(K⁻¹ / d) * (X.M' : ℝ) by ring]
  simpa only [pow_zero, mul_one, one_mul] using hh

/-- Chords and weighted directions in an output ball are small by the same scale. -/
theorem output_ballScale (X : StepData) {s : ℕ} {K : ℝ}
    (hs : 9 ≤ s) (hK : 1056 ≤ K) (h : X.IsLarge s K) :
    let t := X.u' * (1 + 2 * (X.M' : ℝ)) ^ 8
    let B := t + 8 * X.u' * X.M'
    0 ≤ t ∧ t ≤ B ∧ B ≤ 1056 * X.eps * X.big ^ 9 ∧ B ≤ 1 := by
  dsimp only
  have hu : 0 ≤ X.u' := h.ratioU.1.le.trans h.ratioU.2.1
  have hp : X.p ≤ X.big := by unfold StepData.big; linarith [Nat.cast_nonneg (α := ℝ) X.M]
  have he : 0 ≤ X.eps := by unfold StepData.eps; positivity
  have hMp : (X.M' : ℝ) ≤ X.M := by exact_mod_cast h.ratioM.1
  have hbig := h.normal.big
  have hM : 1 + 2 * (X.M' : ℝ) ≤ 2 * X.big := by unfold StepData.big; linarith [h.one_le_p]
  have hMb : (X.M' : ℝ) ≤ X.big := by linarith
  have hu' : X.u' ≤ 4 * X.eps * X.big := by
    calc
      _ ≤ 4 * (X.eps * X.p) := by linarith [h.ratioU.2.2, h.window.2]
      _ ≤ 4 * (X.eps * X.big) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp he) (by norm_num)
      _ = _ := by ring
  have ht : X.u' * (1 + 2 * (X.M' : ℝ)) ^ 8 ≤ 1024 * X.eps * X.big ^ 9 := by
    calc
      _ ≤ (4 * X.eps * X.big) * (2 * X.big) ^ 8 := by gcongr
      _ = _ := by ring
  have hch : 8 * X.u' * X.M' ≤ 32 * X.eps * X.big ^ 9 := by
    calc
      _ ≤ 8 * (4 * X.eps * X.big) * X.big := by gcongr
      _ = 32 * X.eps * X.big ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbig (by decide)) (by positivity)
  have hB : X.u' * (1 + 2 * (X.M' : ℝ)) ^ 8 + 8 * X.u' * X.M' ≤
      1056 * X.eps * X.big ^ 9 := by linarith
  refine ⟨by positivity, le_add_of_nonneg_right (by positivity), hB, hB.trans ?_⟩
  calc
    _ = 1056 * X.big ^ 9 * X.eps := by ring
    _ ≤ K * X.big ^ s * X.eps := by gcongr
    _ ≤ 1 := h.small

end SigmaModel.ModelTaylorAux
