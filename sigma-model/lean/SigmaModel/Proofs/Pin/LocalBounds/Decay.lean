module

public import SigmaModel.Proofs.Pin.LocalBounds.Paths
public import SigmaModel.Proofs.Spin.ErrorFields.Weights
public import SigmaModel.Proofs.Tools.Chain.Scales

/-! Polynomial envelopes for the exponential leading term and the logarithmic
remainder in L4539–L4549 of PinLocalBounds. -/

public section

namespace SigmaModel.PinLocalBoundsAux

/-- A uniform polynomial weight for the three distance arguments. -/
theorem weighted_coefficient (a K E l s g K' : ℝ) (r : ℕ)
    (_ha : 0 < a) (hK : 0 ≤ K) (hE : 0 ≤ E) (hl : 0 ≤ l) (hs : 1 ≤ s)
    (hg : 0 ≤ g) (hK' : 0 ≤ K')
    (hpoly : ∀ d ≥ 0, (1+d)^52 ≤ E * Real.exp (a*d))
    (hErr : K' * g * s^r * ((1+l)^52 * (1+s^13)^52) ≤ 1)
    (c δ d₀ d₁ d₂ : ℝ) (hδ : 0 ≤ δ)
    (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hd₀' : d₀ ≤ δ+l) (hd₁' : d₁ ≤ δ+l) (hd₂' : d₂ ≤ δ+l)
    (hzero : s^13 < δ → c = 0)
    (hc : |c| ≤ g^2 * (K * Real.exp (-a*δ) + K'*g*s^r)) :
    |c| ≤ g^2 * (K*E*(1+l)^52 + 1) *
      (1+d₀)⁻¹^10 * (1+d₁)⁻¹^21 * (1+d₂)⁻¹^21 := by
  let P := (1+d₀)^10 * (1+d₁)^21 * (1+d₂)^21
  have hP : 0 < P := by dsimp [P]; positivity
  have hP_le : P ≤ (1+l)^52 * (1+δ)^52 := by
    calc
      _ ≤ (1+δ+l)^10 * (1+δ+l)^21 * (1+δ+l)^21 := by
        dsimp only [P]
        exact mul_le_mul (mul_le_mul
          (pow_le_pow_left₀ (by linarith only [hd₀]) (by linarith only [hd₀'] : 1+d₀ ≤ 1+δ+l) 10)
          (pow_le_pow_left₀ (by linarith only [hd₁]) (by linarith only [hd₁'] : 1+d₁ ≤ 1+δ+l) 21)
          (by positivity) (by positivity))
          (pow_le_pow_left₀ (by linarith only [hd₂]) (by linarith only [hd₂'] : 1+d₂ ≤ 1+δ+l) 21)
          (by positivity) (by positivity)
      _ = (1+δ+l)^52 := by rw [← pow_add, ← pow_add]
      _ ≤ ((1+l)*(1+δ))^52 := by
        gcongr
        nlinarith only [mul_nonneg hl hδ]
      _ = _ := by rw [mul_pow]
  by_cases hfar : s^13 < δ
  · rw [hzero hfar, abs_zero]
    positivity
  have hnear : δ ≤ s^13 := le_of_not_gt hfar
  have hexp : Real.exp (-a*δ) * P ≤ E*(1+l)^52 := by
    calc
      _ ≤ Real.exp (-a*δ) * ((1+l)^52 * (E*Real.exp (a*δ))) :=
        mul_le_mul_of_nonneg_left (hP_le.trans (mul_le_mul_of_nonneg_left
          (hpoly δ hδ) (by positivity))) (Real.exp_nonneg _)
      _ = _ := by rw [show -a*δ = -(a*δ) by ring, Real.exp_neg]; field_simp
  have herr : K'*g*s^r*P ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left (hP_le.trans (by gcongr)) (by positivity)).trans hErr
  have hmul : |c| * P ≤ g^2*(K*E*(1+l)^52+1) := by
    refine (mul_le_mul_of_nonneg_right hc hP.le).trans ?_
    calc
      _ = g^2 * (K*(Real.exp (-a*δ)*P) + K'*g*s^r*P) := by
        rw [mul_assoc, add_mul, mul_assoc K]
      _ ≤ _ := by
        rw [mul_assoc K]
        exact mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hexp hK) herr) (sq_nonneg _)
  apply le_of_mul_le_mul_right _ hP
  refine hmul.trans_eq ?_
  have he : (1+d₀)⁻¹^10 * (1+d₁)⁻¹^21 * (1+d₂)⁻¹^21 = P⁻¹ := by
    simp only [P, mul_inv_rev, inv_pow]
    ac_rfl
  symm
  calc
    _ = g^2*(K*E*(1+l)^52+1) * (P⁻¹ * P) := by rw [← he]; ac_rfl
    _ = _ := by rw [inv_mul_cancel₀ hP.ne', mul_one]

open Filter in
/-- The coefficient remainder times all polynomial weights is eventually at most one. -/
theorem eventually_decay_error (K' l : ℝ) (hK' : 0 < K') (hl : 0 ≤ l) (r : ℕ) :
    ∀ᶠ b : ℝ in atTop, K' * spinNoise b * Real.log b^r *
      ((1+l)^52 * (1+Real.log b^13)^52) ≤ 1 := by
  let E := K' * (1+l)^52 * (2:ℝ)^52
  have hE : 0 < E := by dsimp [E]; positivity
  filter_upwards [Tools.eventually_noise_log_pow_small (r+676) (ε := E⁻¹)
    (inv_pos.mpr hE), eventually_ge_atTop (Real.exp 1)] with b hb hb'
  obtain ⟨hs, he⟩ := hb
  let s := Real.log b
  have hg : 0 ≤ spinNoise b := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hpow : (1+s^13)^52 ≤ (2*s^13)^52 :=
    pow_le_pow_left₀ (by positivity)
      (by linarith only [one_le_pow₀ hs (n := 13)] : 1+s^13 ≤ 2*s^13) _
  calc
    _ ≤ K' * spinNoise b * s^r * ((1+l)^52 * (2*s^13)^52) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity))
        (by positivity)
    _ = E * (spinNoise b * s^(r+676)) := by
      rw [mul_pow, ← pow_mul, pow_add]
      rw [show (13*52 : ℕ) = 676 by decide]
      dsimp only [E]
      set v := (1+l)^52
      set u := (2:ℝ)^52
      set w := s^676
      ring
    _ ≤ E * E⁻¹ := mul_le_mul_of_nonneg_left he hE.le
    _ = 1 := mul_inv_cancel₀ hE.ne'

open Filter in
/-- Polynomial errors on the wider cut-lift read window are also negligible. -/
theorem eventually_wide_error (K' : ℝ) (hK' : 0 < K') (r : ℕ) :
    ∀ᶠ b : ℝ in atTop, K' * spinNoise b * Real.log b^r *
      (1+Real.log b^26)^52 ≤ 1 := by
  let E := K' * (2:ℝ)^52
  have hE : 0 < E := by dsimp [E]; positivity
  filter_upwards [Tools.eventually_noise_log_pow_small (r+1352) (ε := E⁻¹)
    (inv_pos.mpr hE)] with b hb
  obtain ⟨hs, he⟩ := hb
  let s := Real.log b
  have hg : 0 ≤ spinNoise b := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hp : (1+s^26)^52 ≤ (2*s^26)^52 :=
    pow_le_pow_left₀ (by positivity)
      (by linarith only [one_le_pow₀ hs (n := 26)] : 1+s^26 ≤ 2*s^26) _
  calc
    _ ≤ K'*spinNoise b*s^r*(2*s^26)^52 := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = E*(spinNoise b*s^(r+1352)) := by
      rw [mul_pow, ← pow_mul, pow_add, show (26*52:ℕ) = 1352 by decide]
      dsimp only [E]
      set v := s^1352
      ring
    _ ≤ E*E⁻¹ := mul_le_mul_of_nonneg_left he hE.le
    _ = 1 := mul_inv_cancel₀ hE.ne'

/-- Convert an exponentially decaying leading term with a supported small remainder
into three separable polynomial legs. -/
theorem wide_envelope (a B E ε s c δ d₀ d₁ d₂ : ℝ)
    (ha : 0 < a) (hB : 0 ≤ B) (hE : 0 ≤ E) (hε : 0 ≤ ε) (hs : 1 ≤ s)
    (hpoly : ∀ d ≥ 0, (1+d)^52 ≤ E * Real.exp (a*d))
    (hErr : ε*(1+s^26)^52 ≤ 1)
    (hδ : 0 ≤ δ) (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (h₀ : d₀ ≤ δ) (h₁ : d₁ ≤ δ) (h₂ : d₂ ≤ δ)
    (hzero : s^26 < δ → c = 0)
    (hc : |c| ≤ B*Real.exp (-a*δ)+ε) :
    |c| ≤ (B*E+1)*(1+d₀)⁻¹^10*(1+d₁)⁻¹^21*(1+d₂)⁻¹^21 := by
  have hh := weighted_coefficient a B E 0 (s^2) 1 ε 0 ha hB hE le_rfl
    (one_le_pow₀ hs) zero_le_one hε hpoly
  simp only [add_zero, pow_zero, mul_one, one_pow, one_mul, ← pow_mul,
    show (2*13:ℕ) = 26 by decide] at hh
  exact hh hErr c δ d₀ d₁ d₂ hδ hd₀ hd₁ hd₂ h₀ h₁ h₂ hzero hc

end SigmaModel.PinLocalBoundsAux
