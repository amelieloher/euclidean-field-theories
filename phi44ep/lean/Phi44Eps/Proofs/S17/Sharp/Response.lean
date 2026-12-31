module

public import Phi44Eps.Proofs.S17.Sharp.Lengths
public import Phi44Eps.Proofs.S17.TestVectors.Heat
import Phi44Eps.Proofs.S16.Fast.Sites
import Phi44Eps.Proofs.S16.Form.Bilinear
import Phi44Eps.Proofs.S16.Identity.Main
import Phi44Eps.Proofs.S16.Noise.Estimate
import Phi44Eps.Proofs.S16.Noise.Kernels
import Phi44Eps.Proofs.S16.Response.Conditional
import Phi44Eps.Proofs.S16.SmoothGradient.Kernels
import Phi44Eps.Proofs.S17.Sharp.Joint
import Phi44Eps.Proofs.S17.Sharp.Schur
import Phi44Eps.Proofs.S17.Sharp.Visible
import Phi44Eps.Proofs.S17.Sharp.Weights

/-!
# The response to a function that varies slowly

Paper `paper/phi44eps.tex`, Proposition 17.6(i) and Step 1 of its proof, lines 7219–7223. For `b = K_{r'}^{1/2} b̂` with `b̂ ≥ 0` the two-scale identity at the length `ρ = ℓ(R/ℓ)^{1/30}` gives
`ℓ^{-α}Γ_κ[b] ≤ C|b̂|_*² + |b̂|_*|b|_κ`, and hence `|b|_κ² ≤ C|b̂|_*²` (`rateNormSq_le`).
-/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Sharp

variable {c₁ D E Rmax T κ R r s : ℝ} {J : JunctionConstants} {M : ObsModel} {h b' : M.Fld} {x₀ : TorusSite M.N}

/-- `𝒲_s[b] ≤ CΛ|b|_*²` (line 7193) for a fixed function `b`. -/
theorem weightedSq_const_le (I : Inputs c₁ D E J M Rmax) (hs : 4 * M.s₀ ≤ s) (hsR : s ≤ R) (hR : R ≤ Rmax) (hsz : M.size R x₀ h ≤ J.Λ) (b : M.Fld) :
    M.weightedSq R h x₀ s (fun _ => b) ≤ .ofReal (D * J.Λ * starNormSq (c₁ / 8) R x₀ b) := by
  have h1 := I.conv_const R s h x₀ (Pi.single 0 1) hs hsR hR hsz (Pi.single_nonneg.2 zero_le_one) b
  have e : Matrix.circulant (Pi.single 0 1 : M.Fld) *ᵥ b = b := by
    rw [Matrix.circulant_single_one, Matrix.one_mulVec]
  rwa [e, kernelNorm_single, one_pow, mul_one] at h1

/-- A mean of nonnegative numbers from a bound of the lower integral. -/
theorem integral_le_of_lintegral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ} (hf : Integrable f μ) (h0 : ∀ ω, 0 ≤ f ω) {B : ℝ} (hB : 0 ≤ B) (h : ∫⁻ ω, .ofReal (f ω) ∂μ ≤ .ofReal B) :
    ∫ ω, f ω ∂μ ≤ B := by
  rwa [← ofReal_integral_eq_lintegral_ofReal hf (.of_forall h0), ENNReal.ofReal_le_ofReal_iff hB] at h

private theorem absorb {Λ D y : ℝ} (hΛ : 100 ≤ Λ) (hD0 : 0 ≤ D) (hD : D ≤ Λ) (hy : y ≤ (Λ ^ 300)⁻¹) : 5 * Λ * y * (D * Λ) ≤ 1 ∧ 2 * (D * (2 * Λ ^ 2) ^ 7 * y) ≤ 1 := by
  have hΛ0 : 0 < Λ := by linarith
  have h1 : (Λ ^ 300)⁻¹ * Λ ^ 300 = 1 := inv_mul_cancel₀ (by positivity)
  have key (z : ℝ) (hz : z ≤ Λ ^ 300) (hz0 : 0 ≤ z) : z * y ≤ 1 := by
    calc z * y ≤ z * (Λ ^ 300)⁻¹ := mul_le_mul_of_nonneg_left hy hz0
      _ ≤ Λ ^ 300 * (Λ ^ 300)⁻¹ := mul_le_mul_of_nonneg_right hz (by positivity)
      _ = 1 := by rw [mul_comm, h1]
  have h5 : (5 : ℝ) ≤ Λ := by linarith
  have h2 : (2 : ℝ) ≤ Λ := by linarith
  constructor
  · refine le_trans (le_of_eq (by ring)) (key (5 * Λ * (D * Λ)) ?_ (by positivity))
    calc 5 * Λ * (D * Λ) ≤ Λ * Λ * (Λ * Λ) := by gcongr
      _ = Λ ^ 4 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
  · refine le_trans (le_of_eq (by ring)) (key (2 * (D * (2 * Λ ^ 2) ^ 7)) ?_ (by positivity))
    calc 2 * (D * (2 * Λ ^ 2) ^ 7) ≤ Λ * (Λ * (Λ * Λ ^ 2) ^ 7) := by gcongr
      _ = Λ ^ 23 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)

private theorem absorb_square {B S H D G : ℝ} (hS : 0 ≤ S) (hH : 0 ≤ H) (hD : 0 ≤ D) (hB : 0 ≤ B) (h1 : G ≤ 2 * D * S + √B * √S) (h2 : B ≤ max (H * S) G) : B ≤ (2 * H + 4 * D + 1) * S := by
  have h3 := Real.sq_sqrt hB
  have h4 := Real.sq_sqrt hS
  have h5 : √B * √S ≤ B / 2 + S / 2 := by nlinarith [sq_nonneg (√B - √S)]
  have h6 : 0 ≤ H * S := mul_nonneg hH hS
  have h7 : 0 ≤ D * S := mul_nonneg hD hS
  rcases le_max_iff.1 h2 with h | h <;> nlinarith

/-- **Proposition 17.6(i)** with the norm `|b|_κ`: `|b|_κ² ≤ C|b̂|_*²` (line 7223). -/
theorem rateNormSq_le (I : Inputs c₁ D E J M Rmax) (hc0 : 0 < c₁) (hc : c₁ ≤ 1 / 8) (hD : 1 ≤ D) (P : Rate J M Rmax T κ R r) (hsz : M.size R x₀ h ≤ J.Λ) (hb : 0 ≤ b') :
    M.rateNormSq c₁ T R h κ x₀ (M.smooth r *ᵥ b') ≤ (2 * TestVector.heatConst + 4 * D + 1) * starNormSq (c₁ / 8) R x₀ b' := by
  have hM := I.adm
  have hs0 := hM.s₀_pos
  obtain ⟨hα1, hα2⟩ := alpha_mem hM
  have hΛ := I.Λ_ge'
  have hΛ0 : 0 < J.Λ := by linarith
  have hκ := P.rate_pos
  set ℓ := M.length (.ofReal T) κ with hℓ
  set a := M.invMob (.ofReal T) κ with ha
  set S := starNormSq (c₁ / 8) R x₀ b' with hSd
  set b := M.smooth r *ᵥ b' with hbd
  have hℓ0 : 0 < ℓ := by linarith [P.len_ge]
  have hR0 : 0 < R := hℓ0.trans_le P.len_le_R
  have ha0 : 0 < a := by linarith [P.one_le_invMob]
  have hS : 0 ≤ S := starNormSq_nonneg _ _ _ _
  have hℓR := P.len_ge.trans P.len_le_R
  have hb0 : 0 ≤ b := fun x => Finset.sum_nonneg fun y _ => mul_nonneg (SmoothGrad.smooth_nonneg M r x y) (hb y)
  -- the length `ρ`
  obtain ⟨t, ρ, Q⟩ := exists_short hα2 hℓ0 P.len_le_R
  have ht0 : 0 < t := by linarith [Q.one_le]
  have htΛ : J.Λ ^ 3000 ≤ t := by
    rw [Q.t_eq, ← Real.rpow_natCast]
    calc J.Λ ^ ((3000 : ℕ) : ℝ) ≤ J.Λ ^ ((J.k - 1) * (1 / 30)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith [I.k_ge])
      _ = (J.Λ ^ (J.k - 1)) ^ (1 / 30 : ℝ) := Real.rpow_mul hΛ0.le _ _
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hΛ0.le _) P.ratio_ge (by norm_num)
  have ht2 : 2 ≤ t := by
    refine le_trans ?_ ((le_self_pow₀ (by linarith) (by norm_num : 3000 ≠ 0)).trans htΛ)
    linarith
  have hpow (p : ℝ) (hp : p ≤ -(1 / 10)) : t ^ p ≤ (J.Λ ^ 300)⁻¹ := by
    calc t ^ p ≤ t ^ (-(1 / 10) : ℝ) := Real.rpow_le_rpow_of_exponent_le Q.one_le hp
      _ ≤ (J.Λ ^ 3000) ^ (-(1 / 10) : ℝ) := Real.rpow_le_rpow_of_nonpos (by positivity) htΛ (by norm_num)
      _ = _ := by
          rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hΛ0.le, ← Real.rpow_natCast]
          norm_num
  have hρ0 : 0 < ρ := hℓ0.trans_le Q.len_le
  have hρR : ρ < R := by
    rw [Q.ρ_eq, ← Q.pow_eq]
    refine mul_lt_mul_of_pos_right ?_ hℓ0
    calc t = t ^ 1 := (pow_one t).symm
      _ < t ^ 30 := pow_lt_pow_right₀ (by linarith) (by norm_num)
  have hρr : ρ ≤ r := by
    refine le_of_sq_le_sq ?_ (hℓ0.le.trans P.len_le_r)
    refine le_trans ?_ P.r_sq_ge
    have h1 : (2 : ℝ) ≤ t ^ 28 := ht2.trans (le_self_pow₀ Q.one_le (by norm_num))
    calc ρ ^ 2 = ℓ * (t ^ 2 * ℓ) := by rw [Q.ρ_eq]; ring
      _ ≤ ℓ * (t ^ 28 * (t ^ 2 * ℓ)) / 2 := by
          have : 0 < ℓ * (t ^ 2 * ℓ) := by positivity
          nlinarith
      _ = _ := by rw [← Q.pow_eq]; ring
  have hR1 : R ≤ Rmax := P.R_le.trans P.T_le
  have hlogR : Real.log (R / R) ≤ J.Λ := by rw [div_self hR0.ne', Real.log_one]; exact hΛ0.le
  obtain ⟨y1, y2⟩ := absorb hΛ (by linarith) I.Λ_ge (hpow (-10) (by norm_num))
  -- the number `ℳ(b̂)²`
  let u : M.Fld → M.Fld := fun _ => b'
  have hu : Measurable u := measurable_const
  have hP : IsProbabilityMeasure (M.obsLaw R (.ofReal R) h) := NoiseLayer.isProbabilityMeasure_obsLaw hM _ _ h
  have hsq : sqNorm b' ≤ S := sqNorm_le_star (by linarith) hR0.le x₀ b'
  have hMsq : M.testSq R h x₀ ℓ ρ R u ≤ .ofReal (2 * S) := by
    refine (testSq_le hR0 le_rfl (by linarith) hlogR hℓ0 hρ0 hu).trans ?_
    refine (add_le_add le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left Q.small (by positivity))) (weightedSq_const_le I hℓR le_rfl hR1 hsz b'))).trans ?_
    have e : ∫⁻ _k, ENNReal.ofReal (sqNorm b') ∂M.obsLaw R (.ofReal R) h = .ofReal (sqNorm b') := by simp
    change (∫⁻ _k, ENNReal.ofReal (sqNorm b') ∂M.obsLaw R (.ofReal R) h) + _ ≤ _
    rw [e, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (sqNorm_nonneg _) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_right y1 hS
    calc sqNorm b' + 5 * J.Λ * t ^ (-10 : ℝ) * (D * J.Λ * starNormSq (c₁ / 8) R x₀ b') = sqNorm b' + 5 * J.Λ * t ^ (-10 : ℝ) * (D * J.Λ) * S := by rw [hSd]; ring
      _ ≤ _ := by linarith
  have hv : M.testVector r R ρ R h u = fun _ => b := funext fun k => M.testVector_self hR0.le r ρ h u k
  -- the identity
  have hP' : IsProbabilityMeasure (M.obsLaw ρ (.ofReal R) h) := NoiseLayer.isProbabilityMeasure_obsLaw hM _ _ h
  have hρ4 : 4 * M.s₀ ≤ ρ := P.len_ge.trans Q.len_le
  obtain ⟨-, i2, -, -, -, -, i7, -⟩ := twoScaleIdentity M hM (.ofReal R) h (FastPart.isLongBase hM hℓR h) ρ hρ4 ((ENNReal.ofReal_lt_ofReal_iff hR0).2 hρR) κ κ hκ hκ b (fun _ => b)
    (M.isTestVector_const b)
  rw [towerMean_pairing hM (by linarith) hρR.le (memLp_flux hM hℓR hκ), integral_condFlux hM hℓR hκ (by linarith) hρR.le, div_self hκ.ne', sub_self, zero_mul, add_zero] at i7
  have hresp : ∫ k, M.response (.ofReal ρ) k κ b b ∂M.obsLaw ρ (.ofReal R) h ≤ D * ℓ ^ M.α * (2 * S) := by
    have h1 := (I.test ρ r R R T κ h x₀ hρ4 hρr P.r_le_R le_rfl P.R_le P.T_le hρR hκ P.len_ge Q.len_le u hu).2
    rw [hv] at h1
    refine integral_le_of_lintegral i2 (fun k => ObsForm.response_nonneg hM (ObsResponse.isBase_ofReal hM (by linarith) k) hκ b) (by positivity) ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    exact h1.trans (mul_le_mul' le_rfl hMsq)
  set B := M.rateNormSq c₁ T R h κ x₀ b with hBd
  have hB : 0 ≤ B := (starNormSq_nonneg _ _ _ _).trans (le_max_left _ _)
  have herr : |M.mobTerm ρ (.ofReal R) h κ κ (fun _ => b) b| + |M.noiseTerm ρ (.ofReal R) h κ (fun _ => b) (M.slowGrad (.ofReal R) h κ b)| ≤ √B * √S / a := by
    have h1 := I.err T κ P.T_le P.good ρ r R R Q.len_le hρr P.r_le_R le_rfl P.R_le hρR h b x₀ hb0 u hu
    simp only [hv] at h1
    have h2 := h1.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hMsq (by norm_num)))
    have hlog0 : 0 ≤ Real.log (R / ℓ) := Real.log_nonneg ((one_le_div hℓ0).2 P.len_le_R)
    have hx : (ℓ / ρ) ^ (M.α / 10) ≤ (J.Λ ^ 300)⁻¹ := by
      rw [← inv_div, Q.ratio, ← Real.rpow_neg_one, ← Real.rpow_mul ht0.le]
      exact hpow _ (by linarith)
    have hx0 : 0 ≤ (ℓ / ρ) ^ (M.α / 10) := by positivity
    rw [← NoiseLayer.ofReal_sqrt, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    refine h2.trans ?_
    have h3 : √(2 * S) ≤ 2 * √S := by
      rw [Real.sqrt_mul zero_le_two]
      refine mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩) (Real.sqrt_nonneg _)
    have h4 : (J.Λ ^ 2 + Real.log (R / ℓ)) ^ 7 ≤ (2 * J.Λ ^ 2) ^ 7 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 7
      have : J.Λ ≤ J.Λ ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
      linarith [P.log_le]
    calc D * (J.Λ ^ 2 + Real.log (R / ℓ)) ^ 7 * (ℓ / ρ) ^ (M.α / 10) * √B / a * √(2 * S) ≤ D * (2 * J.Λ ^ 2) ^ 7 * (ℓ / ρ) ^ (M.α / 10) * √B / a * (2 * √S) := by gcongr
      _ = 2 * (D * (2 * J.Λ ^ 2) ^ 7 * (ℓ / ρ) ^ (M.α / 10)) * (√B * √S / a) := by ring
      _ ≤ 1 * (√B * √S / a) := mul_le_mul_of_nonneg_right (absorb hΛ (by linarith) I.Λ_ge hx).2 (by positivity)
      _ = _ := one_mul _
  have hG : M.response (.ofReal R) h κ b b / ℓ ^ M.α ≤ 2 * D * S + √B * √S := by
    have hℓα : 0 < ℓ ^ M.α := Real.rpow_pos_of_pos hℓ0 _
    have h1 := P.invMob_eq
    rw [← ha, ← hℓ] at h1
    have h2 := abs_le.1 (le_refl |M.mobTerm ρ (.ofReal R) h κ κ (fun _ => b) b|)
    have h3 := abs_le.1 (le_refl |M.noiseTerm ρ (.ofReal R) h κ (fun _ => b) (M.slowGrad (.ofReal R) h κ b)|)
    have h4 : κ * M.response (.ofReal R) h κ b b ≤ κ * (D * ℓ ^ M.α * (2 * S)) + √B * √S * (κ * ℓ ^ M.α) := by
      rw [div_eq_mul_inv, h1] at herr
      have := mul_le_mul_of_nonneg_left hresp hκ.le
      linarith [h2.2, h3.1]
    rw [div_le_iff₀ hℓα]
    refine le_of_mul_le_mul_left (h4.trans_eq ?_) hκ
    ring
  have hHs : starNormSq (c₁ / 8) R x₀ b ≤ TestVector.heatConst * S := starNormSq_smooth_le M (by linarith) (by linarith) (by linarith [I.two_le]) (hℓ0.le.trans P.len_le_r) P.r_le_R x₀ b'
  exact absorb_square hS TestVector.heatConst_pos.le (by linarith) hB hG (max_le_max hHs le_rfl)

end Phi44Eps.Proofs.Sharp
