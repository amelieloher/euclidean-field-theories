module

public import Phi44Eps.Proofs.S17.Sharp.Lengths
public import Phi44Eps.Proofs.S17.TestVectors.Heat
import Phi44Eps.Proofs.S16.Mobility.Kernel
import Phi44Eps.Proofs.S16.MobilityBounds.Convolution
import Phi44Eps.Proofs.S16.Noise.Estimate
import Phi44Eps.Proofs.S16.Noise.Kernels
import Phi44Eps.Proofs.S16.SmoothGradient.Kernels
import Phi44Eps.Proofs.S17.Sharp.Response
import Phi44Eps.Proofs.S17.Sharp.Schur
import Phi44Eps.Proofs.S17.Sharp.Visible
import Phi44Eps.Proofs.S17.Sharp.Weights
import Phi44Eps.Proofs.S17.Sites.Near

/-!
# The bound of the visible gradient without a small factor

Paper `paper/phi44eps.tex`, Step 2 of the proof of Proposition 17.6, lines 7225–7230. From Proposition 17.1 and part (i), `E[⟨|u(h_s)|, K_s^{1/2} E[∇U_b | h_s]⟩] ≤ Λ^C (|b̂|_*/a) 𝒲_s[u]^{1/2}` for every measurable `u`
(`crude_slow`); the flux has the same bound (`crude_flux`), and the difference of the two has the additional factor `(s₀/s)^α` (`crude_defect`). The bounds are in `[0,∞]` and hold also if `𝒲_s[u] = ∞`.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Sharp

variable {c₁ D E Rmax T κ R r s : ℝ} {J : JunctionConstants} {M : ObsModel} {h b' : M.Fld} {x₀ : TorusSite M.N} {u : M.Fld → M.Fld}

/-- The hypotheses of Proposition 17.6 for one model, one rate and one base. -/
structure Data (c₁ D E : ℝ) (J : JunctionConstants) (M : ObsModel) (Rmax T κ R r : ℝ) (h b' : M.Fld) (x₀ : TorusSite M.N) : Prop where
  inputs : Inputs c₁ D E J M Rmax
  c₁_pos : 0 < c₁
  c₁_le : c₁ ≤ 1 / 8
  one_le : 1 ≤ D
  heat_le : TestVector.heatConst ≤ D
  rate : Rate J M Rmax T κ R r
  size_le : M.size R x₀ h ≤ J.Λ
  nonneg : 0 ≤ b'

private theorem measurable_mulVec (A : M.Mat) {v : M.Fld → M.Fld} (hv : Measurable v) : Measurable fun k => A *ᵥ v k :=
  Measurable.of_eval fun _ => Finset.measurable_sum _ fun y _ => ((measurable_pi_apply y).comp hv).const_mul _

private theorem mobility_circulant (M : ObsModel) (R : ℝ≥0∞) : M.mobility R = Matrix.circulant fun x => M.mobility R x 0 := by
  ext x y
  rw [Matrix.circulant_apply, MobilityBounds.isConv_mobility]

namespace Data

variable (X : Data c₁ D E J M Rmax T κ R r h b' x₀)

include X

theorem log_le (hs : M.length (.ofReal T) κ ≤ s) (hsR : s ≤ R) : Real.log (R / s) ≤ J.Λ := by
  have hℓ : 0 < M.length (.ofReal T) κ := by linarith [X.rate.len_ge, X.inputs.adm.s₀_pos]
  have hR : 0 < R := by linarith [X.rate.len_le_R]
  exact (Real.log_le_log (div_pos hR (by linarith)) (div_le_div_of_nonneg_left hR.le hℓ hs)).trans X.rate.log_le

/-- The visible gradient of the slow part (line 7228). -/
theorem crude_grad (hs : M.length (.ofReal T) κ ≤ s) (hsR : s ≤ R) (hu : Measurable u) :
    ∫⁻ k, .ofReal (∑ x, |u k x| * |(M.smooth s *ᵥ M.condGrad s (M.slowGrad (.ofReal R) h κ (M.smooth r *ᵥ b')) k) x|) ∂M.obsLaw s (.ofReal R) h ≤
      .ofReal (J.Λ ^ 22 * (√(starNormSq (c₁ / 8) R x₀ b') / M.invMob (.ofReal T) κ)) * M.weightedSq R h x₀ s u ^ (1 / 2 : ℝ) := by
  have I := X.inputs
  have P := X.rate
  have hM := I.adm
  have hs0 := hM.s₀_pos
  have hΛ := I.Λ_ge'
  have hΛ0 : 0 < J.Λ := by linarith
  have hD := X.one_le
  set a := M.invMob (.ofReal T) κ with ha
  set S := starNormSq (c₁ / 8) R x₀ b' with hSd
  set ℓ := M.length (.ofReal T) κ with hℓ
  have hℓ0 : 0 < ℓ := by linarith [P.len_ge]
  have hs' : 0 < s := by linarith
  have ha0 : 0 < a := by linarith [P.one_le_invMob]
  have hS : 0 ≤ S := starNormSq_nonneg _ _ _ _
  have hs4 : 4 * M.s₀ ≤ s := P.len_ge.trans hs
  have hb0 : 0 ≤ M.smooth r *ᵥ b' := fun x => Finset.sum_nonneg fun y _ => mul_nonneg (SmoothGrad.smooth_nonneg M r x y) (X.nonneg y)
  have hsz (k : M.Fld) : 1 ≤ M.size s x₀ k := one_le_size hs'.le x₀ k
  have hsz0 (k : M.Fld) : 0 < M.size s x₀ k := zero_lt_one.trans_le (hsz k)
  refine (lintegral_dot_le (w := fun k => M.size s x₀ k ^ (1 / 2 : ℝ)) hu (measurable_mulVec _ (measurable_condSlow hM hs')) ((sizeMeasurableSites M s x₀).pow_const _) fun k => Real.rpow_pos_of_pos (hsz0 k) _).trans ?_
  have h1 : ∫⁻ k, .ofReal (M.size s x₀ k ^ (1 / 2 : ℝ) * ∑ x, u k x ^ 2) ∂M.obsLaw s (.ofReal R) h ≤ .ofReal (4 * J.Λ) * M.weightedSq R h x₀ s u := by
    refine le_trans (lintegral_mono fun k => ENNReal.ofReal_le_ofReal ?_) (lintegral_base_le hs' hsR (by linarith) (X.log_le hs hsR) u)
    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    calc M.size s x₀ k ^ (1 / 2 : ℝ) ≤ M.size s x₀ k ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (hsz k) (by norm_num)
      _ = _ := Real.rpow_one _
  have henv : 0 < M.slopeEnv J.slope T ℓ := by linarith [P.env, P.one_le_invMob]
  have h2 : ∫⁻ k, .ofReal ((M.size s x₀ k ^ (1 / 2 : ℝ))⁻¹ * ∑ x, (M.smooth s *ᵥ M.condGrad s (M.slowGrad (.ofReal R) h κ (M.smooth r *ᵥ b')) k) x ^ 2) ∂M.obsLaw s (.ofReal R) h ≤
      .ofReal ((2 * J.Λ ^ 2) ^ 12 * (7 * D * S) * 8 / a ^ 2) := by
    have h3 := I.lower T κ P.T_le P.good R ⟨P.len_le_R, P.R_le⟩ (hs4.trans hsR) h (M.smooth r *ᵥ b') x₀ s hb0 hs4 hsR
    simp only [← hℓ, ← ha, min_eq_right hs] at h3
    refine (le_of_eq (lintegral_congr fun k => ?_)).trans (h3.trans (ENNReal.ofReal_le_ofReal ?_))
    · rw [← Real.rpow_neg (hsz0 k).le]
      rfl
    have h4 : M.rateNormSq c₁ T R h κ x₀ (M.smooth r *ᵥ b') ≤ 7 * D * S := by
      refine (rateNormSq_le I X.c₁_pos X.c₁_le hD P X.size_le X.nonneg).trans (mul_le_mul_of_nonneg_right ?_ hS)
      linarith [X.heat_le]
    have h5 : 0 ≤ Real.log (R / ℓ) := Real.log_nonneg ((one_le_div hℓ0).2 P.len_le_R)
    have h6 : J.Λ ^ 2 + Real.log (R / ℓ) ≤ 2 * J.Λ ^ 2 := by
      have : J.Λ ≤ J.Λ ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
      linarith [P.log_le]
    have h7 : (a * M.slopeEnv J.slope T ℓ)⁻¹ ≤ 8 / a ^ 2 := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [P.env]
    have h8 : 0 ≤ M.rateNormSq c₁ T R h κ x₀ (M.smooth r *ᵥ b') := (starNormSq_nonneg _ _ _ _).trans (le_max_left _ _)
    rw [div_eq_mul_inv, mul_div_assoc]
    gcongr
  refine (mul_le_mul' (ENNReal.rpow_le_rpow h1 (by norm_num)) (ENNReal.rpow_le_rpow h2 (by norm_num))).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), ← NoiseLayer.ofReal_sqrt, ← NoiseLayer.ofReal_sqrt, mul_right_comm, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ← Real.sqrt_mul (by positivity)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)) le_rfl
  have h9 : 4 * J.Λ * ((2 * J.Λ ^ 2) ^ 12 * (7 * D) * 8) ≤ (J.Λ ^ 22) ^ 2 := by
    have e4 : (4 : ℝ) ≤ J.Λ := by linarith
    have e2 : (2 : ℝ) ≤ J.Λ := by linarith
    have e7 : (7 : ℝ) ≤ J.Λ := by linarith
    have e8 : (8 : ℝ) ≤ J.Λ := by linarith
    have eD := I.Λ_ge
    calc 4 * J.Λ * ((2 * J.Λ ^ 2) ^ 12 * (7 * D) * 8) ≤ J.Λ * J.Λ * ((J.Λ * J.Λ ^ 2) ^ 12 * (J.Λ * J.Λ) * J.Λ) := by gcongr
      _ = J.Λ ^ 41 := by ring
      _ ≤ J.Λ ^ 44 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ = _ := by ring
  calc 4 * J.Λ * ((2 * J.Λ ^ 2) ^ 12 * (7 * D * S) * 8 / a ^ 2) = 4 * J.Λ * ((2 * J.Λ ^ 2) ^ 12 * (7 * D) * 8) * (S / a ^ 2) := by ring
    _ ≤ (J.Λ ^ 22) ^ 2 * (S / a ^ 2) := mul_le_mul_of_nonneg_right h9 (by positivity)
    _ = _ := by rw [mul_pow, div_pow, Real.sq_sqrt hS]

/-- The function `b` itself (line 7230). -/
theorem crude_const (hs : M.length (.ofReal T) κ ≤ s) (hsR : s ≤ R) (hu : Measurable u) :
    ∫⁻ k, .ofReal (∑ x, |u k x| * |(M.smooth s *ᵥ (M.smooth r *ᵥ b')) x|) ∂M.obsLaw s (.ofReal R) h ≤ .ofReal √(starNormSq (c₁ / 8) R x₀ b') * M.weightedSq R h x₀ s u ^ (1 / 2 : ℝ) := by
  have hs0 := X.inputs.adm.s₀_pos
  have hs' : 0 < s := by linarith [X.rate.len_ge]
  have hP : IsProbabilityMeasure (M.obsLaw s (.ofReal R) h) := NoiseLayer.isProbabilityMeasure_obsLaw X.inputs.adm _ _ h
  refine (lintegral_dot_le (w := fun _ => 1) hu measurable_const measurable_const fun _ => one_pos).trans ?_
  simp only [one_mul, inv_one, lintegral_const, measure_univ, mul_one]
  rw [mul_comm, NoiseLayer.ofReal_sqrt]
  refine mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) (by norm_num)) (ENNReal.rpow_le_rpow (lintegral_sqNorm_le hs' (hs'.trans_le hsR) u) (by norm_num))
  exact (sqNorm_smooth_le M s _).trans ((sqNorm_smooth_le M r b').trans (sqNorm_le_star (by linarith [X.c₁_pos]) (hs'.trans_le hsR).le x₀ b'))

/-- The square `𝒲_s` of a convolution, for a kernel of range `R`. -/
theorem weightedSq_conv_le (hs : M.length (.ofReal T) κ ≤ s) (hsR : s ≤ R) {k : M.Fld} (hk0 : 0 ≤ k) (hk : kernelNorm c₁ R k ≤ D) (u : M.Fld → M.Fld) :
    M.weightedSq R h x₀ s (fun q => Matrix.circulant k *ᵥ u q) ^ (1 / 2 : ℝ) ≤ .ofReal (J.Λ ^ 2) * M.weightedSq R h x₀ s u ^ (1 / 2 : ℝ) := by
  have I := X.inputs
  have hΛ := I.Λ_ge'
  have hD := X.one_le
  have hD' := I.Λ_ge
  have h1 := I.conv R s h x₀ k (X.rate.len_ge.trans hs) hsR (X.rate.R_le.trans X.rate.T_le) X.size_le hk0 (X.log_le hs hsR) u
  have h2 : D * J.Λ * kernelNorm c₁ R k ^ 2 ≤ (J.Λ ^ 2) ^ 2 := by
    have h3 : 0 ≤ kernelNorm c₁ R k := kernelNorm_nonneg hk0
    calc D * J.Λ * kernelNorm c₁ R k ^ 2 ≤ J.Λ * J.Λ * J.Λ ^ 2 := by gcongr; linarith
      _ = _ := by ring
  refine (ENNReal.rpow_le_rpow (h1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal h2) le_rfl)) (by norm_num)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), ← NoiseLayer.ofReal_sqrt, Real.sqrt_sq (by positivity)]

/-- `u ↦ 𝒦 * u` in the bound of the visible gradient. -/
private theorem crude_conv (hs : M.length (.ofReal T) κ ≤ s) (hsR : s ≤ R) (hu : Measurable u) {k : M.Fld} (hk0 : 0 ≤ k) (hk : kernelNorm c₁ R k ≤ D) :
    ∫⁻ q, .ofReal (∑ x, |(Matrix.circulant k *ᵥ u q) x| * |(M.smooth s *ᵥ M.condGrad s (M.slowGrad (.ofReal R) h κ (M.smooth r *ᵥ b')) q) x|) ∂M.obsLaw s (.ofReal R) h ≤
      .ofReal (J.Λ ^ 24 * (√(starNormSq (c₁ / 8) R x₀ b') / M.invMob (.ofReal T) κ)) * M.weightedSq R h x₀ s u ^ (1 / 2 : ℝ) := by
  have hΛ := X.inputs.Λ_ge'
  have ha0 : 0 < M.invMob (.ofReal T) κ := by linarith [X.rate.one_le_invMob]
  refine (X.crude_grad hs hsR (measurable_mulVec _ hu)).trans ((mul_le_mul' le_rfl (X.weightedSq_conv_le hs hsR hk0 hk u)).trans_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

theorem lt_R : M.s₀ < R := by linarith [X.rate.len_ge, X.rate.len_le_R, X.inputs.adm.s₀_pos]

theorem kernelNorm_mobility : kernelNorm c₁ R (fun x => M.mobility (.ofReal R) x 0) ≤ D := kernelNorm_le X.c₁_pos.le (X.inputs.adm.s₀_pos.trans X.lt_R) (X.inputs.range R X.lt_R)

/-- **The crude bound (e.junc.crude), with the function `b/a` subtracted**, for `V = ∇U_b` and for `V = J_b` (lines 7225–7230). -/
theorem crude (hs : M.length (.ofReal T) κ ≤ s) (hsR : s ≤ R) (hu : Measurable u) {V : M.Fld → M.Fld}
    (hV : V ∈ ({M.slowGrad (.ofReal R) h κ (M.smooth r *ᵥ b'), M.flux (.ofReal R) h κ (M.smooth r *ᵥ b')} : Set (M.Fld → M.Fld))) :
    ∫⁻ k, .ofReal |u k ⬝ᵥ (M.smooth s *ᵥ (M.condGrad s V k - (M.invMob (.ofReal T) κ)⁻¹ • (M.smooth r *ᵥ b')))| ∂M.obsLaw s (.ofReal R) h ≤
      .ofReal (J.Λ ^ 25 * (√(starNormSq (c₁ / 8) R x₀ b') / M.invMob (.ofReal T) κ)) * M.weightedSq R h x₀ s u ^ (1 / 2 : ℝ) := by
  have I := X.inputs
  have P := X.rate
  have hM := I.adm
  have hs0 := hM.s₀_pos
  have hΛ := I.Λ_ge'
  have hs' : M.s₀ < s := by linarith [P.len_ge]
  have hR4 := P.len_ge.trans P.len_le_R
  set a := M.invMob (.ofReal T) κ with ha
  set S := starNormSq (c₁ / 8) R x₀ b' with hSd
  set b := M.smooth r *ᵥ b' with hbd
  have ha0 : 0 < a := by linarith [P.one_le_invMob]
  have hb0 : 0 ≤ b := fun x => Finset.sum_nonneg fun y _ => mul_nonneg (SmoothGrad.smooth_nonneg M r x y) (X.nonneg y)
  -- the pairing with the visible function
  have key : ∫⁻ k, .ofReal |u k ⬝ᵥ (M.smooth s *ᵥ M.condGrad s V k)| ∂M.obsLaw s (.ofReal R) h ≤ .ofReal (J.Λ ^ 24 * (√S / a)) * M.weightedSq R h x₀ s u ^ (1 / 2 : ℝ) := by
    rcases hV with rfl | rfl
    · refine (lintegral_mono fun k => ENNReal.ofReal_le_ofReal (abs_dotProduct_le _ _)).trans ((X.crude_grad hs hsR hu).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl))
      gcongr
      · linarith
      · norm_num
    · refine le_trans (lintegral_mono_ae ?_) (X.crude_conv hs hsR hu (fun x => (I.range R X.lt_R).1 x) X.kernelNorm_mobility)
      filter_upwards [ae_condFlux (h := h) hM hR4 P.rate_pos hs' hsR hb0] with k hk
      refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (abs_dotProduct_le _ _))
      have hc : M.smooth s * M.mobility (.ofReal R) = M.mobility (.ofReal R) * M.smooth s := (MobilityBounds.isConv_heat (N := M.N) (s ^ 2 / 2)).commute (MobilityBounds.isConv_mobility M (.ofReal R))
      have ht : (M.mobility (.ofReal R))ᵀ = M.mobility (.ofReal R) := by
        have h1 := (obsMobilityKernel M hM (.ofReal R) ((ENNReal.ofReal_lt_ofReal_iff (hs0.trans X.lt_R)).2 X.lt_R)).1.isHermitian.eq
        rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h1
      rw [hk.2, Matrix.mulVec_mulVec, hc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ht, ← mobility_circulant]
  have m1 : Measurable fun k => ENNReal.ofReal (a⁻¹ * ∑ x, |u k x| * |(M.smooth s *ᵥ b) x|) := by fun_prop
  calc _ ≤ ∫⁻ k, (.ofReal |u k ⬝ᵥ (M.smooth s *ᵥ M.condGrad s V k)| + .ofReal (a⁻¹ * ∑ x, |u k x| * |(M.smooth s *ᵥ b) x|)) ∂M.obsLaw s (.ofReal R) h := by
        refine lintegral_mono fun k => ?_
        rw [← ENNReal.ofReal_add (abs_nonneg _) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Matrix.mulVec_sub, dotProduct_sub, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
        refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
        rw [abs_mul, abs_of_pos (inv_pos.2 ha0)]
        exact mul_le_mul_of_nonneg_left (abs_dotProduct_le _ _) (inv_pos.2 ha0).le
    _ = ∫⁻ k, .ofReal |u k ⬝ᵥ (M.smooth s *ᵥ M.condGrad s V k)| ∂M.obsLaw s (.ofReal R) h + .ofReal a⁻¹ * ∫⁻ k, .ofReal (∑ x, |u k x| * |(M.smooth s *ᵥ b) x|) ∂M.obsLaw s (.ofReal R) h := by
        rw [lintegral_add_right _ m1]
        congr 1
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_congr fun k => ENNReal.ofReal_mul (inv_pos.2 ha0).le
    _ ≤ .ofReal (J.Λ ^ 24 * (√S / a)) * M.weightedSq R h x₀ s u ^ (1 / 2 : ℝ) + .ofReal a⁻¹ * (.ofReal √S * M.weightedSq R h x₀ s u ^ (1 / 2 : ℝ)) :=
        add_le_add key (mul_le_mul' le_rfl (X.crude_const hs hsR hu))
    _ = .ofReal (J.Λ ^ 24 * (√S / a) + a⁻¹ * √S) * M.weightedSq R h x₀ s u ^ (1 / 2 : ℝ) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        have h1 : 0 ≤ √S / a := by positivity
        have h2 : J.Λ ^ 24 + 1 ≤ J.Λ ^ 25 := by
          have h3 : 1 ≤ J.Λ ^ 24 := one_le_pow₀ (by linarith)
          calc J.Λ ^ 24 + 1 ≤ J.Λ ^ 24 * 2 := by linarith
            _ ≤ J.Λ ^ 24 * J.Λ := by gcongr; linarith
            _ = _ := by ring
        calc _ = (J.Λ ^ 24 + 1) * (√S / a) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h2 h1

/-- **The visible gradient and the visible flux** differ by a small amount (line 7232). -/
theorem crude_defect (hs : M.length (.ofReal T) κ ≤ s) (hsR : s ≤ R) (hu : Measurable u) :
    ∫⁻ k, .ofReal |u k ⬝ᵥ (M.smooth s *ᵥ (M.condGrad s (M.slowGrad (.ofReal R) h κ (M.smooth r *ᵥ b')) k - M.condGrad s (M.flux (.ofReal R) h κ (M.smooth r *ᵥ b')) k))| ∂M.obsLaw s (.ofReal R) h ≤
      .ofReal (J.Λ ^ 25 * (M.s₀ / s) ^ M.α * (√(starNormSq (c₁ / 8) R x₀ b') / M.invMob (.ofReal T) κ)) * M.weightedSq R h x₀ s u ^ (1 / 2 : ℝ) := by
  have I := X.inputs
  have P := X.rate
  have hM := I.adm
  have hs0 := hM.s₀_pos
  have hΛ := I.Λ_ge'
  have hs' : M.s₀ < s := by linarith [P.len_ge]
  have hsp : 0 < s := hs0.trans hs'
  have hR4 := P.len_ge.trans P.len_le_R
  have ha0 : 0 < M.invMob (.ofReal T) κ := by linarith [P.one_le_invMob]
  have hD := X.one_le
  have hb0 : 0 ≤ M.smooth r *ᵥ b' := fun x => Finset.sum_nonneg fun y _ => mul_nonneg (SmoothGrad.smooth_nonneg M r x y) (X.nonneg y)
  obtain ⟨k, hk, H⟩ := I.defect s R (by linarith [P.len_ge]) hsR
  have hk' : kernelNorm c₁ R (fun x => k (-x)) ≤ D := (kernelNorm_neg c₁ R k).trans_le (kernelNorm_le X.c₁_pos.le (hsp.trans_le hsR) hk)
  let w : M.Fld → M.Fld := fun q x => |u q x|
  have hw : Measurable w := Measurable.of_eval fun x => continuous_abs.measurable.comp ((measurable_pi_apply x).comp hu)
  have hWw : M.weightedSq R h x₀ s w = M.weightedSq R h x₀ s u := by simp only [ObsModel.weightedSq, w, sq_abs]
  have hq : 0 ≤ D * (M.s₀ / s) ^ M.α := by positivity
  have h1 := X.crude_conv hs hsR hw (k := fun x => k (-x)) (fun x => hk.1 _) hk'
  rw [hWw] at h1
  calc _ ≤ ∫⁻ q, .ofReal (D * (M.s₀ / s) ^ M.α) * .ofReal (∑ x, |(Matrix.circulant (fun x => k (-x)) *ᵥ w q) x| *
          |(M.smooth s *ᵥ M.condGrad s (M.slowGrad (.ofReal R) h κ (M.smooth r *ᵥ b')) q) x|) ∂M.obsLaw s (.ofReal R) h := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_condFlux (h := h) hM hR4 P.rate_pos hs' hsR hb0] with q hq'
        rw [← ENNReal.ofReal_mul hq]
        refine ENNReal.ofReal_le_ofReal ?_
        set g := M.condGrad s (M.slowGrad (.ofReal R) h κ (M.smooth r *ᵥ b')) q with hg
        have e1 : g - M.condGrad s (M.flux (.ofReal R) h κ (M.smooth r *ᵥ b')) q = (1 - M.mobility (.ofReal R)) *ᵥ g := by rw [hq'.2, Matrix.sub_mulVec, Matrix.one_mulVec]
        rw [e1]
        have h2 : |u q ⬝ᵥ (M.smooth s *ᵥ ((1 - M.mobility (.ofReal R)) *ᵥ g))| ≤ D * (M.s₀ / s) ^ M.α * (w q ⬝ᵥ (Matrix.circulant k *ᵥ (M.smooth s *ᵥ g))) := by
          refine (abs_dotProduct_le _ _).trans ?_
          rw [dotProduct, Finset.mul_sum]
          refine Finset.sum_le_sum fun x _ => ?_
          refine (mul_le_mul_of_nonneg_left (H g hq'.1 x) (abs_nonneg _)).trans_eq ?_
          simp only [w]
          ring
        refine h2.trans (mul_le_mul_of_nonneg_left ?_ hq)
        have e2 := circulant_dotProduct (fun x => k (-x)) (w q) (M.smooth s *ᵥ g)
        simp only [neg_neg] at e2
        rw [← e2]
        exact (le_abs_self _).trans (abs_dotProduct_le _ _)
    _ ≤ .ofReal (D * (M.s₀ / s) ^ M.α) * (.ofReal (J.Λ ^ 24 * (√(starNormSq (c₁ / 8) R x₀ b') / M.invMob (.ofReal T) κ)) * M.weightedSq R h x₀ s u ^ (1 / 2 : ℝ)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul' le_rfl h1
    _ ≤ _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hq]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        have h3 : 0 ≤ J.Λ ^ 24 * (M.s₀ / s) ^ M.α * (√(starNormSq (c₁ / 8) R x₀ b') / M.invMob (.ofReal T) κ) := by positivity
        have h4 := mul_le_mul_of_nonneg_right I.Λ_ge h3
        linarith

end Data

end Phi44Eps.Proofs.Sharp
