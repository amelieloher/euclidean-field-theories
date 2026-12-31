module

public import Phi44Eps.Statements.S20.DerivativeStatements
public import Phi44Eps.Proofs.S20.Derivatives.Cut
public import Phi44Eps.Proofs.S20.Kernels.Weight
public import Phi44Eps.Proofs.S20.Weights.Setting
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Main
import Phi44Eps.Proofs.S20.Derivatives.Amplitude
import Phi44Eps.Proofs.S20.Derivatives.Back
import Phi44Eps.Proofs.S20.Identity.Mean
import Phi44Eps.Proofs.S20.Identity.Smoothing
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Weights.Covariance
import Phi44Eps.Proofs.S20.Weights.Means
import Phi44Eps.Proofs.S20.Weights.Size
import Phi44Eps.Proofs.S9.ChainExists.Existence

/-!
# Weighted squares of the truncated coefficient

Paper `paper/phi44eps.tex`, line 9257. `sqMean B f k` is the mean of `f(h_{-1})²` given `h_0 = k`. With the weight `ρ_0(x)^m` its mean is at most a constant times that of `f(h_{-1})² (1 + ρ_{-1}(x))^m` (`exists_mean`, from (e.lower.size)).
For the truncated coefficient and its gradient the right side is bounded by the energy and the spread of an admissible function (`cut_energy`, `cut_spread`).
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.CoarseDeriv

open LowerIdentity MovingWeights LowerKernel

variable {B : LowerBlock}

/-- `E[f(h_{-1})² | h_0 = k]` as a lower integral. -/
noncomputable def sqMean (B : LowerBlock) (f : B.Fld → ℝ) (k : B.Fld) : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal (f (backMatrix B (-1) 0 *ᵥ k + z) ^ 2) ∂backNoise B (-1) 0

private theorem measurable_shift (A : B.Mat) : Measurable fun p : B.Fld × B.Fld => A *ᵥ p.1 + p.2 :=
  ((Matrix.mulVecLin A).toContinuousLinearMap.continuous.measurable.comp measurable_fst).add measurable_snd

private theorem isProb (B : LowerBlock) : IsProbabilityMeasure (backNoise B (-1) 0) := isProbabilityMeasure_gaussian _

theorem measurable_sqMean {f : B.Fld → ℝ} (hf : Measurable f) : Measurable (sqMean B f) := by
  have hP := isProb B
  exact (((hf.pow_const 2).ennreal_ofReal).comp (measurable_shift _)).lintegral_prod_right'

/-- Jensen's inequality. -/
theorem ofReal_back_sq_le {f : B.Fld → ℝ} (hf : Measurable f) (k : B.Fld) : ENNReal.ofReal (B.back (-1) 0 f k ^ 2) ≤ sqMean B f k := by
  have hP := isProb B
  have hm : Measurable fun z => f (backMatrix B (-1) 0 *ᵥ k + z) := hf.comp (measurable_const_add _)
  rw [back_eq, sqMean]
  by_cases h : ∫⁻ z, ENNReal.ofReal (f (backMatrix B (-1) 0 *ᵥ k + z) ^ 2) ∂backNoise B (-1) 0 = ⊤
  · rw [h]; exact le_top
  have h2 : Integrable (fun z => f (backMatrix B (-1) 0 *ᵥ k + z) ^ 2) (backNoise B (-1) 0) :=
    ⟨(hm.pow_const 2).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall fun x => sq_nonneg _)).2 (lt_top_iff_ne_top.2 h)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal h2 (.of_forall fun x => sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 := variance_nonneg (fun z => f (backMatrix B (-1) 0 *ᵥ k + z)) (backNoise B (-1) 0)
  rw [variance_eq_sub ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 h2)] at h4
  simpa using h4

theorem ofReal_back_le {f : B.Fld → ℝ} (hf : Measurable f) (k : B.Fld) : ENNReal.ofReal (B.back (-1) 0 (fun k => f k ^ 2) k) ≤ sqMean B f k := by
  have hm : Measurable fun z => f (backMatrix B (-1) 0 *ᵥ k + z) ^ 2 := (hf.comp (measurable_const_add _)).pow_const 2
  rw [back_eq, integral_eq_lintegral_of_nonneg_ae (.of_forall fun z => sq_nonneg _) hm.aestronglyMeasurable]
  exact ENNReal.ofReal_toReal_le

/-- **The weight `ρ_0(x)^m` moves to `h_{-1}`.** -/
theorem exists_mean (G : GoodTorusConstants) {c C : ℝ} (hc : 0 < c) (m : ℕ) : ∃ A : ℝ, 0 < A ∧ ∀ (S : StaticConstants) (B : LowerBlock) (R : ℝ), Facts S G c C B R → 0 ≤ B.last →
    ∀ f : B.Fld → ℝ, Measurable f → ∀ x : TorusSite B.N,
      ∫⁻ k, ENNReal.ofReal (B.ρ 0 k x ^ m) * sqMean B f k ∂B.obsLaw 0 ≤ ENNReal.ofReal A * ∫⁻ k, ENNReal.ofReal (f k ^ 2 * (1 + B.ρ (-1) k x) ^ m) ∂B.obsLaw (-1) := by
  obtain ⟨A, hA, h⟩ := exists_size G hc (C := C) m
  refine ⟨A, hA, fun S B R hB hl f hf x => ?_⟩
  have hr := hB.r_pos
  have h0 (t : ℝ) (k : B.Fld) : 0 ≤ B.ρ t k x := zero_le_one.trans (one_le_rho hr t k x)
  have hf2 : Measurable fun k => ENNReal.ofReal (f k ^ 2) := (hf.pow_const 2).ennreal_ofReal
  have hv : Measurable fun k : B.Fld => ENNReal.ofReal (B.ρ 0 k x ^ m) := ((measurable_rho B 0 x).pow_const m).ennreal_ofReal
  obtain ⟨Ω, _, P, φ, H, hch⟩ := observationChainExists.1 B.N B.ε B.g B.lam ⊤ 0 hB.ε_pos.le hB.ε_le hB.param ⟨ENNReal.zero_lt_top, fun _ => rfl⟩
  have e1 : ∫⁻ k, ENNReal.ofReal (B.ρ 0 k x ^ m) * sqMean B f k ∂B.obsLaw 0 = ∫⁻ k, ENNReal.ofReal (f k ^ 2) * ∫⁻ k', ENNReal.ofReal (B.ρ 0 k' x ^ m) ∂B.stepLaw (-1) 0 k ∂B.obsLaw (-1) := by
    have hvm : Measurable fun k : B.Fld => ENNReal.ofReal (B.ρ 0 k x ^ m) * sqMean B f k := hv.mul (measurable_sqMean hf)
    rw [← lintegral_obs hB hch 0 hvm, ← lintegral_fine hB hch (by norm_num) hf2 hv]
    simp only [mul_comm (ENNReal.ofReal (f _ ^ 2))]
    exact (lintegral_coarse hB hch (by norm_num) hf2 hv).symm
  have hfm : Measurable fun k : B.Fld => ENNReal.ofReal (f k ^ 2 * (1 + B.ρ (-1) k x) ^ m) := ((hf.pow_const 2).mul (((measurable_rho B (-1) x).const_add 1).pow_const m)).ennreal_ofReal
  rw [e1, ← lintegral_const_mul _ hfm]
  refine lintegral_mono fun k => ?_
  obtain ⟨h1, h2⟩ := (h S B R hB 0 (by norm_num) hl x).1 (-1) le_rfl (by norm_num) k
  rw [← ofReal_integral_eq_lintegral_ofReal h1 (.of_forall fun k' => pow_nonneg (h0 0 k') m), ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul hA.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : ∫ k', B.ρ 0 k' x ^ m ∂B.stepLaw (-1) 0 k ≤ A * (1 + B.ρ (-1) k x) ^ m := by
    refine h2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ m) hA.le)
    · exact add_nonneg zero_le_one (mul_nonneg (Real.exp_pos _).le (h0 (-1) k))
    · have hα := (alpha_bounds hB.ε_pos hB.ε_le).2
      have h4 : Real.exp (-((3 - B.α) * (0 - -1) / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      exact add_le_add_right (mul_le_of_le_one_left (h0 (-1) k) h4) 1
  calc _ ≤ f k ^ 2 * (A * (1 + B.ρ (-1) k x) ^ m) := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    _ = _ := by ring

section Admissible

variable {S : StaticConstants} {G : GoodTorusConstants} {c C C₁ C₂ R 𝒩 : ℝ} {F : B.Fld → ℝ}

private theorem integrable_sq_of_polyLipschitz (hB : Facts S G c C B R) {f : B.Fld → ℝ} (hf : PolyLipschitz f) (t : ℝ) : Integrable (fun k => f k ^ 2) (B.obsLaw t) := by
  obtain ⟨a, m, ha, hc, hb, -⟩ := exists_growth hf
  refine integrable_obsLaw hB.param.1 _ _ _ (hc.measurable.pow_const 2) (C := a ^ 2) (m := m * 2) fun k => ?_
  rw [abs_pow, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hb k) 2

private theorem integrable_grad_sq (hB : Facts S G c C B R) {f : B.Fld → ℝ} (hf : PolyLipschitz f) (t s : ℝ) (y : TorusSite B.N) : Integrable (fun k => B.grad s f k y ^ 2) (B.obsLaw t) := by
  obtain ⟨a, m, hb⟩ := grad_growth hf s y
  refine integrable_obsLaw hB.param.1 _ _ _ ((measurable_grad hf s y).pow_const 2) (C := a ^ 2) (m := m * 2) fun k => ?_
  rw [abs_pow, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hb k) 2

private theorem integrable_sqNorm (hB : Facts S G c C B R) (hF : IsTrialFunction F) : Integrable (fun k => sqNorm (B.tilde (-1) F k)) (B.obsLaw (-1)) :=
  integrable_finsetSum _ fun x _ => integrable_sq_of_polyLipschitz hB (polyLipschitz_tilde hF (-1) x) (-1)

/-- The energy of the truncated coefficient. -/
theorem cut_energy (hB : Facts S G c C B R) (hΞ : 2 ≤ B.Ξ) (hF : B.IsAdmissible C₁ C₂ (-1) F 𝒩) (m : ℕ) :
    ∑ x, ∫⁻ k, ENNReal.ofReal (cutTilde B F x k ^ 2 * (1 + B.ρ (-1) k x) ^ m) ∂B.obsLaw (-1) ≤ ENNReal.ofReal ((3 * B.Ξ) ^ m * 𝒩) := by
  have h0 : 0 ≤ (3 * B.Ξ) ^ m := pow_nonneg (by linarith) m
  have hi := integrable_sqNorm hB hF.trial
  calc _ ≤ ∑ x, ∫⁻ k, ENNReal.ofReal ((3 * B.Ξ) ^ m * B.tilde (-1) F k x ^ 2) ∂B.obsLaw (-1) :=
        sum_le_sum fun x _ => lintegral_mono fun k => ENNReal.ofReal_le_ofReal (cutTilde_sq_le hB.r_pos hΞ F x m k)
    _ = ∫⁻ k, ENNReal.ofReal ((3 * B.Ξ) ^ m * sqNorm (B.tilde (-1) F k)) ∂B.obsLaw (-1) := by
        rw [← lintegral_finsetSum _ fun x _ => (((measurable_tilde hF.trial (-1) x).pow_const 2).const_mul _).ennreal_ofReal]
        refine lintegral_congr fun k => ?_
        rw [sqNorm, mul_sum, ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg h0 (sq_nonneg _)]
    _ = ENNReal.ofReal ((3 * B.Ξ) ^ m * ∫ k, sqNorm (B.tilde (-1) F k) ∂B.obsLaw (-1)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _) (.of_forall fun k => mul_nonneg h0 (sum_nonneg fun x _ => sq_nonneg _)), integral_const_mul]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hF.energy h0)

end Admissible

/-- **The spread of the truncated coefficient** (line 9257). -/
theorem cut_spread (C : ℝ) : ∃ A : ℝ, 0 < A ∧ ∀ (S : StaticConstants) (G : GoodTorusConstants) (c : ℝ) (B : LowerBlock) (R : ℝ), Facts S G c C B R → 0 ≤ B.last → 2 ≤ B.Ξ →
    ∀ (C₁ C₂ : ℝ) (F : B.Fld → ℝ) (𝒩 : ℝ), B.IsAdmissible C₁ C₂ (-1) F 𝒩 → ∀ m : ℕ,
      ∑ x, ∑ y, ∫⁻ k, ENNReal.ofReal (wt B.r₀ (x - y) * (B.grad (-1) (cutTilde B F x) k y ^ 2 * (1 + B.ρ (-1) k x) ^ m)) ∂B.obsLaw (-1) ≤
        ENNReal.ofReal (A * (3 * B.Ξ) ^ m * B.d 0 * 𝒩) := by
  obtain ⟨L, hL, hcut⟩ := cutTilde_grad
  obtain ⟨D, hD, hρ⟩ := rho_grad C
  refine ⟨Real.exp 1 * (2 + L * D), by positivity, fun S G c B R hB hl hΞ C₁ C₂ F 𝒩 hF m => ?_⟩
  have hr := hB.r_pos
  have hr1 := B.len_pos hr (-1)
  have hmem : (-1 : ℝ) ∈ Set.Icc (-1) B.last := ⟨le_rfl, by linarith⟩
  have hd := hB.d_pos (-1)
  have h𝒩 := hF.pos
  have hw0 : B.r₀ ≤ B.len (-1) := by
    rw [LowerBlock.len]
    exact le_mul_of_one_le_right hr.le (Real.one_le_exp (by norm_num))
  have hw (z : TorusSite B.N) : wt B.r₀ z ≤ Real.exp 1 * wt (B.len (-1)) z := by
    refine (wt_le_mul hr hw0 z).trans_eq ?_
    rw [LowerBlock.len, neg_neg, mul_div_cancel_left₀ _ hr.ne']
  have hdd : B.d (-1) ≤ B.d 0 := by
    rw [d_eq_mul hr (-1) 0]
    refine mul_le_of_le_one_right (hB.d_pos 0).le (Real.exp_le_one_iff.2 ?_)
    linarith [(alpha_bounds hB.ε_pos hB.ε_le).1]
  have h0 : 0 ≤ (3 * B.Ξ) ^ m := pow_nonneg (by linarith) m
  set T : B.Fld → ℝ := fun k => ∑ x, ∑ y, (1 + torusNorm (x - y) / B.len (-1)) * B.grad (-1) (fun k' => B.tilde (-1) F k' x) k y ^ 2 with hT
  have hTi : Integrable T (B.obsLaw (-1)) := integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
    (integrable_grad_sq hB (polyLipschitz_tilde hF.trial (-1) x) (-1) (-1) y).const_mul _
  have hi := integrable_sqNorm hB hF.trial
  have hT0 (k : B.Fld) : 0 ≤ T k := sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (wt_pos hr1 _).le (sq_nonneg _)
  have hN0 (k : B.Fld) : 0 ≤ sqNorm (B.tilde (-1) F k) := sum_nonneg fun x _ => sq_nonneg _
  let W : B.Fld → ℝ := fun k => Real.exp 1 * (3 * B.Ξ) ^ m * (2 * T k + L * D * B.d (-1) * sqNorm (B.tilde (-1) F k))
  have hWi : Integrable W (B.obsLaw (-1)) := ((hTi.const_mul 2).add (hi.const_mul (L * D * B.d (-1)))).const_mul _
  have hW0 (k : B.Fld) : 0 ≤ W k := by
    have := hT0 k
    have := hN0 k
    positivity
  have hac : B.obsLaw (-1) ≪ volume := observationLawDensity B.N B.ε B.g B.lam _ hB.ε_pos.le hB.ε_le hB.param hr1
  have hae : ∀ᵐ k ∂B.obsLaw (-1), ∀ x, DifferentiableAt ℝ (fun k => B.tilde (-1) F k x) k ∧ DifferentiableAt ℝ (fun k => B.ρ (-1) k x) k := by
    refine hac.ae_le (ae_all_iff.2 fun x => (ae_differentiable (polyLipschitz_tilde hF.trial (-1) x)).and (ae_differentiable ?_))
    obtain ⟨K, -, hK⟩ := rho_lipschitz hr (-1) x
    exact ⟨K, 0, fun k k' => by simpa using hK k k'⟩
  have hgm (x y : TorusSite B.N) : Measurable fun k => ENNReal.ofReal (wt B.r₀ (x - y) * (B.grad (-1) (cutTilde B F x) k y ^ 2 * (1 + B.ρ (-1) k x) ^ m)) :=
    ((((measurable_grad (polyLipschitz_cutTilde hr hF.trial x) (-1) y).pow_const 2).mul (((measurable_rho B (-1) x).const_add 1).pow_const m)).const_mul _).ennreal_ofReal
  calc _ = ∫⁻ k, ∑ x, ∑ y, ENNReal.ofReal (wt B.r₀ (x - y) * (B.grad (-1) (cutTilde B F x) k y ^ 2 * (1 + B.ρ (-1) k x) ^ m)) ∂B.obsLaw (-1) := by
        rw [lintegral_finsetSum _ fun x _ => Finset.measurable_fun_sum _ fun y _ => hgm x y]
        exact sum_congr rfl fun x _ => (lintegral_finsetSum _ fun y _ => hgm x y).symm
    _ ≤ ∫⁻ k, ENNReal.ofReal (W k) ∂B.obsLaw (-1) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with k hk
        have hpos (x y : TorusSite B.N) : 0 ≤ wt B.r₀ (x - y) * (B.grad (-1) (cutTilde B F x) k y ^ 2 * (1 + B.ρ (-1) k x) ^ m) :=
          mul_nonneg (wt_pos hr _).le (mul_nonneg (sq_nonneg _) (pow_nonneg (by linarith [one_le_rho hr (-1) k x]) m))
        simp only [← ENNReal.ofReal_sum_of_nonneg fun y (_ : y ∈ univ) => hpos _ y]
        rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => sum_nonneg fun y _ => hpos x y]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 (x : TorusSite B.N) : ∑ y, wt B.r₀ (x - y) * (B.grad (-1) (cutTilde B F x) k y ^ 2 * (1 + B.ρ (-1) k x) ^ m) ≤
            Real.exp 1 * (3 * B.Ξ) ^ m * (2 * (∑ y, wt (B.len (-1)) (x - y) * B.grad (-1) (fun k' => B.tilde (-1) F k' x) k y ^ 2) + L * D * B.d (-1) * B.tilde (-1) F k x ^ 2) := by
          have h2 := hρ S G c B R hB (-1) hmem x k (hk x).2
          calc _ ≤ ∑ y, Real.exp 1 * wt (B.len (-1)) (x - y) * ((3 * B.Ξ) ^ m * (2 * B.grad (-1) (fun k => B.tilde (-1) F k x) k y ^ 2 +
                  L * (B.tilde (-1) F k x ^ 2 * B.grad (-1) (fun k => B.ρ (-1) k x) k y ^ 2))) :=
                sum_le_sum fun y _ => mul_le_mul (hw _) (hcut B hr hΞ F x m k (hk x).1 (hk x).2 y)
                  (mul_nonneg (sq_nonneg _) (pow_nonneg (by linarith [one_le_rho hr (-1) k x]) m)) (mul_nonneg (Real.exp_pos 1).le (wt_pos hr1 _).le)
            _ = Real.exp 1 * (3 * B.Ξ) ^ m * (2 * (∑ y, wt (B.len (-1)) (x - y) * B.grad (-1) (fun k' => B.tilde (-1) F k' x) k y ^ 2) +
                  L * B.tilde (-1) F k x ^ 2 * ∑ y, wt (B.len (-1)) (x - y) * B.grad (-1) (fun k => B.ρ (-1) k x) k y ^ 2) := by
                rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
                exact sum_congr rfl fun y _ => by ring
            _ ≤ Real.exp 1 * (3 * B.Ξ) ^ m * (2 * (∑ y, wt (B.len (-1)) (x - y) * B.grad (-1) (fun k' => B.tilde (-1) F k' x) k y ^ 2) +
                  L * B.tilde (-1) F k x ^ 2 * (D * B.d (-1))) := by gcongr
            _ = _ := by ring
        refine (sum_le_sum fun x _ => h1 x).trans_eq ?_
        simp only [W, hT, sqNorm]
        rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
        rfl
    _ = ENNReal.ofReal (∫ k, W k ∂B.obsLaw (-1)) := (ofReal_integral_eq_lintegral_ofReal hWi (.of_forall hW0)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [W]
        rw [integral_const_mul, integral_add (hTi.const_mul 2) (hi.const_mul _), integral_const_mul, integral_const_mul]
        have h1 : ∫ k, T k ∂B.obsLaw (-1) ≤ B.d (-1) * 𝒩 := hF.spread
        have h2 := hF.energy
        calc _ ≤ Real.exp 1 * (3 * B.Ξ) ^ m * (2 * (B.d (-1) * 𝒩) + L * D * B.d (-1) * 𝒩) := by gcongr
          _ = Real.exp 1 * (2 + L * D) * (3 * B.Ξ) ^ m * B.d (-1) * 𝒩 := by ring
          _ ≤ _ := by gcongr

end Phi44Eps.Proofs.CoarseDeriv
