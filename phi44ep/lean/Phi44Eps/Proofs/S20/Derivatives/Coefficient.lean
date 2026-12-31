module

public import Phi44Eps.Statements.S20.DerivativeStatements
import Phi44Eps.Proofs.S20.Chain.Smoothing
import Phi44Eps.Proofs.S20.Derivatives.Back
import Phi44Eps.Proofs.S20.Derivatives.CoarseMean
import Phi44Eps.Proofs.S20.Derivatives.Cut
import Phi44Eps.Proofs.S20.Identity.Back
import Phi44Eps.Proofs.S20.Identity.Psi
import Phi44Eps.Proofs.S20.Weights.Covariance
import Phi44Eps.Proofs.S20.Weights.Size
import Phi44Eps.Proofs.S20.Weights.Transfer
import Phi44Eps.Proofs.S20.Weights.Truncated
import Mathlib.Analysis.Calculus.LineDeriv.Measurable

/-!
# Derivatives of the coefficient `w̄` in the coarse field

Paper `paper/phi44eps.tex`, Lemma 20.14, e.lower.dw, e.lower.graddw, e.lower.ddw, lines 9255–9266. The function `w̄(x)` is the mean of `f = ϑ(ρ_{-1}(x)/Ξ) w̃(x)` given `h_0`, and `∂_y w̄(x)` is the mean of `∂_y f`. The first bound is Jensen's
inequality. The others are Lemma 20.2(ii) for `f` and for `∂_{y'} f`; in the last one the factor `1 + |y-y'|/r₀` is at most the sum of `1 + |x-y|/r₀` and `1 + |x-y'|/r₀`, and the second derivatives commute.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace Phi44Eps.Proofs

namespace CoarseDeriv

open LowerIdentity MovingWeights LowerKernel

/-- Lemma 20.2(ii) for the levels `-1` and `0`. -/
theorem smoothing_back : ∃ A : ℝ, 0 < A ∧ ∀ B : LowerBlock, 0 < B.ε → B.ε ≤ 1 / 5 → 0 < B.r₀ → ∀ f : B.Fld → ℝ, Measurable f → (∃ (a : ℝ) (m : ℕ), ∀ k, |f k| ≤ a * (1 + ‖k‖) ^ m) → ∀ k : B.Fld,
    ∑ y, B.grad 0 (B.back (-1) 0 f) k y ^ 2 ≤ A * B.d 0 * B.back (-1) 0 (fun k => f k ^ 2) k ∧
    B.sqGrad (B.grad 0 (B.back (-1) 0 f) k) ≤ A * B.d 0 * B.r₀ ^ (-2 : ℝ) * B.back (-1) 0 (fun k => f k ^ 2) k := by
  obtain ⟨A, hA, h⟩ := lowerChainSmoothing
  refine ⟨A, hA, fun B hε hε1 hr f hf hb k => ?_⟩
  have h1 := (h B.N B.ε ⟨hε.le, hε1⟩ (B.len 0) (B.len_pos hr 0) f hf hb).2 k
  have e1 : Real.exp 1 * B.len 0 = B.len (-1) := by simp [LowerBlock.len, mul_comm]
  have e0 : B.len 0 = B.r₀ := by simp [LowerBlock.len]
  rw [e1] at h1
  refine ⟨h1.1, ?_⟩
  have h2 := h1.2
  rw [show B.len 0 ^ (-2 : ℝ) = B.r₀ ^ (-2 : ℝ) by rw [e0]] at h2
  exact h2

private theorem real_bound {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} (hm : Measurable f) (h0 : ∀ x, 0 ≤ f x) {K : ℝ} (hK : 0 ≤ K) (h : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal K) :
    Integrable f μ ∧ ∫ x, f x ∂μ ≤ K := by
  have hi : Integrable f μ := ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall h0)).2 (h.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall h0)] at h
  exact (ENNReal.ofReal_le_ofReal_iff hK).1 h

/-- The three bounds, with explicit constants. -/
private theorem exists_coefficient (G : GoodTorusConstants) {c C : ℝ} (hc : 0 < c) (m : ℕ) : ∃ A : ℝ, 0 < A ∧ ∀ (S : StaticConstants) (B : LowerBlock) (R : ℝ), Facts S G c C B R → 2 ≤ B.Ξ →
    ∀ (C₁ C₂ : ℝ) (F : B.Fld → ℝ) (𝒩 : ℝ), B.IsAdmissible C₁ C₂ (-1) F 𝒩 →
      (Integrable (fun k => ∑ x, ∑ y, B.ρ 0 k x ^ m * wt B.r₀ (x - y) * B.grad 0 (fun k' => B.wbar F k' x) k y ^ 2) (B.obsLaw 0) ∧
        ∫ k, ∑ x, ∑ y, B.ρ 0 k x ^ m * wt B.r₀ (x - y) * B.grad 0 (fun k' => B.wbar F k' x) k y ^ 2 ∂B.obsLaw 0 ≤ A * (3 * B.Ξ) ^ m * B.d 0 * 𝒩) ∧
      (Integrable (fun k => ∑ x, B.ρ 0 k x ^ m * B.sqGrad (B.grad 0 (fun k' => B.wbar F k' x) k)) (B.obsLaw 0) ∧
        ∫ k, ∑ x, B.ρ 0 k x ^ m * B.sqGrad (B.grad 0 (fun k' => B.wbar F k' x) k) ∂B.obsLaw 0 ≤ A * (3 * B.Ξ) ^ m * B.d 0 * B.r₀ ^ (-2 : ℝ) * 𝒩) ∧
      Integrable (fun k => ∑ x, ∑ y, ∑ y', B.ρ 0 k x ^ m * wt B.r₀ (y - y') * B.gradTwo (fun k' => B.wbar F k' x) k y y' ^ 2) (B.obsLaw 0) ∧
        ∫ k, ∑ x, ∑ y, ∑ y', B.ρ 0 k x ^ m * wt B.r₀ (y - y') * B.gradTwo (fun k' => B.wbar F k' x) k y y' ^ 2 ∂B.obsLaw 0 ≤ A * (3 * B.Ξ) ^ m * B.d 0 ^ 2 * 𝒩 := by
  obtain ⟨A, hA, hmean⟩ := exists_mean G hc (C := C) m
  obtain ⟨D, hD, hspread⟩ := cut_spread C
  obtain ⟨E, hE, hsm⟩ := smoothing_back
  refine ⟨A * D + E * A + 2 * E * (A * D), by positivity, fun S B R hB hΞ C₁ C₂ F 𝒩 hF => ?_⟩
  have hr := hB.r_pos
  have hd := hB.d_pos 0
  have h𝒩 := hF.pos
  have hl : 0 ≤ B.last := last_nonneg hB.ε_pos
  have h3Ξ : 0 ≤ (3 * B.Ξ) ^ m := pow_nonneg (by linarith) m
  have hw0 (z : TorusSite B.N) : 0 ≤ wt B.r₀ z := (wt_pos hr z).le
  have hρ0 (k : B.Fld) (x : TorusSite B.N) : 0 ≤ B.ρ 0 k x ^ m := pow_nonneg (zero_le_one.trans (one_le_rho hr 0 k x)) m
  have hpl (x : TorusSite B.N) := polyLipschitz_cutTilde hr hF.trial x
  have hfm (x : TorusSite B.N) : Measurable (cutTilde B F x) := by
    obtain ⟨_, _, h⟩ := exists_polyLip (hpl x)
    exact h.locallyLipschitz.continuous.measurable
  have hfb (x : TorusSite B.N) : ∃ (a : ℝ) (n : ℕ), ∀ k, |cutTilde B F x k| ≤ a * (1 + ‖k‖) ^ n := by
    obtain ⟨_, _, h⟩ := exists_polyLip (hpl x)
    exact ⟨_, _, h.growth⟩
  let Φ (x y : TorusSite B.N) : B.Fld → ℝ := fun k => B.grad (-1) (cutTilde B F x) k y
  have hΦ (x y : TorusSite B.N) : Measurable (Φ x y) := measurable_grad (hpl x) (-1) y
  have hC2 (x : TorusSite B.N) : ContDiff ℝ 2 fun k => B.wbar F k x := contDiff_back hB.ε_pos hB.ε_le hr (by norm_num) (hpl x)
  have hg1 (x y : TorusSite B.N) : (fun k => B.grad 0 (fun k' => B.wbar F k' x) k y) = B.back (-1) 0 (Φ x y) := funext fun k => grad_back hB.ε_pos hB.ε_le hr (by norm_num) (hpl x) k y
  have hg2 (x y y' : TorusSite B.N) (k : B.Fld) : B.gradTwo (fun k' => B.wbar F k' x) k y y' = B.grad 0 (B.back (-1) 0 (Φ x y')) k y := by
    rw [LowerBlock.gradTwo, hg1]
  have hmg (x y : TorusSite B.N) : Measurable fun k => B.grad 0 (fun k' => B.wbar F k' x) k y := measurable_lineDeriv (hC2 x).continuous
  have hmg2 (x y y' : TorusSite B.N) : Measurable fun k => B.gradTwo (fun k' => B.wbar F k' x) k y y' := by
    have h1 : Continuous fun k => B.grad 0 (fun k' => B.wbar F k' x) k y' := by
      have h2 : (fun k => B.grad 0 (fun k' => B.wbar F k' x) k y') = fun k => fderiv ℝ (fun k' => B.wbar F k' x) k (cutColumn B.N B.ε (B.len 0) y') :=
        funext fun k => grad_eq ((hC2 x).differentiable (by norm_num)) 0 k y'
      rw [h2]
      exact ((hC2 x).continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact measurable_lineDeriv h1
  have hmρ (x : TorusSite B.N) : Measurable fun k : B.Fld => B.ρ 0 k x ^ m := (measurable_rho B 0 x).pow_const m
  -- the two sums of weighted squares
  have hms (x y : TorusSite B.N) (a : ℝ) : Measurable fun k => ENNReal.ofReal (B.ρ 0 k x ^ m * a) * sqMean B (Φ x y) k := ((hmρ x).mul_const a).ennreal_ofReal.mul (measurable_sqMean (hΦ x y))
  have hms0 (x : TorusSite B.N) (a : ℝ) : Measurable fun k => ENNReal.ofReal (B.ρ 0 k x ^ m * a) * sqMean B (cutTilde B F x) k := ((hmρ x).mul_const a).ennreal_ofReal.mul (measurable_sqMean (hfm x))
  have hconst {f : B.Fld → ℝ} (hf : Measurable f) (x : TorusSite B.N) {a : ℝ} (ha : 0 ≤ a) :
      ∫⁻ k, ENNReal.ofReal (B.ρ 0 k x ^ m * a) * sqMean B f k ∂B.obsLaw 0 ≤ ENNReal.ofReal A * ∫⁻ k, ENNReal.ofReal (a * (f k ^ 2 * (1 + B.ρ (-1) k x) ^ m)) ∂B.obsLaw (-1) := by
    have e1 : ∀ k, ENNReal.ofReal (B.ρ 0 k x ^ m * a) * sqMean B f k = ENNReal.ofReal a * (ENNReal.ofReal (B.ρ 0 k x ^ m) * sqMean B f k) := fun k => by
      rw [ENNReal.ofReal_mul (hρ0 k x), mul_comm (ENNReal.ofReal (B.ρ 0 k x ^ m)), mul_assoc]
    have h1 : Measurable fun k : B.Fld => ENNReal.ofReal (B.ρ 0 k x ^ m) * sqMean B f k := (hmρ x).ennreal_ofReal.mul (measurable_sqMean hf)
    have h2 : Measurable fun k : B.Fld => ENNReal.ofReal (f k ^ 2 * (1 + B.ρ (-1) k x) ^ m) := ((hf.pow_const 2).mul (((measurable_rho B (-1) x).const_add 1).pow_const m)).ennreal_ofReal
    simp only [e1, ENNReal.ofReal_mul ha]
    rw [lintegral_const_mul _ h1, lintegral_const_mul _ h2, mul_left_comm]
    exact mul_le_mul_right (hmean S B R hB hl f hf x) _
  have hE0 (a : ℝ) (ha : 0 ≤ a) : ∑ x, ∫⁻ k, ENNReal.ofReal (B.ρ 0 k x ^ m * a) * sqMean B (cutTilde B F x) k ∂B.obsLaw 0 ≤ ENNReal.ofReal (A * a * ((3 * B.Ξ) ^ m * 𝒩)) := by
    refine (sum_le_sum fun x _ => hconst (hfm x) x ha).trans ?_
    have h2 (x : TorusSite B.N) : Measurable fun k : B.Fld => ENNReal.ofReal (cutTilde B F x k ^ 2 * (1 + B.ρ (-1) k x) ^ m) :=
      (((hfm x).pow_const 2).mul (((measurable_rho B (-1) x).const_add 1).pow_const m)).ennreal_ofReal
    simp only [ENNReal.ofReal_mul ha, lintegral_const_mul _ (h2 _)]
    rw [← mul_sum, ← mul_sum, ENNReal.ofReal_mul (mul_nonneg hA.le ha), ENNReal.ofReal_mul hA.le, mul_assoc]
    exact mul_le_mul_right (mul_le_mul_right (cut_energy hB hΞ hF m) _) _
  have hE1 (a : ℝ) (ha : 0 ≤ a) : ∑ x, ∑ y, ∫⁻ k, ENNReal.ofReal (B.ρ 0 k x ^ m * (a * wt B.r₀ (x - y))) * sqMean B (Φ x y) k ∂B.obsLaw 0 ≤ ENNReal.ofReal (A * a * (D * (3 * B.Ξ) ^ m * B.d 0 * 𝒩)) := by
    refine (sum_le_sum fun x _ => sum_le_sum fun y _ => hconst (hΦ x y) x (mul_nonneg ha (hw0 (x - y)))).trans ?_
    have h2 (x y : TorusSite B.N) : Measurable fun k : B.Fld => ENNReal.ofReal (wt B.r₀ (x - y) * (Φ x y k ^ 2 * (1 + B.ρ (-1) k x) ^ m)) :=
      ((((hΦ x y).pow_const 2).mul (((measurable_rho B (-1) x).const_add 1).pow_const m)).const_mul _).ennreal_ofReal
    simp only [mul_assoc a, ENNReal.ofReal_mul ha, lintegral_const_mul _ (h2 _ _)]
    simp only [← mul_sum]
    rw [ENNReal.ofReal_mul (mul_nonneg hA.le ha), ENNReal.ofReal_mul hA.le, mul_assoc]
    exact mul_le_mul_right (mul_le_mul_right (hspread S G c B R hB hl hΞ C₁ C₂ F 𝒩 hF m) _) _
  refine ⟨real_bound ?_ (fun k => sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (mul_nonneg (hρ0 k x) (hw0 _)) (sq_nonneg _)) (by positivity) ?_,
    real_bound ?_ (fun k => sum_nonneg fun x _ => mul_nonneg (hρ0 k x) (sum_nonneg fun i _ => sum_nonneg fun y _ => sq_nonneg _)) (by positivity) ?_,
    real_bound ?_ (fun k => sum_nonneg fun x _ => sum_nonneg fun y _ => sum_nonneg fun y' _ => mul_nonneg (mul_nonneg (hρ0 k x) (hw0 _)) (sq_nonneg _)) (by positivity) ?_⟩
  · exact Finset.measurable_fun_sum _ fun x _ => Finset.measurable_fun_sum _ fun y _ => ((hmρ x).mul_const _).mul ((hmg x y).pow_const 2)
  · calc _ ≤ ∫⁻ k, ∑ x, ∑ y, ENNReal.ofReal (B.ρ 0 k x ^ m * (1 * wt B.r₀ (x - y))) * sqMean B (Φ x y) k ∂B.obsLaw 0 := by
          refine lintegral_mono fun k => ?_
          rw [ENNReal.ofReal_sum_of_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (mul_nonneg (hρ0 k x) (hw0 _)) (sq_nonneg _)]
          refine sum_le_sum fun x _ => ?_
          rw [ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (mul_nonneg (hρ0 k x) (hw0 _)) (sq_nonneg _)]
          refine sum_le_sum fun y _ => ?_
          rw [ENNReal.ofReal_mul (mul_nonneg (hρ0 k x) (hw0 _)), one_mul, congrFun (hg1 x y) k]
          exact mul_le_mul_right (ofReal_back_sq_le (hΦ x y) k) _
      _ ≤ _ := by
          rw [lintegral_finsetSum _ fun x _ => Finset.measurable_fun_sum _ fun y _ => hms x y _]
          simp only [lintegral_finsetSum _ fun y (_ : y ∈ univ) => hms _ y _]
          refine (hE1 1 zero_le_one).trans (ENNReal.ofReal_le_ofReal ?_)
          have h1 : 0 ≤ (3 * B.Ξ) ^ m * B.d 0 * 𝒩 := by positivity
          calc A * 1 * (D * (3 * B.Ξ) ^ m * B.d 0 * 𝒩) = A * D * ((3 * B.Ξ) ^ m * B.d 0 * 𝒩) := by ring
            _ ≤ (A * D + E * A + 2 * E * (A * D)) * ((3 * B.Ξ) ^ m * B.d 0 * 𝒩) := mul_le_mul_of_nonneg_right (by nlinarith [mul_pos hE hA, mul_pos hE (mul_pos hA hD)]) h1
            _ = _ := by ring
  · refine Finset.measurable_fun_sum _ fun x _ => (hmρ x).mul (Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun y _ => ?_)
    exact ((hmg x _).sub (hmg x _)).pow_const 2
  · have hq : 0 ≤ B.r₀ ^ (-2 : ℝ) := Real.rpow_nonneg hr.le _
    have ha : 0 ≤ E * B.d 0 * B.r₀ ^ (-2 : ℝ) := by positivity
    calc _ ≤ ∫⁻ k, ∑ x, ENNReal.ofReal (B.ρ 0 k x ^ m * (E * B.d 0 * B.r₀ ^ (-2 : ℝ))) * sqMean B (cutTilde B F x) k ∂B.obsLaw 0 := by
          refine lintegral_mono fun k => ?_
          rw [ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (hρ0 k x) (sum_nonneg fun i _ => sum_nonneg fun y _ => sq_nonneg _)]
          refine sum_le_sum fun x _ => ?_
          have h1 := (hsm B hB.ε_pos hB.ε_le hr _ (hfm x) (hfb x) k).2
          refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h1 (hρ0 k x))).trans ?_
          rw [← mul_assoc, ENNReal.ofReal_mul (mul_nonneg (hρ0 k x) ha)]
          exact mul_le_mul_right (ofReal_back_le (hfm x) k) _
      _ ≤ _ := by
          rw [lintegral_finsetSum _ fun x _ => hms0 x _]
          refine (hE0 _ ha).trans (ENNReal.ofReal_le_ofReal ?_)
          have h1 : 0 ≤ (3 * B.Ξ) ^ m * B.d 0 * B.r₀ ^ (-2 : ℝ) * 𝒩 := by positivity
          calc A * (E * B.d 0 * B.r₀ ^ (-2 : ℝ)) * ((3 * B.Ξ) ^ m * 𝒩) = E * A * ((3 * B.Ξ) ^ m * B.d 0 * B.r₀ ^ (-2 : ℝ) * 𝒩) := by ring
            _ ≤ (A * D + E * A + 2 * E * (A * D)) * ((3 * B.Ξ) ^ m * B.d 0 * B.r₀ ^ (-2 : ℝ) * 𝒩) := mul_le_mul_of_nonneg_right (by nlinarith [mul_pos hA hD, mul_pos hE (mul_pos hA hD)]) h1
            _ = _ := by ring
  · exact Finset.measurable_fun_sum _ fun x _ => Finset.measurable_fun_sum _ fun y _ => Finset.measurable_fun_sum _ fun y' _ => ((hmρ x).mul_const _).mul ((hmg2 x y y').pow_const 2)
  · have ha : 0 ≤ 2 * E * B.d 0 := by positivity
    calc _ ≤ ∫⁻ k, ∑ x, ∑ y', ENNReal.ofReal (B.ρ 0 k x ^ m * (2 * E * B.d 0 * wt B.r₀ (x - y'))) * sqMean B (Φ x y') k ∂B.obsLaw 0 := by
          refine lintegral_mono fun k => ?_
          rw [ENNReal.ofReal_sum_of_nonneg fun x _ => sum_nonneg fun y _ => sum_nonneg fun y' _ => mul_nonneg (mul_nonneg (hρ0 k x) (hw0 _)) (sq_nonneg _)]
          refine sum_le_sum fun x _ => ?_
          set J : TorusSite B.N → TorusSite B.N → ℝ := fun y y' => B.gradTwo (fun k' => B.wbar F k' x) k y y' ^ 2 with hJ
          have hJc (y y' : TorusSite B.N) : J y y' = J y' y := by simp only [hJ, gradTwo_comm (hC2 x) k y y']
          have hJ0 (y y' : TorusSite B.N) : 0 ≤ J y y' := sq_nonneg _
          have h1 : ∑ y, ∑ y', B.ρ 0 k x ^ m * wt B.r₀ (y - y') * J y y' ≤ ∑ y', B.ρ 0 k x ^ m * (2 * E * B.d 0 * wt B.r₀ (x - y')) * B.back (-1) 0 (fun k => Φ x y' k ^ 2) k := by
            have h2 (y y' : TorusSite B.N) : wt B.r₀ (y - y') ≤ wt B.r₀ (x - y) + wt B.r₀ (x - y') := by
              have h3 := torusNorm_add_le (y - x) (x - y')
              rw [sub_add_sub_cancel] at h3
              have h4 := wt_sub_comm B.r₀ x y
              rw [h4, wt, wt, wt]
              have h5 := div_le_div_of_nonneg_right h3 hr.le
              rw [add_div] at h5
              linarith
            have h3 (y' : TorusSite B.N) : ∑ y, J y y' ≤ E * B.d 0 * B.back (-1) 0 (fun k => Φ x y' k ^ 2) k := by
              simp only [hJ, hg2]
              exact (hsm B hB.ε_pos hB.ε_le hr _ (hΦ x y') (grad_growth (hpl x) (-1) y') k).1
            calc _ ≤ ∑ y, ∑ y', B.ρ 0 k x ^ m * (wt B.r₀ (x - y) + wt B.r₀ (x - y')) * J y y' :=
                  sum_le_sum fun y _ => sum_le_sum fun y' _ => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h2 y y') (hρ0 k x)) (hJ0 y y')
              _ = ∑ y, ∑ y', B.ρ 0 k x ^ m * wt B.r₀ (x - y) * J y y' + ∑ y, ∑ y', B.ρ 0 k x ^ m * wt B.r₀ (x - y') * J y y' := by
                  rw [← sum_add_distrib]
                  refine sum_congr rfl fun y _ => ?_
                  rw [← sum_add_distrib]
                  exact sum_congr rfl fun y' _ => by ring
              _ = 2 * ∑ y', B.ρ 0 k x ^ m * wt B.r₀ (x - y') * ∑ y, J y y' := by
                  have e1 : ∑ y, ∑ y', B.ρ 0 k x ^ m * wt B.r₀ (x - y) * J y y' = ∑ y', B.ρ 0 k x ^ m * wt B.r₀ (x - y') * ∑ y, J y y' := by
                    refine sum_congr rfl fun y _ => ?_
                    rw [mul_sum]
                    exact sum_congr rfl fun y' _ => by rw [hJc]
                  have e2 : ∑ y, ∑ y', B.ρ 0 k x ^ m * wt B.r₀ (x - y') * J y y' = ∑ y', B.ρ 0 k x ^ m * wt B.r₀ (x - y') * ∑ y, J y y' := by
                    rw [sum_comm]
                    exact sum_congr rfl fun y' _ => by rw [mul_sum]
                  rw [e1, e2, two_mul]
              _ ≤ 2 * ∑ y', B.ρ 0 k x ^ m * wt B.r₀ (x - y') * (E * B.d 0 * B.back (-1) 0 (fun k => Φ x y' k ^ 2) k) :=
                  mul_le_mul_of_nonneg_left (sum_le_sum fun y' _ => mul_le_mul_of_nonneg_left (h3 y') (mul_nonneg (hρ0 k x) (hw0 _))) zero_le_two
              _ = _ := by
                  rw [mul_sum]
                  exact sum_congr rfl fun y' _ => by ring
          refine (ENNReal.ofReal_le_ofReal h1).trans ?_
          have h4 (y' : TorusSite B.N) : 0 ≤ B.ρ 0 k x ^ m * (2 * E * B.d 0 * wt B.r₀ (x - y')) := mul_nonneg (hρ0 k x) (mul_nonneg ha (hw0 _))
          have h5 (y' : TorusSite B.N) : 0 ≤ B.back (-1) 0 (fun k => Φ x y' k ^ 2) k := integral_nonneg fun z => sq_nonneg _
          rw [ENNReal.ofReal_sum_of_nonneg fun y' _ => mul_nonneg (h4 y') (h5 y')]
          refine sum_le_sum fun y' _ => ?_
          rw [ENNReal.ofReal_mul (h4 y')]
          exact mul_le_mul_right (ofReal_back_le (hΦ x y') k) _
      _ ≤ _ := by
          rw [lintegral_finsetSum _ fun x _ => Finset.measurable_fun_sum _ fun y _ => hms x y _]
          simp only [lintegral_finsetSum _ fun y (_ : y ∈ univ) => hms _ y _]
          refine (hE1 _ ha).trans (ENNReal.ofReal_le_ofReal ?_)
          have h1 : 0 ≤ (3 * B.Ξ) ^ m * B.d 0 ^ 2 * 𝒩 := by positivity
          calc A * (2 * E * B.d 0) * (D * (3 * B.Ξ) ^ m * B.d 0 * 𝒩) = 2 * E * (A * D) * ((3 * B.Ξ) ^ m * B.d 0 ^ 2 * 𝒩) := by ring
            _ ≤ (A * D + E * A + 2 * E * (A * D)) * ((3 * B.Ξ) ^ m * B.d 0 ^ 2 * 𝒩) := mul_le_mul_of_nonneg_right (by nlinarith [mul_pos hE hA, mul_pos hA hD]) h1
            _ = _ := by ring

end CoarseDeriv

open CoarseDeriv MovingWeights LowerKernel

/-- **Lemma 20.14, the coefficient `w̄`** (e.lower.dw, e.lower.graddw, e.lower.ddw). None of the three hypotheses is needed. -/
theorem lowerDerivativesCoefficient_of (_h1 : Phi44Eps.LowerResponse.Stmt) (_h2 : Phi44Eps.LowerFluctuation.Stmt) (_h3 : Phi44Eps.LowerSquareSize.Stmt) : Phi44Eps.LowerDerivatives.partCoefficient.Stmt := by
  refine (forLowerBlocks_of_facts (ι := ℝ × ℕ) (P := fun p C B => ∀ (F : B.Fld → ℝ) (𝒩 : ℝ), B.HasInput p.1 F 𝒩 →
    let first : B.Fld → ℝ := fun k => ∑ x, ∑ y, B.ρ 0 k x ^ p.2 * (1 + torusNorm (x - y) / B.r₀) * B.grad 0 (fun k' => B.wbar F k' x) k y ^ 2
    let mixed : B.Fld → ℝ := fun k => ∑ x, B.ρ 0 k x ^ p.2 * B.sqGrad (B.grad 0 (fun k' => B.wbar F k' x) k)
    let second : B.Fld → ℝ := fun k => ∑ x, ∑ y, ∑ y', B.ρ 0 k x ^ p.2 * (1 + torusNorm (y - y') / B.r₀) * B.gradTwo (fun k' => B.wbar F k' x) k y y' ^ 2
    (∀ x, ContDiff ℝ 2 fun k => B.wbar F k x) ∧
    (Integrable first (B.obsLaw 0) ∧ ∫ k, first k ∂B.obsLaw 0 ≤ B.Ξ ^ C * B.d 0 * 𝒩) ∧
    (Integrable mixed (B.obsLaw 0) ∧ ∫ k, mixed k ∂B.obsLaw 0 ≤ B.Ξ ^ C * B.d 0 * B.r₀ ^ (-2 : ℝ) * 𝒩) ∧
    Integrable second (B.obsLaw 0) ∧ ∫ k, second k ∂B.obsLaw 0 ≤ B.Ξ ^ C * B.d 0 ^ 2 * 𝒩) ?_).mono fun _ h G => (h G).mono fun _ _ h C₁ m => h (C₁, m)
  rintro S G c C _ hc _ ⟨C₁, m⟩
  obtain ⟨A, hA, h⟩ := exists_coefficient G hc (C := C) m
  refine ⟨m + 2 * (A * 3 ^ m), by positivity, fun B R hB hΞ F 𝒩 hIn => ?_⟩
  obtain ⟨C₂, -, hF⟩ := hIn
  have hr := hB.r_pos
  have hd := hB.d_pos 0
  have h𝒩 := hF.pos
  have hq : 0 ≤ B.r₀ ^ (-2 : ℝ) := Real.rpow_nonneg hr.le _
  have hΞ0 : 0 < B.Ξ := by linarith
  have habs : A * (3 * B.Ξ) ^ m ≤ B.Ξ ^ (m + 2 * (A * 3 ^ m)) := by
    rw [Real.rpow_add hΞ0, Real.rpow_natCast]
    have h1 := le_rpow_self hΞ (a := A * 3 ^ m) (by positivity)
    calc A * (3 * B.Ξ) ^ m = B.Ξ ^ m * (A * 3 ^ m) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  obtain ⟨⟨i1, b1⟩, ⟨i2, b2⟩, i3, b3⟩ := h S B R hB hΞ C₁ C₂ F 𝒩 hF
  refine ⟨fun x => contDiff_back hB.ε_pos hB.ε_le hr (by norm_num) (polyLipschitz_cutTilde hr hF.trial x), ⟨i1, b1.trans ?_⟩, ⟨i2, b2.trans ?_⟩, i3, b3.trans ?_⟩
  · gcongr
  · gcongr
  · gcongr

end Phi44Eps.Proofs
