module

public import Phi44Eps.Statements.S20.ChainStatements
import Phi44Eps.Proofs.Foundations.ScaleCalculus.Fourth
import Phi44Eps.Proofs.Foundations.ScaleCalculus.Functional
import Phi44Eps.Proofs.S15.Fluctuations.Size
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S20.Chain.Functional
import Phi44Eps.Proofs.S20.Identity.Mean
import Phi44Eps.Proofs.S20.Kernels.Levels
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The fourth moment of the martingale of a function of `h_t`

Paper `paper/phi44eps.tex`, line 9212. The target is `chainFourthMoment`, with the constant `C = 9`. It is `ScaleFourthMoment.Stmt` after the change of variables `r = r₀ e^{-τ}`. The gradient of `M_τ` grows at most polynomially, since `M_τ` is
in the class of line 8660 (`exists_mean_bounds`); so its square is integrable.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix

namespace Phi44Eps.Proofs

namespace LowerIdentity

variable {B : LowerBlock}

/-- The change of variables `r = r_τ`. -/
private theorem integral_len (hr : 0 < B.r₀) {s t : ℝ} (hst : s ≤ t) (b : ℝ → ℝ) :
    (IntervalIntegrable b volume s t → IntegrableOn (fun r => b (Real.log (B.r₀ / r)) / r) (Ioo (B.len t) (B.len s))) ∧
      ∫ r in Ioo (B.len t) (B.len s), b (Real.log (B.r₀ / r)) / r = ∫ τ in s..t, b τ := by
  have hlog (τ : ℝ) : Real.log (B.r₀ / B.len τ) = τ := by
    rw [LowerBlock.len, div_mul_eq_div_div, div_self hr.ne', one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  have him : B.len '' Ioo s t = Ioo (B.len t) (B.len s) := by
    ext r
    have hlt {a c : ℝ} : B.len a < B.len c ↔ c < a := by
      simp only [LowerBlock.len, mul_lt_mul_iff_right₀ hr, Real.exp_lt_exp, neg_lt_neg_iff]
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨hlt.2 hτ.2, hlt.2 hτ.1⟩
    · intro h
      have hr0 : 0 < r := (B.len_pos hr t).trans h.1
      have e : B.len (Real.log (B.r₀ / r)) = r := by
        rw [LowerBlock.len, Real.exp_neg, Real.exp_log (div_pos hr hr0), inv_div, mul_div_cancel₀ _ hr.ne']
      rw [← e] at h
      exact ⟨_, ⟨hlt.1 h.2, hlt.1 h.1⟩, e⟩
  have hd (τ : ℝ) (_ : τ ∈ Ioo s t) : HasDerivWithinAt B.len (-(B.len τ)) (Ioo s t) τ := (LowerKernel.hasDerivAt_len B τ).hasDerivWithinAt
  have hanti : AntitoneOn B.len (Ioo s t) := fun a _ c _ h => LowerKernel.len_anti hr h
  have hf : EqOn (fun τ => (- -(B.len τ)) • (b (Real.log (B.r₀ / B.len τ)) / B.len τ)) b (Ioo s t) := fun τ _ => by
    simp only [hlog, neg_neg, smul_eq_mul]
    exact mul_div_cancel₀ _ (B.len_pos hr τ).ne'
  constructor
  · intro h
    rw [← him, integrableOn_image_iff_integrableOn_deriv_smul_of_antitoneOn measurableSet_Ioo hd hanti, integrableOn_congr_fun hf measurableSet_Ioo]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).1 h).mono_set Ioo_subset_Ioc_self
  · rw [← him, integral_image_eq_integral_deriv_smul_of_antitoneOn measurableSet_Ioo hd hanti, setIntegral_congr_fun measurableSet_Ioo hf, intervalIntegral.integral_of_le hst,
      integral_Ioc_eq_integral_Ioo]

/-- The squared norm of `A ∂F` grows at most polynomially. -/
private theorem exists_gradient_growth {N : ℕ} [NeZero N] (A : Matrix (TorusSite N) (TorusSite N) ℝ) {F : TorusField N → ℝ} (hd : Differentiable ℝ F) {C : ℝ} {m : ℕ} (hC : 0 ≤ C)
    (h : ∀ x y, |F x - F y| ≤ C * (1 + ‖x‖ + ‖y‖) ^ m * ‖x - y‖) :
    Measurable (fun k => sqNorm (A *ᵥ spinGradient F k)) ∧ ∃ C' : ℝ, 0 ≤ C' ∧ ∀ k, sqNorm (A *ᵥ spinGradient F k) ≤ C' * (1 + ‖k‖) ^ (m * 2) := by
  have hp : LowerChainPath.PolyLip C m F := ⟨hC, h⟩
  have hmeas (y : TorusSite N) : Measurable fun k => spinGradient F k y := measurable_fderiv_apply_const ℝ F _
  have hb (k : TorusField N) (y : TorusSite N) : |spinGradient F k y| ≤ C * 3 ^ m * (1 + ‖k‖) ^ m := by
    have h1 := hp.abs_lineDeriv_le k (Pi.single y 1)
    rw [(hd k).lineDeriv_eq_fderiv] at h1
    refine h1.trans ?_
    have h2 : ‖(Pi.single y 1 : TorusField N)‖ ≤ 1 := by rw [Pi.norm_single, norm_one]
    calc C * 3 ^ m * ‖(Pi.single y 1 : TorusField N)‖ * (1 + ‖k‖) ^ m ≤ C * 3 ^ m * 1 * (1 + ‖k‖) ^ m := by gcongr
      _ = _ := by ring
  constructor
  · simp only [sqNorm, Matrix.mulVec, dotProduct]
    exact Finset.measurable_fun_sum _ fun x _ => (Finset.measurable_fun_sum _ fun y _ => (hmeas y).const_mul _).pow_const 2
  · refine ⟨∑ x, ((∑ y, |A x y|) * (C * 3 ^ m)) ^ 2, by positivity, fun k => ?_⟩
    rw [sqNorm, Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    have h1 : |(A *ᵥ spinGradient F k) x| ≤ (∑ y, |A x y|) * (C * 3 ^ m) * (1 + ‖k‖) ^ m := by
      rw [Matrix.mulVec, dotProduct, mul_assoc, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hb k y) (abs_nonneg _)
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq (by rw [mul_pow, pow_mul])

private theorem hasExpGrowth {N : ℕ} [NeZero N] {f : TorusField N → ℝ} {C : ℝ} {m : ℕ} (hC : 0 ≤ C) (h : ∀ x, |f x| ≤ C * (1 + ‖x‖) ^ m) : HasExpGrowth f := by
  refine ⟨C + m, fun x => (h x).trans ?_⟩
  have h1 : (1 + ‖x‖) ^ m ≤ Real.exp ((C + m) * ‖x‖) := by
    calc (1 + ‖x‖) ^ m ≤ Real.exp ‖x‖ ^ m := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ‖x‖]) m
      _ = Real.exp (m * ‖x‖) := (Real.exp_nat_mul _ m).symm
      _ ≤ _ := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x))
  exact mul_le_mul (le_add_of_nonneg_right (Nat.cast_nonneg m)) h1 (by positivity) (by positivity)

end LowerIdentity

open LowerIdentity in
/-- **The martingale of a function of `h_t`** (`Phi44Eps.ChainFourthMoment.Stmt`, line 9212). -/
theorem chainFourthMoment : Phi44Eps.ChainFourthMoment.Stmt := by
  refine ⟨9, by norm_num, fun B hε hε1 hg hr s t hst k f hf Ω _ P φ H hch => ?_⟩
  intro M q
  have hP := hch.isProbabilityMeasure
  have hlt := B.len_pos hr t
  have hls := B.len_pos hr s
  obtain ⟨C, m, hC, hfc, hfg, hfl⟩ := exists_growth hf.polyLipschitz
  have hb : IsChainBase (ENNReal.ofReal (B.len s)) k := ⟨ENNReal.ofReal_pos.2 hls, fun h => absurd h ENNReal.ofReal_ne_top⟩
  have hmem {τ : ℝ} (hτ : s ≤ τ) : B.len τ ∈ chainLengths (ENNReal.ofReal (B.len s)) := ⟨B.len_pos hr τ, ENNReal.ofReal_le_ofReal (LowerKernel.len_anti hr hτ)⟩
  have hlaw {τ : ℝ} (hτ : s ≤ τ) : P.map (H (B.len τ)) = B.stepLaw s τ k := Fluctuations.chain_map_obs hε.le hε1 hg hb hch (hmem hτ)
  have hint {F : B.Fld → ℝ} (hF : Measurable F) {C' : ℝ} {n : ℕ} (hFg : ∀ x, |F x| ≤ C' * (1 + ‖x‖) ^ n) {τ : ℝ} (hτ : s ≤ τ) : Integrable (fun ω => F (B.path H ω τ)) P := by
    have h1 : Integrable F (B.stepLaw s τ k) := integrable_obsLaw hg.1 _ _ k hF hFg
    rw [← hlaw hτ] at h1
    exact (integrable_map_measure hF.aestronglyMeasurable (hch.measurable_obs _ (hmem hτ)).aemeasurable).1 h1
  have hmap {F : B.Fld → ℝ} (hF : Measurable F) {τ : ℝ} (hτ : s ≤ τ) : ∫ ω, F (B.path H ω τ) ∂P = ∫ x, F x ∂B.stepLaw s τ k := by
    rw [← hlaw hτ, integral_map (hch.measurable_obs _ (hmem hτ)).aemeasurable hF.aestronglyMeasurable]
    rfl
  -- the mean of `f(h_t)` given `h_τ`
  have hMs (τ : ℝ) : M τ = scaleMean B.N B.ε B.g B.lam (B.len t) (fun p => f p.2) (B.len τ) := by
    funext k'
    simp only [M, scaleMean, LowerBlock.stepLaw, torusObsLaw]
    exact integral_map measurable_snd.aemeasurable hfc.aestronglyMeasurable
  have hMt : M t = f := by
    funext k'
    simp only [M, LowerBlock.stepLaw]
    rw [ObsLaws.obsLaw_self hg.1 hlt, integral_dirac]
  have hgF : HasExpGrowth fun p : B.Fld × B.Fld => f p.2 := by
    obtain ⟨c, hc⟩ := hasExpGrowth hC hfg
    refine ⟨|c|, fun p => (hc p.2).trans (mul_le_mul (le_abs_self c) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg _))⟩
    exact mul_le_mul (le_abs_self c) (norm_snd_le p) (norm_nonneg _) (abs_nonneg _)
  have hMd {τ : ℝ} (hτ : τ ∈ Icc s t) : Differentiable ℝ (M τ) := by
    rcases hτ.2.eq_or_lt with h | h
    · rw [h, hMt]
      exact hf.differentiable
    · have h1 : B.len t < B.len τ := by
        simp only [LowerBlock.len, mul_lt_mul_iff_right₀ hr, Real.exp_lt_exp, neg_lt_neg_iff]
        exact h
      have h2 := (scaleFunctional B.N B.ε B.g B.lam (.ofReal (B.len s)) k (B.len t) (B.len τ) (B.len τ) hε.le hε1 hg hb hlt h1 le_rfl (hmem hτ.1).2 (fun p => f p.2) (fun x => x)
        (hfc.measurable.comp measurable_snd) hgF contDiff_id ⟨0, 0, fun x => by simp⟩).1 _ ⟨le_rfl, le_rfl⟩ |>.1
      rw [hMs]
      exact h2.differentiable (by simp)
  have hMl {τ : ℝ} (hτ : τ ∈ Icc s t) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ x y, |M τ x - M τ y| ≤ C' * (1 + ‖x‖ + ‖y‖) ^ m * ‖x - y‖ := by
    obtain ⟨A, hA, h⟩ := exists_mean_bounds (N := B.N) hε.le hε1 hg (B.len_pos hr τ) ⟨hlt, LowerKernel.len_anti hr hτ.2⟩ m
    exact ⟨C * A, mul_nonneg hC hA, (h f C hfc hC hfg (B.len t) ⟨le_rfl, LowerKernel.len_anti hr hτ.2⟩).2 hfl⟩
  have hq {τ : ℝ} (hτ : τ ∈ Icc s t) : Measurable (q τ) ∧ ∃ C' : ℝ, 0 ≤ C' ∧ ∀ x, q τ x ≤ C' * (1 + ‖x‖) ^ (m * 2) := by
    obtain ⟨C', hC', h⟩ := hMl hτ
    exact exists_gradient_growth _ (hMd hτ) hC' h
  have hq0 (τ : ℝ) (x : B.Fld) : 0 ≤ q τ x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨fun τ hτ => ⟨hMd hτ, ?_⟩, ?_, fun b hbi hbq => ?_⟩
  · obtain ⟨h1, C', hC', h2⟩ := hq hτ
    refine hint (h1.pow_const 2) (C' := C' ^ 2) (n := m * 2 * 2) (fun x => ?_) hτ.1
    rw [abs_of_nonneg (sq_nonneg _), pow_mul _ (m * 2) 2, ← mul_pow]
    exact pow_le_pow_left₀ (hq0 τ x) (h2 x) 2
  · refine hint (F := fun x => (f x - M s k) ^ 4) ((hfc.measurable.sub_const _).pow_const 4) (C' := (C + |M s k|) ^ 4) (n := m * 4) (fun x => ?_) hst
    rw [abs_pow, pow_mul, ← mul_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 4
    rw [add_mul]
    exact add_le_add (hfg x) (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (by linarith [norm_nonneg x])))
  rw [hmap (F := fun x => (f x - M s k) ^ 4) ((hfc.measurable.sub_const _).pow_const 4) hst]
  rcases hst.eq_or_lt with rfl | hlts
  · have h1 : B.stepLaw s s k = Measure.dirac k := ObsLaws.obsLaw_self hg.1 hls k
    rw [h1, integral_dirac, hMt, sub_self, intervalIntegral.integral_same]
    norm_num
  have hlen : B.len t < B.len s := by
    simp only [LowerBlock.len, mul_lt_mul_iff_right₀ hr, Real.exp_lt_exp, neg_lt_neg_iff]
    exact hlts
  obtain ⟨hv1, hv2⟩ := integral_len hr hst b
  have hmain := scaleFourthMoment B.N B.ε B.g B.lam (B.len t) (B.len s) k hε.le hε1 hg hlt hlen f (fun r => b (Real.log (B.r₀ / r)) / r) hfc.measurable (hasExpGrowth hC hfg)
    (hv1 hbi) fun r hr' => ?_
  · have h1 := hmain.2
    rw [hv2] at h1
    have h2 := (Real.sqrt_le_iff.1 h1).2
    refine h2.trans_eq ?_
    ring
  -- the rate of the quadratic variation
  have hr0 : 0 < r := hlt.trans hr'.1
  set τ := Real.log (B.r₀ / r) with hτd
  have e : B.len τ = r := by rw [LowerBlock.len, hτd, Real.exp_neg, Real.exp_log (div_pos hr hr0), inv_div, mul_div_cancel₀ _ hr.ne']
  have hτ : τ ∈ Icc s t := by
    rw [← e] at hr'
    simp only [LowerBlock.len, mem_Ioo, mul_lt_mul_iff_right₀ hr, Real.exp_lt_exp, neg_lt_neg_iff] at hr'
    exact ⟨hr'.2.le, hr'.1.le⟩
  have hc : 0 ≤ alphaExp B.ε * cutMass B.ε r := by
    rw [← e]
    exact mul_nonneg (by have := (LowerKernel.alpha_bounds hε hε1).1; exact le_trans (by norm_num) this) (LowerKernel.d_pos hε hε1 hr τ).le
  have hqe (x : B.Fld) : q τ x = alphaExp B.ε * cutMass B.ε r * scaleGradientSq B.N B.ε B.g B.lam (B.len t) (fun p => f p.2) r x := by
    have h1 : chainNoiseMatrix B.N B.ε B.r₀ τ = √(alphaExp B.ε * cutMass B.ε r) • halfSmoothMatrix B.N r := by
      ext x y
      have e' : B.r₀ * Real.exp (-τ) = r := e
      rw [chainNoiseMatrix, e']
      rfl
    simp only [q]
    rw [h1, hMs, e, scaleGradientSq, Matrix.smul_mulVec, sqNorm, sqNorm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt hc]
  obtain ⟨h1, h2⟩ := hbq τ hτ
  rw [hmap (F := fun x => q τ x ^ 2) ((hq hτ).1.pow_const 2) hτ.1, LowerBlock.stepLaw, e] at h2
  simp only [hqe, mul_pow] at h2
  rw [integral_const_mul] at h2
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hr0.le
  refine le_of_sq_le_sq ?_ h1
  rw [mul_pow, mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  exact h2

end Phi44Eps.Proofs
