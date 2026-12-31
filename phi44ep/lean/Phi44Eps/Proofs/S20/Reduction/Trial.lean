module

public import Phi44Eps.Proofs.S20.Weights.Setting
import Phi44Eps.Proofs.S20.Chain.Functional
import Phi44Eps.Proofs.S20.Identity.Back
import Phi44Eps.Proofs.S20.Identity.PsiBar
import Phi44Eps.Proofs.S20.Identity.Mean
import Phi44Eps.Proofs.S20.Identity.Smoothing
import Phi44Eps.Proofs.S20.Identity.Tame
import Phi44Eps.Proofs.S20.Weights.Means
import Phi44Eps.Proofs.S20.Weights.Size
import Phi44Eps.Proofs.S20.Weights.Truncated
import Mathlib.Analysis.Calculus.LineDeriv.Measurable

/-!
# The function `w` of an admissible function

Paper `paper/phi44eps.tex`, line 9072 ("By e.lower.weights and e.lower.H3"). `w = E[w̃ | h_0]`, and conditional means commute with the lattice gradient. So `E[|w|²] ≤ E[|w̃|²]` and `E[|∇w|²] ≤ E[|∇w̃|²]` (`w_mean_le`), by Jensen's
inequality at each site. `product_growth` and `measurable_termM` are qualitative.
-/

public section

open MeasureTheory Finset
open scoped Matrix ENNReal

namespace Phi44Eps.Proofs.LowerReduction

open MovingWeights

variable {B : LowerBlock}

/-! ### Conditional means -/

section Back

variable {S : StaticConstants} {G : GoodTorusConstants} {c C R : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld}

/-- Jensen's inequality for `E[f(h_{-1}) | h_0]`. -/
private theorem back_sq_mean_le (hB : Facts S G c C B R) (hch : B.IsChain φ H P) {f : B.Fld → ℝ} (hf : Measurable f) (hi : Integrable (fun k => f k ^ 2) (B.obsLaw (-1))) :
    Integrable (fun k => B.back (-1) 0 f k ^ 2) (B.obsLaw 0) ∧ ∫ k, B.back (-1) 0 f k ^ 2 ∂B.obsLaw 0 ≤ ∫ k, f k ^ 2 ∂B.obsLaw (-1) := by
  have hm : Measurable fun k => B.back (-1) 0 f k ^ 2 := (measurable_back (-1) 0 hf).pow_const 2
  have h1 := lintegral_back_sq_le hB hch (show (-1 : ℝ) ≤ 0 by norm_num) hf (v := fun _ => 1) measurable_const
  have h2 (k : B.Fld) : ∫⁻ _, 1 ∂B.stepLaw (-1) 0 k = 1 := by
    have hP := isProbabilityMeasure_stepLaw hB (-1) 0 k
    rw [lintegral_one, measure_univ]
  simp only [one_mul, h2, mul_one] at h1
  rw [lintegral_obs hB hch 0 (u := fun k => ENNReal.ofReal (B.back (-1) 0 f k ^ 2)) hm.ennreal_ofReal, ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun k => sq_nonneg _)] at h1
  have h3 : Integrable (fun k => B.back (-1) 0 f k ^ 2) (B.obsLaw 0) :=
    ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall fun k => sq_nonneg _)).2 (h1.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨h3, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal h3 (.of_forall fun k => sq_nonneg _)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun k => sq_nonneg _)).1 h1

end Back

/-- A function of polynomial growth is integrable for the law in `B.back`. -/
private theorem integrable_back {f : B.Fld → ℝ} (hf : Measurable f) {C : ℝ} {m : ℕ} (hC : 0 ≤ C) (hb : ∀ k, |f k| ≤ C * (1 + ‖k‖) ^ m) (s t : ℝ) (k : B.Fld) :
    Integrable (fun z => f (backMatrix B s t *ᵥ k + z)) (backNoise B s t) := by
  have hP : IsProbabilityMeasure (backNoise B s t) := LowerIdentity.isProbabilityMeasure_gaussian _
  have h1 := LowerChainPath.integrable_add_pow (P := backNoise B s t) (u := fun z : B.Fld => ‖z‖) (fun z => norm_nonneg z) continuous_norm.aestronglyMeasurable
    (LowerIdentity.integrable_norm_pow_gaussian _) (a := 1 + ‖backMatrix B s t *ᵥ k‖) (by positivity) m
  refine (h1.const_mul C).mono' (hf.comp (measurable_const_add _)).aestronglyMeasurable (.of_forall fun z => (hb _).trans ?_)
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ m) hC
  linarith [norm_add_le (backMatrix B s t *ᵥ k) z]

private theorem back_sub {f g : B.Fld → ℝ} (hf : Measurable f) (hg : Measurable g) (hfb : ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ k, |f k| ≤ C * (1 + ‖k‖) ^ m)
    (hgb : ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ k, |g k| ≤ C * (1 + ‖k‖) ^ m) (s t : ℝ) (k : B.Fld) :
    B.back s t f k - B.back s t g k = B.back s t (fun k' => f k' - g k') k := by
  obtain ⟨C, m, hC, hb⟩ := hfb
  obtain ⟨C', m', hC', hb'⟩ := hgb
  exact (integral_sub (integrable_back hf hC hb s t k) (integrable_back hg hC' hb' s t k)).symm

/-! ### The means of `|w|²` and `|∇w|²` -/

/-- `E[|w|²] ≤ E[|w̃|²]` and `E[|∇w|²] ≤ E[|∇w̃|²]`. -/
theorem w_mean_le {S : StaticConstants} {G : GoodTorusConstants} {c C R : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld}
    (hc : 0 < c) (hB : Facts S G c C B R) (hl : 0 ≤ B.last) (hch : B.IsChain φ H P) {F : B.Fld → ℝ} (hF : IsTrialFunction F) :
    (Integrable (fun k => sqNorm (B.w F k)) (B.obsLaw 0) ∧ ∫ k, sqNorm (B.w F k) ∂B.obsLaw 0 ≤ ∫ k, sqNorm (B.tilde (-1) F k) ∂B.obsLaw (-1)) ∧
      Integrable (fun k => B.sqGrad (B.w F k)) (B.obsLaw 0) ∧ ∫ k, B.sqGrad (B.w F k) ∂B.obsLaw 0 ≤ ∫ k, B.sqGrad (B.tilde (-1) F k) ∂B.obsLaw (-1) := by
  have hm (x : TorusSite B.N) : Measurable fun k => B.tilde (-1) F k x := measurable_tilde hF (-1) x
  have hi (x : TorusSite B.N) : Integrable (fun k => B.tilde (-1) F k x ^ 2) (B.obsLaw (-1)) := integrable_sq_tilde hc hB ⟨le_rfl, by linarith⟩ hF x
  have hd (i : Fin 3) (x : TorusSite B.N) : Integrable (fun k => torusDiff i (B.tilde (-1) F k) x ^ 2) (B.obsLaw (-1)) := by
    refine (((hi (x + Pi.single i 1)).add (hi x)).const_mul 2).mono' (((hm _).sub (hm x)).pow_const 2).aestronglyMeasurable (.of_forall fun k => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simp only [torusDiff, Pi.add_apply]
    nlinarith [sq_nonneg (B.tilde (-1) F k (x + Pi.single i 1) + B.tilde (-1) F k x)]
  have h1 (x : TorusSite B.N) := back_sq_mean_le hB hch (hm x) (hi x)
  have h2 (i : Fin 3) (x : TorusSite B.N) : Integrable (fun k => torusDiff i (B.w F k) x ^ 2) (B.obsLaw 0) ∧
      ∫ k, torusDiff i (B.w F k) x ^ 2 ∂B.obsLaw 0 ≤ ∫ k, torusDiff i (B.tilde (-1) F k) x ^ 2 ∂B.obsLaw (-1) := by
    have hT := LowerIdentity.isTame_of_isTrialFunction hF
    have e (k : B.Fld) : torusDiff i (B.w F k) x = B.back (-1) 0 (fun k' => B.tilde (-1) F k' (x + Pi.single i 1) - B.tilde (-1) F k' x) k :=
      back_sub (hm _) (hm x) (LowerIdentity.tilde_growth hT (-1) _) (LowerIdentity.tilde_growth hT (-1) x) (-1) 0 k
    simp only [e]
    exact back_sq_mean_le hB hch ((hm (x + Pi.single i 1)).sub (hm x)) (hd i x)
  refine ⟨⟨integrable_finsetSum _ fun x _ => (h1 x).1, ?_⟩, integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun x _ => (h2 i x).1, ?_⟩
  · simp only [sqNorm]
    rw [integral_finsetSum _ fun x _ => hi x]
    exact (integral_finsetSum _ fun x _ => (h1 x).1).trans_le (sum_le_sum fun x _ => (h1 x).2)
  · simp only [LowerBlock.sqGrad, sqNorm]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun x _ => (h2 i x).1, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun x _ => hd i x]
    refine sum_le_sum fun i _ => ?_
    rw [integral_finsetSum _ fun x _ => (h2 i x).1, integral_finsetSum _ fun x _ => hd i x]
    exact sum_le_sum fun x _ => (h2 i x).2

/-! ### Growth and measurability -/

section Growth

variable (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀)
include hε hε1 hr

theorem measurable_w {F : B.Fld → ℝ} (hF : IsTrialFunction F) : Measurable (B.w F) :=
  measurable_pi_iff.2 fun x => (LowerIdentity.isTame_w hε hε1 hr hF x).continuous.measurable

/-- `w(x) w̄(x)` grows at most polynomially. -/
theorem product_growth {F : B.Fld → ℝ} (hF : IsTrialFunction F) :
    ∃ (D : ℝ) (m : ℕ), 0 ≤ D ∧ ∀ k x, |B.w F k x * B.wbar F k x| ≤ D * (1 + ‖k‖) ^ m := by
  choose D m h using fun x : TorusSite B.N => (LowerIdentity.isTame_w hε hε1 hr hF x).mul (LowerIdentity.isTame_wbar hε hε1 hr hF x)
  refine ⟨∑ x, D x, ∑ x, m x, sum_nonneg fun x _ => (h x).nonneg, fun k x => ((h x).growth k).trans ?_⟩
  have h1 : 1 ≤ 1 + ‖k‖ := le_add_of_nonneg_right (norm_nonneg k)
  exact mul_le_mul (single_le_sum (f := D) (fun x _ => (h x).nonneg) (mem_univ x)) (pow_le_pow_right₀ h1 (single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (mem_univ x)))
    (by positivity) (sum_nonneg fun x _ => (h x).nonneg)

theorem measurable_termM (hg : IsFerroParam B.g (-B.lam)) {F : B.Fld → ℝ} (hF : IsTrialFunction F) : Measurable (B.termM F) := by
  refine measurable_pi_iff.2 fun y => Finset.measurable_fun_sum _ fun x _ => (measurable_wbar hF x).mul ?_
  obtain ⟨_, _, -, hc, -⟩ := LowerIdentity.exists_growth (LowerIdentity.polyLipschitz_psiBar hε hε1 hg hr x)
  exact measurable_lineDeriv hc

end Growth

end Phi44Eps.Proofs.LowerReduction
