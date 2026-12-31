module

public import SigmaModel.Proofs.Hist.InverseExists.Closed.HistoryInverseExists
public import SigmaModel.Proofs.Hist.InverseEnergy.Proof
import SigmaModel.Proofs.Hist.InverseEnergy.Measure
import SigmaModel.Proofs.Hist.InverseEnergy.Interaction
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# The covariance bias of a history law (e.del.bias, P2:L3820–3823)

`|Cov_π(h, F)|² ≤ 4 D_t(F) D_{1/t}(h)` for the history law `π` of one state, with
`t` the spatial weight about a site. Used for `DelFinalHistories` (l.del.final).
-/

public section

open MeasureTheory
open scoped ComplexConjugate

namespace SigmaModel.DelFinalHistories

open Hist Compact

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n}

/-- The pointwise integrand of the deletion form with weight `t`. -/
@[expose] def deletionSquares (t : d.Word → ℝ) (F : d.Collection → ℂ) (γ : d.Collection) : ℝ :=
  ∑ j : J, Sum.elim (fun _ => 0) t (γ j) * ‖F γ - F (Collection.erase γ j)‖ ^ 2

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- The deletion form is the integral of `deletionSquares`. -/
theorem form_eq (E : Set d.Word) (r : State X Y n) (t : d.Word → ℝ) (F : d.Collection → ℂ) :
    d.form E r t F = ∫ γ, deletionSquares t F γ ∂d.π E r := by
  unfold StepData.form
  refine integral_congr_ae (.of_forall fun γ => ?_)
  unfold deletionSquares members
  dsimp only
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases h : γ j with u | g <;> simp

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem integrable_deletionSquares {t : d.Word → ℝ} (htm : Measurable t) {M : ℝ}
    (htM : ∀ g, |t g| ≤ M) {F : d.Collection → ℂ} (hF : Measurable F) (hFb : boundedTest F)
    (μ : Measure d.Collection) [IsFiniteMeasure μ] :
    Integrable (deletionSquares t F) μ := by
  obtain ⟨K, hK, hFK⟩ := hFb
  unfold deletionSquares
  refine integrable_finsetSum _ fun j _ => ?_
  refine Integrable.of_bound ?_ (max M 0 * (2 * K) ^ 2) (.of_forall fun γ => ?_)
  · refine Measurable.aestronglyMeasurable (Measurable.mul ?_ ?_)
    · exact (measurable_const.sumElim htm).comp (measurable_pi_apply j)
    · exact ((hF.sub (hF.comp (HistoryInverseEnergy.measurable_erase (d := d) j))).norm).pow_const 2
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : |Sum.elim (fun _ : Unit => (0 : ℝ)) t (γ j)| ≤ max M 0 := by
      rcases γ j with u | g
      · simp
      · exact (htM g).trans (le_max_left _ _)
    have h2 : ‖F γ - F (Collection.erase γ j)‖ ≤ 2 * K :=
      (norm_sub_le _ _).trans (by linarith [hFK γ, hFK (Collection.erase γ j)])
    exact mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) h2 2) (sq_nonneg _)
      (le_max_right _ _)

/-- Optimising the parameter of the arithmetic-geometric inequality. -/
private theorem sq_le_of_forall_weight {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ l : ℝ, 0 < l → x ≤ (l * a + l⁻¹ * b) / 2) : x ^ 2 ≤ a * b := by
  have hq : ∀ l : ℝ, 0 ≤ a * (l * l) + (-(2 * x)) * l + b := by
    intro l
    rcases lt_trichotomy l 0 with hl | rfl | hl
    · nlinarith [mul_nonneg ha (mul_self_nonneg l), mul_nonneg hx (neg_nonneg.2 hl.le)]
    · simpa using hb
    · have h1 := mul_le_mul_of_nonneg_left (h l hl) (show 0 ≤ 2 * l by positivity)
      have h2 : 2 * l * ((l * a + l⁻¹ * b) / 2) = a * (l * l) + b := by
        field_simp
      nlinarith
  have := discrim_le_zero hq
  unfold discrim at this
  nlinarith

private theorem young {t p q l : ℝ} (ht : 0 < t) (hl : 0 < l) :
    q * p ≤ (l * (t * p ^ 2) + l⁻¹ * (t⁻¹ * q ^ 2)) / 2 := by
  have h : 0 ≤ (l * t * p - q) ^ 2 / (l * t) := by positivity
  have e : (l * t * p - q) ^ 2 / (l * t) =
      l * (t * p ^ 2) + l⁻¹ * (t⁻¹ * q ^ 2) - 2 * (q * p) := by
    field_simp
    ring
  linarith

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- Cauchy–Schwarz for the deletion bilinear form with a positive weight and its reciprocal. -/
private theorem pairing_le {t : d.Word → ℝ} (ht : ∀ g, 0 < t g) (htm : Measurable t) {M M' : ℝ}
    (htM : ∀ g, |t g| ≤ M) (htM' : ∀ g, |(t g)⁻¹| ≤ M')
    {G h : d.Collection → ℂ} (hG : Measurable G) (hGb : boundedTest G)
    (hh : Measurable h) (hhb : boundedTest h) (μ : Measure d.Collection) [IsFiniteMeasure μ] :
    ‖∫ γ, ∑ j ∈ members γ, conj (h γ - h (Collection.erase γ j)) *
        (G γ - G (Collection.erase γ j)) ∂μ‖ ^ 2 ≤
      (∫ γ, deletionSquares t G γ ∂μ) *
        ∫ γ, deletionSquares (fun g => (t g)⁻¹) h γ ∂μ := by
  have hA := integrable_deletionSquares htm htM hG hGb μ
  have hB := integrable_deletionSquares (t := fun g => (t g)⁻¹) htm.inv htM' hh hhb μ
  have h0 (s : d.Word → ℝ) (hs : ∀ g, 0 ≤ s g) (F : d.Collection → ℂ) (γ : d.Collection) :
      0 ≤ deletionSquares s F γ := by
    refine Finset.sum_nonneg fun j _ => mul_nonneg ?_ (sq_nonneg _)
    rcases γ j with u | g
    exacts [le_rfl, hs g]
  refine sq_le_of_forall_weight (norm_nonneg _)
    (integral_nonneg (h0 t (fun g => (ht g).le) G))
    (integral_nonneg (h0 _ (fun g => (inv_pos.2 (ht g)).le) h)) fun l hl => ?_
  have hsum : Integrable (fun γ => (l * deletionSquares t G γ +
      l⁻¹ * deletionSquares (fun g => (t g)⁻¹) h γ) / 2) μ :=
    ((hA.const_mul l).add (hB.const_mul l⁻¹)).div_const 2
  refine (norm_integral_le_of_norm_le hsum (.of_forall fun γ => ?_)).trans_eq ?_
  swap
  · rw [integral_div, integral_add (hA.const_mul l) (hB.const_mul l⁻¹), integral_const_mul,
      integral_const_mul]
  refine (norm_sum_le _ _).trans ?_
  unfold deletionSquares members
  rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.sum_div]
  refine Finset.sum_le_sum fun j _ => ?_
  rcases hj : γ j with u | g
  · simp
  · simp only [Sum.isRight_inr, ite_true, Sum.elim_inr, norm_mul, RCLike.norm_conj]
    exact young (ht g) hl

/-- **e.del.bias**, P2:L3820–3823: the squared covariance of two bounded tests under the history
law is at most four times the weighted deletion form of the second times the form of the first
with the reciprocal weight. -/
theorem covariance_bias : ∀ n : ℕ, 3 ≤ n → ∀ α : ℝ, 0 < α →
    ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ) (sStar : ℕ), 1 ≤ C → 0 < c₀ → 0 < cPath →
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, b₀ ≤ d.b →
      RuleProperties d C P c₀ cPath → RuleSmooth d C P → Incoming d C P α sStar →
    ∀ E : Set d.Word, MeasurableSet E → ∀ r ∈ d.chart,
    ∀ F h : d.Collection → ℂ, Measurable F → boundedTest F → Measurable h → boundedTest h →
    ∀ (x : Site R R) (u : ℝ), 0 ≤ u → u ≤ α / 16 →
      ‖histCov (d.π E r) h F‖ ^ 2 ≤
        4 * d.form E r (spatialWeight d x u) F *
          d.form E r (fun g => (spatialWeight d x u g)⁻¹) h := by
  intro n hn α hα C P c₀ cPath sStar hC hc₀ hcP
  obtain ⟨b₁, hb₁, hExists⟩ := HistoryInverseExists.proof n hn α hα C P c₀ cPath sStar hC hc₀ hcP
  obtain ⟨b₂, -, hEnergy⟩ := HistoryInverseEnergy.proof n hn α hα C P c₀ cPath sStar hC hc₀ hcP
  refine ⟨max b₁ b₂, hb₁.trans (le_max_left _ _), ?_⟩
  intro R hR _ X Y J _ _ _ _ _ _ d hb hP hS hI E hE r hr F h hF hFb hh hhb x u hu huα
  have hb1 : b₁ ≤ d.b := (le_max_left _ _).trans hb
  have hb2 : b₂ ≤ d.b := (le_max_right _ _).trans hb
  obtain ⟨G, hG, -⟩ := (hExists R hR X Y J d hb1 hP hS hI E hE).1 r hr F hF hFb
  have hen := (hEnergy R hR X Y J d hb2 hP hS hI E hE r hr F G hF hFb hG).1 x u hu huα
  obtain ⟨-, -, -, -, -, hN⟩ :=
    HistoryNormalisation.proof n hn C P c₀ cPath hC hc₀ hcP R hR X Y J d hP hS E hE
  obtain ⟨-, -, hprob, hae⟩ := hN r hr
  obtain ⟨-, hbal⟩ :=
    HistoryGeneratorBalance.proof n hn C P c₀ cPath hC hc₀ hcP R hR X Y J d hP hS E hE r hr
  obtain ⟨hGm, hGb, -, hGeq, -⟩ := hG
  obtain ⟨-, -, -, hpair⟩ := hbal G h hGm hh hGb hhb
  obtain ⟨mF, hmF⟩ : ∃ m : ℂ, ∫ γ, F γ ∂d.π E r = m := ⟨_, rfl⟩
  obtain ⟨mh, hmh⟩ : ∃ m : ℂ, ∫ γ, h γ ∂d.π E r = m := ⟨_, rfl⟩
  rw [hmF] at hGeq
  have hFi : Integrable F (d.π E r) := by
    obtain ⟨K, -, hK⟩ := hFb
    exact Integrable.of_bound hF.aestronglyMeasurable K (.of_forall hK)
  have hF0 : Integrable (fun γ => F γ - mF) (d.π E r) := hFi.sub (integrable_const _)
  have hmean : ∫ γ, (F γ - mF) ∂d.π E r = 0 := by
    rw [integral_sub hFi (integrable_const _), hmF, integral_const]
    simp
  have hhF : Integrable (fun γ => conj (h γ) * (F γ - mF)) (d.π E r) := by
    obtain ⟨K, -, hK⟩ := hhb
    exact hF0.bdd_mul (Complex.continuous_conj.measurable.comp hh).aestronglyMeasurable
      (.of_forall fun γ => (RCLike.norm_conj _).trans_le (hK γ))
  have hcov : histCov (d.π E r) h F =
      ∫ γ, ∑ j ∈ members γ, conj (h γ - h (Collection.erase γ j)) *
        (G γ - G (Collection.erase γ j)) ∂d.π E r := by
    rw [← hpair, histCov, hmF, hmh]
    have e : (fun γ => conj (h γ - mh) * (F γ - mF)) =
        fun γ => conj (h γ) * (F γ - mF) - conj mh * (F γ - mF) := by
      funext γ
      rw [map_sub]
      ring
    rw [e, integral_sub hhF (hF0.const_mul _), integral_const_mul, hmean, mul_zero, sub_zero]
    refine integral_congr_ae (hae.mono fun γ hγ => ?_)
    simp only [hGeq γ hγ]
  have hsw := HistoryInverseEnergy.bounded_spatialWeight (d := d) x u
  obtain ⟨M, hM⟩ := hsw.bound
  have hinv : ∀ g, |(spatialWeight d x u g)⁻¹| ≤
      Real.exp (u * (Finset.univ : Finset (Site R R)).sup (siteDist x)) := by
    intro g
    unfold spatialWeight
    rw [abs_of_pos (inv_pos.2 (Real.exp_pos _)), ← Real.exp_neg, Real.exp_le_exp, neg_mul,
      neg_neg]
    exact mul_le_mul_of_nonneg_left
      (Nat.cast_le.2 (Finset.sup_mono (Finset.subset_univ _))) hu
  have key := pairing_le (t := spatialWeight d x u) (fun g => Real.exp_pos _) hsw.measurable
    (M := M) hM hinv hGm hGb hh hhb (d.π E r)
  rw [← hcov, ← form_eq, ← form_eq] at key
  refine key.trans (mul_le_mul_of_nonneg_right hen ?_)
  rw [form_eq]
  refine integral_nonneg fun γ => Finset.sum_nonneg fun j _ => mul_nonneg ?_ (sq_nonneg _)
  rcases γ j with a | g
  exacts [le_rfl, (inv_pos.2 (Real.exp_pos _)).le]

end
end SigmaModel.DelFinalHistories
