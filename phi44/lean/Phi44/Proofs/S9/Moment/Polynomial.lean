module

public import Phi44.Proofs.S9.Moment.Compactness
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform integrability of polynomially bounded cylinder tests in Lemma 9.1. -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44.Proofs.Moment

private theorem polynomial_square_envelope (V : Finset Site) {F : (V → ℝ) → ℝ}
    (hF : PolyBounded F) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ φ : Field, F (restrictTo V φ) ^ 2 ≤ M * squareWeight V φ := by
  obtain ⟨C, k, hk⟩ := hF
  let c := (1 + V.card : ℝ)
  let M := (|C| * c ^ k) ^ 2 * (2 * k).factorial * Real.exp 1
  refine ⟨M, by positivity, fun φ => ?_⟩
  let S := ∑ y ∈ V, φ y ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hab (i : V) : |restrictTo V φ i| ≤ 1 + φ i ^ 2 := by
    change |φ i| ≤ _
    nlinarith only [sq_nonneg (|φ i| - 1), sq_abs (φ i), sq_nonneg (φ i)]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hab i
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    nsmul_eq_mul, mul_one] at hs
  rw [Finset.sum_coe_sort V (fun y : Site => φ y ^ 2)] at hs
  have hchain : 1 + ∑ i, |restrictTo V φ i| ≤ c * (1 + S) := by
    have hh := mul_nonneg (Nat.cast_nonneg (α := ℝ) V.card) hS
    dsimp only [c]
    change (∑ i, |restrictTo V φ i|) ≤ (V.card : ℝ) + S at hs
    nlinarith only [hs, hh]
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ∑ i, |restrictTo V φ i|) hchain k
  have hfc := (hk (restrictTo V φ)).trans
    (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have hfc' := hfc.trans (mul_le_mul_of_nonneg_left hpow (abs_nonneg C))
  rw [mul_pow, ← mul_assoc] at hfc'
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hfc' 2
  rw [sq_abs, mul_pow, ← pow_mul, mul_comm k 2] at hsq
  have hS' : 0 ≤ 1 + S := by positivity
  have hex : (1 + S) ^ (2 * k) ≤ Real.exp (1 + S) * (2 * k).factorial := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 * k).factorial)).mp
    (Real.pow_div_factorial_le_exp (1 + S) hS' (2 * k))
  rw [Real.exp_add] at hex
  refine hsq.trans ((mul_le_mul_of_nonneg_left hex (sq_nonneg (|C| * c ^ k))).trans_eq ?_)
  dsimp only [M, squareWeight, S]
  ring

private noncomputable def clipped {X : Type} [TopologicalSpace X] (F : X → ℝ)
    (hF : Continuous F) {R : ℝ} (hR : 0 < R) : BoundedContinuousFunction X ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun z => min R (max (-R) (F z)), continuous_const.min (continuous_const.max hF)⟩
    (2 * R) (fun x y => by
      change dist (min R (max (-R) (F x))) (min R (max (-R) (F y))) ≤ _
      have h (z : X) : -R ≤ min R (max (-R) (F z)) ∧ min R (max (-R) (F z)) ≤ R :=
        ⟨le_min (by linarith only [hR]) (le_max_left _ _), min_le_left _ _⟩
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith only [(h x).1, (h y).2], by linarith only [(h x).2, (h y).1]⟩)

private theorem clipped_error {R : ℝ} (hR : 0 < R) (t : ℝ) :
    |t - min R (max (-R) t)| ≤ t ^ 2 / R := by
  by_cases hh : t ≤ -R
  · rw [max_eq_left hh, min_eq_right (by linarith only [hR]),
      abs_of_nonpos (sub_nonpos.mpr hh), le_div_iff₀ hR]
    nlinarith only [mul_nonneg hR.le hR.le, mul_nonneg (show 0 ≤ -t by linarith only [hh, hR])
      (show 0 ≤ -t - R by linarith only [hh])]
  · have hh' : -R ≤ t := le_of_lt (lt_of_not_ge hh)
    rw [max_eq_right hh']
    by_cases ht : R ≤ t
    · rw [min_eq_left ht, abs_of_nonneg (sub_nonneg.mpr ht), le_div_iff₀ hR]
      nlinarith only [mul_nonneg hR.le hR.le, mul_nonneg (hR.le.trans ht) (sub_nonneg.mpr ht)]
    · rw [min_eq_right (le_of_lt (lt_of_not_ge ht)), sub_self, abs_zero]
      exact div_nonneg (sq_nonneg _) hR.le

private theorem square_integrable_of_bound {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : Measurable f) {B : ℝ} (hB : 0 ≤ B)
    (h : ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ ≤ ENNReal.ofReal B) :
    Integrable (fun x => f x ^ 2) μ ∧ (∫ x, f x ^ 2 ∂μ) ≤ B := by
  have hi : Integrable (fun x => f x ^ 2) μ :=
    ⟨(hf.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)).mpr
        (h.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp h

private theorem weak_of_square_bound {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {P : ℕ → ProbabilityMeasure X} {γ : ProbabilityMeasure X}
    (hlim : Tendsto P atTop (𝓝 γ)) {F : X → ℝ} (hF : Continuous F) {B : ℝ} (hB : 0 ≤ B)
    (hγ : Integrable (fun x => F x ^ 2) (γ : Measure X) ∧ (∫ x, F x ^ 2 ∂(γ : Measure X)) ≤ B)
    (hP : ∀ᶠ n in atTop, Integrable (fun x => F x ^ 2) (P n : Measure X) ∧
      (∫ x, F x ^ 2 ∂(P n : Measure X)) ≤ B) :
    Integrable F (γ : Measure X) ∧ (∀ᶠ n in atTop, Integrable F (P n : Measure X)) ∧
      Tendsto (fun n => ∫ x, F x ∂(P n : Measure X)) atTop (𝓝 (∫ x, F x ∂(γ : Measure X))) := by
  have hi {μ : Measure X} [IsProbabilityMeasure μ]
      (hμ : Integrable (fun x => F x ^ 2) μ) : Integrable F μ := by
    refine ((integrable_const (1 : ℝ)).add hμ).mono' hF.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    simp only [Real.norm_eq_abs, Pi.add_apply]
    nlinarith only [sq_nonneg (|F x| - 1), sq_abs (F x), sq_nonneg (F x)]
  refine ⟨hi hγ.1, hP.mono fun n hn => hi hn.1, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  let R := (3 * B + 1) / ε
  have hR : 0 < R := by positivity
  let G := clipped F hF hR
  have herror {μ : Measure X} [IsProbabilityMeasure μ]
      (hμ : Integrable (fun x => F x ^ 2) μ) (hc : (∫ x, F x ^ 2 ∂μ) ≤ B) :
      dist (∫ x, F x ∂μ) (∫ x, G x ∂μ) ≤ B / R := by
    have hiG : Integrable (fun x => G x) μ := G.integrable (μ := μ)
    rw [Real.dist_eq, ← integral_sub (hi hμ) hiG]
    apply abs_integral_le_integral_abs.trans
    have h := integral_mono ((hi hμ).sub hiG |>.abs) (hμ.div_const R)
      (fun x => clipped_error hR (F x))
    rw [integral_div] at h
    exact h.trans (div_le_div_of_nonneg_right hc hR.le)
  have hsmall : B / R < ε / 3 := by
    apply (div_lt_iff₀ hR).mpr
    have he : ε / 3 * R = B + 1 / 3 := by dsimp only [R]; field_simp
    rw [he]
    linarith
  have hw := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) G
  filter_upwards [hP, (Metric.tendsto_nhds.mp hw) (ε / 3) (by positivity)] with n hn hng
  have h1 := (herror hn.1 hn.2).trans_lt hsmall
  have h3 := (herror hγ.1 hγ.2).trans_lt hsmall
  rw [dist_comm] at h3
  have ht := dist_triangle4 (∫ x, F x ∂(P n : Measure X)) (∫ x, G x ∂(P n : Measure X))
    (∫ x, G x ∂(γ : Measure X)) (∫ x, F x ∂(γ : Measure X))
  linarith only [ht, h1, hng, h3]

theorem local_moments_of_exp_bounds {P : ℕ → ProbabilityMeasure Field} {γ : ProbabilityMeasure Field}
    (hlim : Tendsto P atTop (𝓝 γ))
    (h : ∀ V : Finset Site, ∃ B : ℝ,
      (∫⁻ φ, ENNReal.ofReal (squareWeight V φ) ∂(γ : Measure Field) ≤ ENNReal.ofReal (Real.exp B)) ∧
      ∀ᶠ n in atTop, ∫⁻ φ, ENNReal.ofReal (squareWeight V φ) ∂(P n : Measure Field) ≤
        ENNReal.ofReal (Real.exp B)) :
    ConvergesLocallyWithMoments (fun n => (P n : Measure Field)) γ := by
  intro V F hF hpoly
  obtain ⟨M, hM, henv⟩ := polynomial_square_envelope V hpoly
  obtain ⟨B, hγ, hP⟩ := h V
  have hcont : Continuous fun φ : Field => F (restrictTo V φ) :=
    hF.comp (continuous_pi fun i => continuous_apply (i : Site))
  have hsq (μ : Measure Field)
      (hμ : ∫⁻ φ, ENNReal.ofReal (squareWeight V φ) ∂μ ≤ ENNReal.ofReal (Real.exp B)) :
      Integrable (fun φ => F (restrictTo V φ) ^ 2) μ ∧
      (∫ φ, F (restrictTo V φ) ^ 2 ∂μ) ≤ M * Real.exp B := by
    apply square_integrable_of_bound hcont.measurable (by positivity)
    calc
      _ ≤ ∫⁻ φ, ENNReal.ofReal M * ENNReal.ofReal (squareWeight V φ) ∂μ := by
        apply lintegral_mono
        intro φ
        change ENNReal.ofReal (F (restrictTo V φ) ^ 2) ≤ _ * _
        rw [← ENNReal.ofReal_mul hM]
        exact ENNReal.ofReal_le_ofReal (henv φ)
      _ ≤ _ := by
        rw [lintegral_const_mul _ (squareWeight_continuous V).measurable.ennreal_ofReal,
          ENNReal.ofReal_mul hM]
        exact mul_le_mul' le_rfl hμ
  exact weak_of_square_bound hlim hcont (by positivity) (hsq _ hγ)
    (hP.mono fun n hn => hsq (P n) hn)

end Phi44.Proofs.Moment
