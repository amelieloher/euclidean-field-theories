module

public import SigmaModel.Statements.Bg.Oper.ReflectionPositivity
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Reflection coupling and independent observations

Proves `ReflectionCoupling` by the positive tensor expansion at L2779 and
`ReflectionMarkov` by averaging the tests as at L2799.

-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace Topology BigOperators

namespace SigmaModel.Bg
open ReflectionPositivity

universe u v w

private noncomputable def expPartial (N : ℕ) (r : ℝ) : ℝ :=
  ∑ m ∈ Finset.range N, r ^ m / (m.factorial : ℝ)

private theorem expPartial_tendsto (r : ℝ) :
    Tendsto (fun N => expPartial N r) atTop (𝓝 (Real.exp r)) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp r).tendsto_sum_nat

private theorem abs_expPartial_le (N : ℕ) {r S : ℝ} (hr : |r| ≤ S) :
    |expPartial N r| ≤ Real.exp S := by
  have hS : 0 ≤ S := (abs_nonneg r).trans hr
  have hs := NormedSpace.expSeries_div_hasSum_exp S
  rw [← Real.exp_eq_exp_ℝ] at hs
  calc
    |expPartial N r| ≤ ∑ m ∈ Finset.range N, |r ^ m / (m.factorial : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.range N, S ^ m / (m.factorial : ℝ) := by
      refine Finset.sum_le_sum fun m _ => ?_
      rw [abs_div, abs_pow, abs_of_nonneg (by positivity : 0 ≤ (m.factorial : ℝ))]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg r) hr _) (by positivity)
    _ ≤ Real.exp S := by
      rw [← hs.tsum_eq]
      exact hs.summable.sum_le_tsum _ (fun _ _ => by positivity)

private theorem gram_bounds {I : Type*} [Fintype I] (a b : I → ℂ) :
    0 ≤ (∑ i, star (a i) * a i).re ∧
      (∑ i, star (a i) * a i).im = 0 ∧
      ‖∑ i, star (a i) * b i‖ ^ 2 ≤
        (∑ i, star (a i) * a i).re * (∑ i, star (b i) * b i).re := by
  have hself (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm]
    change z * (starRingEnd ℂ) z = _
    simpa only [Complex.ofReal_pow] using Complex.mul_conj' z
  simp only [hself, ← Complex.ofReal_sum, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _, trivial, ?_⟩
  have htri : ‖∑ i, star (a i) * b i‖ ≤ ∑ i, ‖a i‖ * ‖b i‖ := by
    simpa only [norm_mul, norm_star] using
      (norm_sum_le Finset.univ (fun i => star (a i) * b i))
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)

private noncomputable def tensorFeature {ι : Type v} (m : ℕ) (s : Fin m → ι)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  Real.sqrt (1 / (m.factorial : ℝ)) * ∏ i, x.ofLp (s i)

private theorem tensor_power {ι : Type v} [Fintype ι] (m : ℕ) (x y : EuclideanSpace ℝ ι) :
    ⟪x, y⟫_ℝ ^ m / (m.factorial : ℝ) =
      ∑ s : Fin m → ι, tensorFeature m s x * tensorFeature m s y := by
  classical
  have hi : ⟪x, y⟫_ℝ = ∑ i, x.ofLp i * y.ofLp i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, mul_comm]
  rw [hi, Fintype.sum_pow, div_eq_mul_inv, mul_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.prod_mul_distrib]
  unfold tensorFeature
  rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (by positivity), one_div]

private noncomputable def partialForm {X : Type u} [MeasurableSpace X]
    {ι : Type v} [Fintype ι] (μ : Measure X) (B : X → EuclideanSpace ℝ ι)
    (N : ℕ) (F G : X → ℂ) : ℂ :=
  ∫ p, star (F p.1) * G p.2 * (expPartial N ⟪B p.1, B p.2⟫_ℝ : ℂ) ∂μ.prod μ

private theorem tensor_continuous {ι : Type v} [Fintype ι] (m : ℕ) (s : Fin m → ι) :
    Continuous (tensorFeature m s) := by
  unfold tensorFeature
  exact continuous_const.mul (continuous_finsetProd _ fun i _ =>
    PiLp.continuous_apply _ _ (s i))

private theorem partialForm_gram {X : Type u} [MeasurableSpace X]
    {ι : Type v} [Fintype ι] (μ : Measure X) [IsFiniteMeasure μ]
    (B : X → EuclideanSpace ℝ ι) (R : ℝ) (hB : Measurable B) (hR : ∀ x, ‖B x‖ ≤ R)
    (N : ℕ) (F G : X → ℂ) (C : ℝ) (hF : Measurable F) (hG : Measurable G)
    (hCF : ∀ x, ‖F x‖ ≤ C) (hCG : ∀ x, ‖G x‖ ≤ C) :
    let I := Σ m : Fin N, Fin m.val → ι
    let A (H : X → ℂ) (j : I) := ∫ x, H x * (tensorFeature j.1 j.2 (B x) : ℂ) ∂μ
    partialForm μ B N F G = ∑ j : I, star (A F j) * A G j := by
  classical
  let I := Σ m : Fin N, Fin m.val → ι
  let f (H : X → ℂ) (j : I) (x : X) := H x * (tensorFeature j.1 j.2 (B x) : ℂ)
  change partialForm μ B N F G =
    ∑ j : I, star (∫ x, f F j x ∂μ) * (∫ x, f G j x ∂μ)
  have hsum (p : X × X) :
      expPartial N ⟪B p.1, B p.2⟫_ℝ =
        ∑ j : I, tensorFeature j.1 j.2 (B p.1) * tensorFeature j.1 j.2 (B p.2) := by
    rw [Fintype.sum_sigma]
    simp only [← tensor_power, expPartial]
    exact (Fin.sum_univ_eq_sum_range (fun m => ⟪B p.1, B p.2⟫_ℝ ^ m / m.factorial) N).symm
  have heq (p : X × X) :
      star (F p.1) * G p.2 * (expPartial N ⟪B p.1, B p.2⟫_ℝ : ℂ) =
        ∑ j : I, star (f F j p.1) * f G j p.2 := by
    rw [hsum, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [f, Complex.ofReal_mul, star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  have hint (j : I) : Integrable (fun p : X × X => star (f F j p.1) * f G j p.2)
      (μ.prod μ) := by
    have hm (H : X → ℂ) (hH : Measurable H) : Measurable (f H j) :=
      hH.mul (Complex.continuous_ofReal.measurable.comp
        ((tensor_continuous _ _).measurable.comp hB))
    have hc := isCompact_closedBall (0 : EuclideanSpace ℝ ι) R
    obtain ⟨D, hD⟩ := hc.exists_bound_of_continuousOn (tensor_continuous j.1 j.2).continuousOn
    have hb (H : X → ℂ) (hH : ∀ x, ‖H x‖ ≤ C) (x : X) : ‖f H j x‖ ≤ C * D := by
      change ‖H x * (tensorFeature j.1 j.2 (B x) : ℂ)‖ ≤ C * D
      rw [norm_mul, Complex.norm_real]
      refine mul_le_mul (hH x) (hD (B x) ?_) (norm_nonneg _) ((norm_nonneg _).trans (hH x))
      simpa using hR x
    refine Integrable.of_bound
      (f := fun p : X × X => star (f F j p.1) * f G j p.2)
      (by
        change AEStronglyMeasurable (fun p : X × X =>
          (starRingEnd ℂ) (f F j p.1) * f G j p.2) _
        exact ((Complex.continuous_conj.measurable.comp ((hm F hF).comp measurable_fst)).mul
          ((hm G hG).comp measurable_snd)).aestronglyMeasurable)
      ((C * D) * (C * D)) (.of_forall fun p => ?_)
    rw [norm_mul, norm_star]
    exact mul_le_mul (hb F hCF p.1) (hb G hCG p.2) (norm_nonneg _)
      ((norm_nonneg _).trans (hb F hCF p.1))
  simp only [partialForm, heq]
  rw [integral_finsetSum _ (fun j _ => hint j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_prod_mul (fun x => star (f F j x)) (f G j), Complex.star_def, integral_conj]

private theorem partialForm_tendsto {X : Type u} [MeasurableSpace X]
    {ι : Type v} [Fintype ι] (μ : Measure X) [IsFiniteMeasure μ]
    (B : X → EuclideanSpace ℝ ι) (R : ℝ) (hB : Measurable B) (hR : ∀ x, ‖B x‖ ≤ R)
    (F G : X → ℂ) (C : ℝ) (hF : Measurable F) (hG : Measurable G)
    (hCF : ∀ x, ‖F x‖ ≤ C) (hCG : ∀ x, ‖G x‖ ≤ C) :
    Tendsto (fun N => partialForm μ B N F G) atTop (𝓝 (coupledForm μ B F G)) := by
  let r (p : X × X) := ⟪B p.1, B p.2⟫_ℝ
  have hm : Measurable r := continuous_inner.measurable.comp
    ((hB.comp measurable_fst).prodMk (hB.comp measurable_snd))
  have hb (p : X × X) : |r p| ≤ R ^ 2 :=
    (abs_real_inner_le_norm _ _).trans (by
      rw [sq]
      exact mul_le_mul (hR p.1) (hR p.2) (norm_nonneg _) ((norm_nonneg _).trans (hR p.1)))
  refine tendsto_integral_of_dominated_convergence (fun _ => (C * C) * Real.exp (R ^ 2))
    (fun N => ?_) (integrable_const _) (fun N => .of_forall fun p => ?_)
    (.of_forall fun p => ?_)
  · have hN : Continuous (expPartial N) :=
      continuous_finsetSum _ fun m _ => (continuous_id.pow m).div_const _
    exact (((Complex.continuous_conj.measurable.comp (hF.comp measurable_fst)).mul
      (hG.comp measurable_snd)).mul
      (Complex.continuous_ofReal.measurable.comp (hN.measurable.comp hm))).aestronglyMeasurable
  · rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul ?_ (abs_expPartial_le N (hb p)) (abs_nonneg _) (mul_self_nonneg _)
    exact mul_le_mul (hCF p.1) (hCG p.2) (norm_nonneg _) ((norm_nonneg _).trans (hCF p.1))
  · exact tendsto_const_nhds.mul
      ((Complex.continuous_ofReal.continuousAt).tendsto.comp (expPartial_tendsto (r p)))

private theorem reflectionCoupling.{u', v'} : ReflectionCoupling.Stmt.{u', v'} := by
  intro X _ ι _ μ _ B R hB hR _ F G C hF hG hC
  have hFF := partialForm_tendsto μ B R hB hR F F C hF hF
    (fun x => (hC x).1) (fun x => (hC x).1)
  have hFG := partialForm_tendsto μ B R hB hR F G C hF hG
    (fun x => (hC x).1) (fun x => (hC x).2)
  have hGG := partialForm_tendsto μ B R hB hR G G C hG hG
    (fun x => (hC x).2) (fun x => (hC x).2)
  have hgram (N : ℕ) :
      0 ≤ (partialForm μ B N F F).re ∧ (partialForm μ B N F F).im = 0 ∧
      ‖partialForm μ B N F G‖ ^ 2 ≤
        (partialForm μ B N F F).re * (partialForm μ B N G G).re := by
    rw [partialForm_gram μ B R hB hR N F F C hF hF (fun x => (hC x).1) (fun x => (hC x).1),
      partialForm_gram μ B R hB hR N F G C hF hG (fun x => (hC x).1) (fun x => (hC x).2),
      partialForm_gram μ B R hB hR N G G C hG hG (fun x => (hC x).2) (fun x => (hC x).2)]
    exact gram_bounds _ _
  have hreF := (Complex.continuous_re.continuousAt).tendsto.comp hFF
  have hreG := (Complex.continuous_re.continuousAt).tendsto.comp hGG
  have himF := (Complex.continuous_im.continuousAt).tendsto.comp hFF
  refine ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds hreF (fun N => (hgram N).1), ?_, ?_⟩
  · have hz : (Complex.im ∘ fun N => partialForm μ B N F F) = fun _ => 0 :=
      funext fun N => (hgram N).2.1
    exact tendsto_nhds_unique himF (hz ▸ tendsto_const_nhds)
  · exact le_of_tendsto_of_tendsto' (hFG.norm.pow 2) (hreF.mul hreG) (fun N => (hgram N).2.2)

theorem ReflectionCoupling.proof : ReflectionCoupling.Stmt :=
  reflectionCoupling

private theorem reflectionMarkov.{u', v', w'} : ReflectionMarkov.Stmt.{u', v', w'} := by
  intro X _ ι _ μ _ B R hB hR _ Y _ κ _ f g C hf hg hC
  have bd (H : Y → ℂ) (hH : ∀ y, ‖H y‖ ≤ C) (x : X) : ‖∫ y, H y ∂κ x‖ ≤ C := by
    simpa using norm_integral_le_of_norm_le_const (μ := κ x) (.of_forall hH)
  exact ReflectionCoupling.proof X ι μ B R hB hR
    (fun x => ∫ y, f y ∂κ x) (fun x => ∫ y, g y ∂κ x) C
    hf.stronglyMeasurable.integral_kernel.measurable
    hg.stronglyMeasurable.integral_kernel.measurable
    fun x => ⟨bd f (fun y => (hC y).1) x, bd g (fun y => (hC y).2) x⟩

theorem ReflectionMarkov.proof : ReflectionMarkov.Stmt :=
  reflectionMarkov

end SigmaModel.Bg
