module

public import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
public import Phi44Eps.Statements.Foundations.FndA.OneSite
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Moments.Covariance

/-!
# Finite ferromagnets are differentiable in their parameters

Paper `paper/phi44eps.tex`, lines 1049 and 1726. The curve `s ↦ (J(s), h(s))` is differentiable at `s₀` only. So near `s₀` its increments are at most a constant times
`|s - s₀|`, and the integrals are differentiated with the lemma that asks for a Lipschitz bound relative to the point `s₀` alone.

* `hasDerivAt_integral_mul_exp`: the derivative of `∫ F exp(ferroExponent J(s) h(s))` under the product of the single-spin measures;
* `ferroLawDerivative`: the target, by the quotient rule.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

variable {X : Type*} [Fintype X]

theorem ferroExponent_sub (J K : Matrix X X ℝ) (h k φ : X → ℝ) :
    ferroExponent J h φ - ferroExponent K k φ = ferroExponent (J - K) (h - k) φ := by
  simp only [ferroExponent, Matrix.sub_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

/-- The exponent is linear in `(J, h)`, so its derivative along a curve is the exponent of the derivative. -/
theorem hasDerivAt_ferroExponent {J : ℝ → Matrix X X ℝ} {h : ℝ → X → ℝ} {J' : Matrix X X ℝ} {h' : X → ℝ} {s₀ : ℝ}
    (hJ : ∀ x y, HasDerivAt (fun s => J s x y) (J' x y) s₀) (hh : ∀ x, HasDerivAt (fun s => h s x) (h' x) s₀) (φ : X → ℝ) :
    HasDerivAt (fun s => ferroExponent (J s) (h s) φ) (ferroExponent J' h' φ) s₀ := by
  unfold ferroExponent
  exact ((HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun y _ => ((hJ x y).mul_const _).mul_const _).div_const 2).add
    (HasDerivAt.fun_sum fun x _ => (hh x).mul_const _)

private theorem abs_exp_sub_exp_le {a b M : ℝ} (ha : a ≤ M) (hb : b ≤ M) : |Real.exp a - Real.exp b| ≤ |a - b| * Real.exp M := by
  have key : ∀ u v : ℝ, v ≤ u → u ≤ M → Real.exp u - Real.exp v ≤ (u - v) * Real.exp M := fun u v huv hu => by
    have h1 : Real.exp u - Real.exp v = Real.exp u * (1 - Real.exp (v - u)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
    have h2 : 1 - Real.exp (v - u) ≤ u - v := by linarith [Real.add_one_le_exp (v - u)]
    rw [h1, mul_comm (u - v)]
    exact (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu) (sub_nonneg.mpr huv))
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact key a b h ha
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)), abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr h)]
    exact key b a h hb

/-- A function differentiable at `s₀` has increments from `s₀` of linear size, near `s₀`. -/
private theorem eventually_abs_sub_le {f : ℝ → ℝ} {f' s₀ : ℝ} (hf : HasDerivAt f f' s₀) :
    ∀ᶠ s in 𝓝 s₀, |f s - f s₀| ≤ (|f'| + 1) * |s - s₀| := by
  filter_upwards [hf.isLittleO.def one_pos] with s hs
  simp only [Real.norm_eq_abs, smul_eq_mul, one_mul] at hs
  have h1 : f s - f s₀ = (f s - f s₀ - (s - s₀) * f') + (s - s₀) * f' := by ring
  calc |f s - f s₀| ≤ |f s - f s₀ - (s - s₀) * f'| + |(s - s₀) * f'| := by
        conv_lhs => rw [h1]
        exact abs_add_le _ _
    _ ≤ (|f'| + 1) * |s - s₀| := by
        rw [abs_mul]
        linarith

/-- Differentiation under the integral sign: `d/ds ∫ F w_s = ∫ F E' w_{s₀}` at `s₀`, with `w_s = exp(ferroExponent J(s) h(s))` and `E' = ferroExponent J' h'`. -/
theorem hasDerivAt_integral_mul_exp {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) {J : ℝ → Matrix X X ℝ} {h : ℝ → X → ℝ} {J' : Matrix X X ℝ}
    {h' : X → ℝ} {s₀ : ℝ} (hJ : ∀ x y, HasDerivAt (fun s => J s x y) (J' x y) s₀) (hh : ∀ x, HasDerivAt (fun s => h s x) (h' x) s₀)
    {F : (X → ℝ) → ℝ} (hF : Continuous F) (hb : ExpBounded F) :
    HasDerivAt (fun s => ∫ φ, F φ * Real.exp (ferroExponent (J s) (h s) φ) ∂ferroRef g b X)
      (∫ φ, F φ * ferroExponent J' h' φ * Real.exp (ferroExponent (J s₀) (h s₀) φ) ∂ferroRef g b X) s₀ := by
  obtain ⟨C, hC0, hC⟩ := expBounded_le_quadWeight hb
  set L : ℝ := (∑ x, ∑ y, (|J' x y| + 1)) + ∑ x, (|h' x| + 1) with hL
  have hL0 : 0 ≤ L := by positivity
  set M : ℝ := ((∑ x, ∑ y, |J s₀ x y|) + ∑ x, |h s₀ x|) + L with hM
  have hM0 : 0 ≤ M := by positivity
  -- near `s₀` the increments of all parameters together are at most `L |s - s₀|`
  have hnear : ∀ᶠ s in 𝓝 s₀, |s - s₀| ≤ 1 ∧ (∀ x y, |J s x y - J s₀ x y| ≤ (|J' x y| + 1) * |s - s₀|) ∧
      ∀ x, |h s x - h s₀ x| ≤ (|h' x| + 1) * |s - s₀| := by
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)
    · filter_upwards [Metric.closedBall_mem_nhds s₀ one_pos] with s hs
      simpa [Real.dist_eq] using hs
    · exact eventually_all.mpr fun x => eventually_all.mpr fun y => eventually_abs_sub_le (hJ x y)
    · exact eventually_all.mpr fun x => eventually_abs_sub_le (hh x)
  have hdiff : ∀ s, (∀ x y, |J s x y - J s₀ x y| ≤ (|J' x y| + 1) * |s - s₀|) → (∀ x, |h s x - h s₀ x| ≤ (|h' x| + 1) * |s - s₀|) →
      ∀ φ, |ferroExponent (J s) (h s) φ - ferroExponent (J s₀) (h s₀) φ| ≤ L * |s - s₀| * quadWeight φ := fun s h1 h2 φ => by
    rw [ferroExponent_sub]
    refine (abs_ferroExponent_le _ _ φ).trans (mul_le_mul_of_nonneg_right ?_ (quadWeight_nonneg φ))
    rw [hL, add_mul, Finset.sum_mul, Finset.sum_mul]
    refine add_le_add (Finset.sum_le_sum fun x _ => ?_) (Finset.sum_le_sum fun x _ => h2 x)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun y _ => h1 x y
  have hE0 : ∀ φ, ferroExponent (J s₀) (h s₀) φ ≤ M * quadWeight φ := fun φ => by
    refine ((le_abs_self _).trans (abs_ferroExponent_le _ _ φ)).trans (mul_le_mul_of_nonneg_right ?_ (quadWeight_nonneg φ))
    linarith
  set bound : (X → ℝ) → ℝ := fun φ => C * Real.exp (C * quadWeight φ) * (L * quadWeight φ * Real.exp (M * quadWeight φ)) with hbound
  have hbound_int : Integrable bound (ferroRef g b X) := by
    refine integrable_ferroRef_of_le hg b (by fun_prop) (C * L) (C + 1 + M) fun φ => ?_
    have hQ := quadWeight_nonneg φ
    have hQe : quadWeight φ ≤ Real.exp (1 * quadWeight φ) := by linarith [Real.add_one_le_exp (1 * quadWeight φ)]
    rw [hbound, abs_of_nonneg (by positivity)]
    calc C * Real.exp (C * quadWeight φ) * (L * quadWeight φ * Real.exp (M * quadWeight φ))
        ≤ C * Real.exp (C * quadWeight φ) * (L * Real.exp (1 * quadWeight φ) * Real.exp (M * quadWeight φ)) := by gcongr
      _ = C * L * Real.exp ((C + 1 + M) * quadWeight φ) := by
          have e : (C + 1 + M) * quadWeight φ = C * quadWeight φ + 1 * quadWeight φ + M * quadWeight φ := by ring
          rw [e, Real.exp_add, Real.exp_add]
          ring
  have hcE' : Continuous (ferroExponent J' h') := continuous_ferroExponent J' h'
  have key := hasFDerivAt_integral_of_dominated_loc_of_lip' (𝕜 := ℝ) (μ := ferroRef g b X) (bound := bound) (x₀ := s₀)
    (F := fun s φ => F φ * Real.exp (ferroExponent (J s) (h s) φ))
    (F' := fun φ => ContinuousLinearMap.toSpanSingleton ℝ (F φ * ferroExponent J' h' φ * Real.exp (ferroExponent (J s₀) (h s₀) φ)))
    hnear (fun s _ => (hF.mul (continuous_ferroExponent _ _).rexp).aestronglyMeasurable)
    (integrable_mul_exp_ferroExponent hg b _ _ hF hb)
    ((ContinuousLinearMap.toSpanSingletonCLE.continuous.comp
      ((hF.mul hcE').mul (continuous_ferroExponent _ _).rexp)).aestronglyMeasurable)
    (ae_of_all _ fun φ s hs => ?_) hbound_int (ae_of_all _ fun φ => ?_)
  · have hint : Integrable (fun φ => F φ * ferroExponent J' h' φ * Real.exp (ferroExponent (J s₀) (h s₀) φ)) (ferroRef g b X) :=
      integrable_mul_exp_ferroExponent hg b _ _ (hF.mul hcE') (expBounded_mul hb (expBounded_ferroExponent J' h'))
    have h2 := key.2.hasDerivAt
    rwa [ContinuousLinearMap.integral_apply key.1, show (∫ φ, (ContinuousLinearMap.toSpanSingleton ℝ
      (F φ * ferroExponent J' h' φ * Real.exp (ferroExponent (J s₀) (h s₀) φ))) 1 ∂ferroRef g b X) =
      ∫ φ, F φ * ferroExponent J' h' φ * Real.exp (ferroExponent (J s₀) (h s₀) φ) ∂ferroRef g b X by simp] at h2
  · obtain ⟨hs1, hsJ, hsh⟩ := hs
    have hQ := quadWeight_nonneg φ
    have hd := hdiff s hsJ hsh φ
    have hs2 : ferroExponent (J s) (h s) φ ≤ M * quadWeight φ := by
      have h1 : ferroExponent (J s₀) (h s₀) φ ≤ ((∑ x, ∑ y, |J s₀ x y|) + ∑ x, |h s₀ x|) * quadWeight φ :=
        (le_abs_self _).trans (abs_ferroExponent_le _ _ φ)
      have h2 : L * |s - s₀| * quadWeight φ ≤ L * quadWeight φ :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hL0 hs1) hQ
      have h3 := (le_abs_self _).trans hd
      rw [hM, add_mul]
      linarith
    rw [← mul_sub, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, hbound]
    calc |F φ| * |Real.exp (ferroExponent (J s) (h s) φ) - Real.exp (ferroExponent (J s₀) (h s₀) φ)|
        ≤ C * Real.exp (C * quadWeight φ) * (L * |s - s₀| * quadWeight φ * Real.exp (M * quadWeight φ)) :=
          mul_le_mul (hC φ) ((abs_exp_sub_exp_le hs2 (hE0 φ)).trans (mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le))
            (abs_nonneg _) (by positivity)
      _ = C * Real.exp (C * quadWeight φ) * (L * quadWeight φ * Real.exp (M * quadWeight φ)) * |s - s₀| := by ring
  · have h1 := ((hasDerivAt_ferroExponent hJ hh φ).exp.const_mul (F φ)).hasFDerivAt
    convert h1 using 2
    ring

/-- The covariance of two continuous functions of exponential growth under the law of a finite ferromagnet. -/
theorem covariance_ferroLaw {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) {F G : (X → ℝ) → ℝ} (hF : Continuous F)
    (hFb : ExpBounded F) (hG : Continuous G) (hGb : ExpBounded G) :
    cov[F, G; ferroLaw g b J h] =
      ∫ φ, F φ * G φ ∂ferroLaw g b J h - (∫ φ, F φ ∂ferroLaw g b J h) * ∫ φ, G φ ∂ferroLaw g b J h := by
  have := isProbabilityMeasure_ferroLaw hg b J h
  have hL2 : ∀ {H : (X → ℝ) → ℝ}, Continuous H → ExpBounded H → MemLp H 2 (ferroLaw g b J h) := fun {H} hH hHb => by
    rw [memLp_two_iff_integrable_sq hH.aestronglyMeasurable]
    simp_rw [pow_two]
    exact integrable_ferroLaw hg b J h (hH.mul hH) (expBounded_mul hHb hHb)
  rw [covariance_eq_sub (hL2 hF hFb) (hL2 hG hGb)]
  rfl

/-- The mean of a continuous function of exponential growth is differentiable in the parameters, and its derivative is a covariance (lines 1049, 1726). -/
theorem ferroLawDerivative : Phi44Eps.FerroLawDerivative.Stmt := by
  intro X _ g b J h J' h' s₀ hgb hJ hh F hF hFb
  have hg := hgb.1
  have hE := continuous_ferroExponent J' h'
  have hEb := expBounded_ferroExponent J' h'
  have hZ := integral_exp_ferroExponent_pos hg b (J s₀) (h s₀)
  have h1 := hasDerivAt_integral_mul_exp hg b hJ hh hF hFb
  have h2 := hasDerivAt_integral_mul_exp hg b hJ hh (F := fun _ => 1) continuous_const (expBounded_const 1)
  simp only [one_mul] at h2
  rw [covariance_ferroLaw hg b _ _ hF hFb hE hEb]
  simp_rw [integral_ferroLaw hg]
  convert h1.fun_div h2 hZ.ne' using 1
  field_simp

end Phi44Eps.Proofs
