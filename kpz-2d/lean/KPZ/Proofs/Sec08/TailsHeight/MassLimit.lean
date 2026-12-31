module

public import KPZ.Proofs.Sec08.TailsHeight.GaussianWeights
import KPZ.Proofs.Foundations.Law.Approx
import KPZ.Proofs.Foundations.Profile.Gaussian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Passing from approximating tests to the mass

Integrability and convergence in Step 3 of the proof of Lemma 8.2 are consequences
of the uniform bound on the test profiles and the Gaussian second moment.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace KPZ.TailsHeight

/-- The averaged weight, represented by the real integral on its full-measure integrable set. -/
@[expose] public noncomputable def testMass {l : ℝ≥0∞}
    {Ω U : Type*} [MeasurableSpace U] (ξ : NoiseSpace l → Ω → ℝ) (c : ℝ)
    (μ : Measure U) (f : U → NoiseSpace l) (ω : Ω) : ℝ :=
  ∫ u, testWeight ξ c (f u) ω ∂μ

section
variable {l : ℝ≥0∞} {Ω U : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure U} [IsProbabilityMeasure μ]
  {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P)

include hξ

omit [IsProbabilityMeasure P] in
private theorem measurable_testWeight {f : U → NoiseSpace l} (hf : Measurable f) (c : ℝ) :
    Measurable (fun p : U × Ω => testWeight ξ c (f p.1) p.2) :=
  ((Foundations.Law.measurable_eval hξ hf).sub_const c).exp

private theorem integrable_testWeight_prod {f : U → NoiseSpace l} (hf : Measurable f)
    (c R : ℝ) (hR : ∀ u, ‖f u‖ ≤ R) :
    Integrable (fun p : U × Ω => testWeight ξ c (f p.1) p.2) (μ.prod P) := by
  have hm := measurable_testWeight hξ hf c
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  have hnorm (u : U) : (∫ ω, ‖testWeight ξ c (f u) ω‖ ∂P) =
      Real.exp (‖f u‖ ^ 2 / 2 - c) := by
    rw [← integral_testWeight hξ]
    exact integral_congr_ae (ae_of_all _ fun _ => Real.norm_of_nonneg (Real.exp_pos _).le)
  constructor
  · exact ae_of_all _ fun u =>
      (hξ.integrable_exp_eval (f u)).mul_const (Real.exp (-c)) |>.congr
        (ae_of_all _ fun ω => (Real.exp_add _ _).symm)
  · simp_rw [hnorm]
    apply (integrable_const (Real.exp (R ^ 2 / 2 - c))).mono'
      ((hf.norm.pow_const 2).div_const 2 |>.sub_const c |>.exp |>.aestronglyMeasurable)
    exact ae_of_all _ fun u => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      have h := pow_le_pow_left₀ (norm_nonneg _) (hR u) 2
      linarith only [h]

/-- The averaged weight is integrable under the noise law. -/
public theorem integrable_testMass {f : U → NoiseSpace l} (hf : Measurable f)
    (c R : ℝ) (hR : ∀ u, ‖f u‖ ≤ R) :
    Integrable (testMass ξ c μ f) P := by
  exact (integrable_testWeight_prod (μ := μ) hξ hf c R hR).integral_prod_right

/-- Joint integrability gives the almost sure equality between the real and extended masses. -/
public theorem ae_testMass_eq_lintegral {f : U → NoiseSpace l} (hf : Measurable f)
    (c R : ℝ) (hR : ∀ u, ‖f u‖ ≤ R) :
    (fun ω => ENNReal.ofReal (testMass ξ c μ f ω)) =ᵐ[P]
      fun ω => ∫⁻ u, ENNReal.ofReal (testWeight ξ c (f u) ω) ∂μ := by
  have h := integrable_testWeight_prod (μ := μ) hξ hf c R hR
  filter_upwards [h.prod_left_ae] with ω hω
  exact ofReal_integral_eq_lintegral_ofReal hω (ae_of_all _ fun _ => (Real.exp_pos _).le)

/-- Averaging over a fixed prior preserves the (L^1) convergence of uniformly bounded tests. -/
public theorem tendsto_integral_abs_mass_sub {f : ℕ → U → NoiseSpace l} {g : U → NoiseSpace l}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (c R : ℝ) (hb : ∀ n u, ‖f n u‖ ≤ R) (hbg : ∀ u, ‖g u‖ ≤ R)
    (hlim : ∀ u, Tendsto (fun n => f n u) atTop (𝓝 (g u))) :
    Tendsto (fun n => ∫ ω, |testMass ξ c μ (f n) ω - testMass ξ c μ g ω| ∂P)
      atTop (𝓝 0) := by
  let W := fun (n : ℕ) (u : U) ω => testWeight ξ c (f n u) ω
  let V := fun (u : U) ω => testWeight ξ c (g u) ω
  have hW (n : ℕ) : Integrable (Function.uncurry (W n)) (μ.prod P) :=
    integrable_testWeight_prod hξ (hf n) c R (hb n)
  have hV : Integrable (Function.uncurry V) (μ.prod P) :=
    integrable_testWeight_prod hξ hg c R hbg
  have hD (n : ℕ) : Integrable (fun p : U × Ω => |W n p.1 p.2 - V p.1 p.2|) (μ.prod P) :=
    ((hW n).sub hV).norm
  have hl (n : ℕ) : (∫ ω, |testMass ξ c μ (f n) ω - testMass ξ c μ g ω| ∂P) ≤
      ∫ u, ∫ ω, |W n u ω - V u ω| ∂P ∂μ := by
    rw [← integral_prod _ (hD n), integral_prod_symm _ (hD n)]
    apply integral_mono_ae (((hW n).integral_prod_right.sub hV.integral_prod_right).norm)
      (hD n).integral_prod_right
    filter_upwards [(hW n).prod_left_ae, hV.prod_left_ae] with ω hω hω'
    change |(∫ u, W n u ω ∂μ) - (∫ u, V u ω ∂μ)| ≤ _
    change Integrable (fun u => W n u ω) μ at hω
    change Integrable (fun u => V u ω) μ at hω'
    rw [← integral_sub hω hω']
    exact norm_integral_le_integral_norm (fun u : U => W n u ω - V u ω)
  have hud (n : ℕ) (u : U) : ‖∫ ω, |W n u ω - V u ω| ∂P‖ ≤
      2 * Real.exp (R ^ 2 / 2 - c) := by
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
    have hi (h : NoiseSpace l) : Integrable (testWeight ξ c h) P :=
      (hξ.integrable_exp_eval h).mul_const (Real.exp (-c)) |>.congr
        (ae_of_all _ fun _ => (Real.exp_add _ _).symm)
    calc
      _ ≤ ∫ ω, W n u ω + V u ω ∂P := by
        apply integral_mono ((hi _).sub (hi _)).norm ((hi _).add (hi _))
        intro ω
        change |W n u ω - V u ω| ≤ W n u ω + V u ω
        have h₁ : 0 ≤ W n u ω := (Real.exp_pos _).le
        have h₂ : 0 ≤ V u ω := (Real.exp_pos _).le
        exact abs_le.mpr ⟨by linarith only [h₁], by linarith only [h₂]⟩
      _ ≤ _ := by
        change (∫ ω, testWeight ξ c (f n u) ω + testWeight ξ c (g u) ω ∂P) ≤ _
        rw [integral_add (hi _) (hi _), integral_testWeight hξ, integral_testWeight hξ, two_mul]
        apply add_le_add <;> apply Real.exp_le_exp.mpr
        · have hs := pow_le_pow_left₀ (norm_nonneg (f n u)) (hb n u) 2
          linarith only [hs]
        · have hs := pow_le_pow_left₀ (norm_nonneg (g u)) (hbg u) 2
          linarith only [hs]
  have hpoint : ∀ᵐ u ∂μ, Tendsto (fun n => ∫ ω, |W n u ω - V u ω| ∂P) atTop (𝓝 0) :=
    ae_of_all μ fun u => tendsto_integral_abs_weight_sub hξ c (hlim u)
  have hlim' : Tendsto (fun n => ∫ u, ∫ ω, |W n u ω - V u ω| ∂P ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (fun _ : U => 2 * Real.exp (R ^ 2 / 2 - c))
      (fun n => ((hD n).integral_prod_left).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ (hud n))
      hpoint
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim'
    (fun _ => integral_nonneg fun _ => abs_nonneg _) hl

end

end KPZ.TailsHeight
