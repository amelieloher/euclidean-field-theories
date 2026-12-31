module

public import KPZ.Proofs.Sec05.Kernel.GaussianCoordinates
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Smooth bounded functions in the Gaussian jet closure

Smooth cutoffs increasing to the whole configuration space approximate both entries of
the jet in Gaussian `L²`. This supplies the form-domain membership in Step 1.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology

namespace KPZ.Kernel

/-- The partial gradients in the particle positions, expressed using the full derivative. -/
@[expose] public noncomputable def particleGradient {n : ℕ} (f : (Fin n → Plane) → ℝ)
    (y : Fin n → Plane) (i : Fin n) : Plane :=
  (InnerProductSpace.toDual ℝ Plane).symm
    ((fderiv ℝ f y).comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => Plane) i))

private theorem particleGradient_eq {n : ℕ} {f : (Fin n → Plane) → ℝ} (hf : Differentiable ℝ f)
    (y : Fin n → Plane) (i : Fin n) :
    particleGradient f y i = gradient (fun z => f (Function.update y i z)) (y i) := by
  apply (InnerProductSpace.toDual ℝ Plane).injective
  simp only [particleGradient, LinearIsometryEquiv.apply_symm_apply, toDual_gradient]
  have hu := hasFDerivAt_update (𝕜 := ℝ) y (i := i) (y i)
  have he : ContinuousLinearMap.pi (Pi.single i (ContinuousLinearMap.id ℝ Plane)) =
      ContinuousLinearMap.single ℝ (fun _ : Fin n => Plane) i := by
    ext z j
    by_cases hj : j = i
    · subst j
      simp
    · simp [Pi.single_eq_of_ne hj]
  rw [he] at hu
  have hc := (hf (Function.update y i (y i))).hasFDerivAt.comp (y i) hu
  simpa only [Function.comp_def, Function.update_eq_self] using hc.fderiv.symm

public theorem continuous_particleGradient {n : ℕ} {f : (Fin n → Plane) → ℝ}
    (hf : ContDiff ℝ 1 f) : Continuous (particleGradient f) := by
  apply continuous_pi
  intro i
  exact (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp
    ((ContinuousLinearMap.compL ℝ Plane (Fin n → Plane) ℝ).flip
      (ContinuousLinearMap.single ℝ (fun _ : Fin n => Plane) i)).continuous |>.comp
        (hf.continuous_fderiv one_ne_zero)

public theorem norm_particleGradient_le {n : ℕ} (f : (Fin n → Plane) → ℝ)
    (y : Fin n → Plane) : ‖particleGradient f y‖ ≤ ‖fderiv ℝ f y‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  rw [particleGradient, LinearIsometryEquiv.norm_map]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_single_le_one ℝ (fun _ : Fin n => Plane) i))

private theorem memLp_continuous_bounded {A F : Type*} [TopologicalSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace A] [SecondCountableTopology A] [NormedAddCommGroup F] {μ : Measure A} [IsFiniteMeasure μ]
    {f : A → F} (h : Continuous f) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) :
    MemLp f 2 μ :=
  (memLp_top_of_bound h.aestronglyMeasurable B (ae_of_all _ hB)).mono_exponent le_top

private theorem toLp_tendsto_of_bounded {A F : Type*} [TopologicalSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace A] [SecondCountableTopology A] [NormedAddCommGroup F] {μ : Measure A} [IsFiniteMeasure μ]
    {f : ℕ → A → F} {g : A → F} (hf : ∀ k, Continuous (f k)) (hg : Continuous g)
    (hfLp : ∀ k, MemLp (f k) 2 μ) (hgLp : MemLp g 2 μ) {B : ℝ}
    (hB : ∀ k x, ‖f k x - g x‖ ≤ B)
    (he : ∀ x, ∀ᶠ k in atTop, f k x = g x) :
    Tendsto (fun k => (hfLp k).toLp (f k)) atTop (𝓝 (hgLp.toLp g)) := by
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hfLp g hgLp).2
  have hlim : Tendsto (fun k => ∫ x, ‖f k x - g x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero (μ := μ) (G := ℝ)]
    apply tendsto_integral_of_dominated_convergence (fun _ => B ^ 2)
    · exact fun k => (((hf k).sub hg).norm.pow 2).aestronglyMeasurable
    · exact integrable_const _
    · exact fun k => ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hB k x) 2
    · apply ae_of_all
      intro x
      apply tendsto_const_nhds.congr'
      filter_upwards [he x] with k hk
      simp only [hk, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hlim
  have h : Tendsto (fun k => ENNReal.ofReal (Real.sqrt (∫ x, ‖f k x - g x‖ ^ 2 ∂μ)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsqrt
  refine h.congr fun k => ?_
  rw [← ofReal_lpNorm ((hfLp k).sub hgLp), lpNorm_eq_integral_norm_rpow_toReal
    (by norm_num) (by simp) ((hfLp k).sub hgLp).aestronglyMeasurable]
  norm_num [Pi.sub_apply, Real.sqrt_eq_rpow]

private def cutoffBump (n k : ℕ) : ContDiffBump (0 : Fin n → Plane) :=
  ⟨(k : ℝ) + 1, 2 * ((k : ℝ) + 1), by positivity, by nlinarith only [Nat.cast_nonneg (α := ℝ) k]⟩

private theorem cutoffBump_eq (n k : ℕ) :
    (cutoffBump n k : (Fin n → Plane) → ℝ) =
      fun x => cutoffBump n 0 (((k : ℝ) + 1)⁻¹ • x) := by
  have hp : (k : ℝ) + 1 ≠ 0 := by positivity
  funext x
  simp only [ContDiffBump.apply, cutoffBump, Nat.cast_zero, zero_add, mul_one, div_one,
    inv_one, sub_zero, one_smul, mul_div_cancel_right₀ _ hp]

private theorem cutoff_fderiv_bound (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k x, ‖fderiv ℝ (cutoffBump n k : (Fin n → Plane) → ℝ) x‖ ≤ B := by
  let f := (cutoffBump n 0 : (Fin n → Plane) → ℝ)
  have hF := (cutoffBump n 0).hasCompactSupport.fderiv (𝕜 := ℝ)
  have hc := ((cutoffBump n 0).contDiff (n := 1)).continuous_fderiv one_ne_zero
  obtain ⟨A, hA⟩ := hF.isCompact.exists_bound_of_continuousOn hc.continuousOn
  have hA' (x : Fin n → Plane) : ‖fderiv ℝ f x‖ ≤ max A 0 := by
    by_cases hx : x ∈ tsupport (fderiv ℝ f)
    · exact (hA x hx).trans (le_max_left _ _)
    · rw [Function.notMem_support.1 (fun h => hx (subset_closure h)), norm_zero]
      exact le_max_right _ _
  refine ⟨max A 0, le_max_right _ _, fun k x => ?_⟩
  rw [cutoffBump_eq, fderiv_comp_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hs : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [Nat.cast_nonneg (α := ℝ) k])
  exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans (hA' _)

/-- The compactly supported approximants converge to both parts of the jet. -/
public theorem bounded_smoothJet_mem_closure {n : ℕ} {f : (Fin n → Plane) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (B₀ B₁ : ℝ) (h₀ : ∀ y, ‖f y‖ ≤ B₀) (h₁ : ∀ y, ‖fderiv ℝ f y‖ ≤ B₁) :
    ∃ q ∈ closure (smoothGaussianJets n),
      (q.1 : (Fin n → Plane) → ℝ) =ᵐ[stdGaussianConfig n] f ∧
      (q.2 : (Fin n → Plane) → (Fin n → Plane)) =ᵐ[stdGaussianConfig n] particleGradient f := by
  let : IsProbabilityMeasure (stdGaussianConfig n) := stdGaussianConfig_probability n
  let f₁ (k : ℕ) : (Fin n → Plane) → ℝ := cutoffBump n k * f
  have hF (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (f₁ k) := (cutoffBump n k).contDiff.mul hf
  have hff : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hFf (k : ℕ) : ContDiff ℝ 1 (f₁ k) := (hF k).of_le (by simp)
  have hcont (k : ℕ) := continuous_particleGradient (hFf k)
  obtain ⟨D, _, hD⟩ := cutoff_fderiv_bound n
  have hf₁ (k : ℕ) (x : Fin n → Plane) : ‖f₁ k x‖ ≤ B₀ := by
    change ‖cutoffBump n k x * f x‖ ≤ B₀
    rw [norm_mul, Real.norm_of_nonneg (cutoffBump n k).nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) (cutoffBump n k).le_one).trans (h₀ x)
  have hd₁ (k : ℕ) (x : Fin n → Plane) : ‖fderiv ℝ (f₁ k) x‖ ≤ B₁ + B₀ * D := by
    dsimp only [f₁]
    rw [fderiv_mul (((cutoffBump n k).contDiff (n := 1)).differentiable one_ne_zero x)
      (hff.differentiable one_ne_zero x)]
    apply (norm_add_le _ _).trans
    simp only [norm_smul, Real.norm_of_nonneg (cutoffBump n k).nonneg]
    exact add_le_add
      ((mul_le_of_le_one_left (norm_nonneg _) (cutoffBump n k).le_one).trans (h₁ x))
      (mul_le_mul (h₀ x) (hD k x) (norm_nonneg _) ((norm_nonneg _).trans (h₀ x)))
  have he (x : Fin n → Plane) : ∀ᶠ k in atTop, f₁ k =ᶠ[𝓝 x] f := by
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    filter_upwards [eventually_ge_atTop N] with k hk
    have hball : x ∈ ball 0 (cutoffBump n k).rIn := by
      rw [mem_ball_zero_iff]
      change ‖x‖ < (k : ℝ) + 1
      have hh : (N : ℝ) ≤ k := by exact_mod_cast hk
      linarith only [hN, hh]
    filter_upwards [isOpen_ball.mem_nhds hball] with y hy
    change cutoffBump n k y * f y = f y
    rw [(cutoffBump n k).one_of_mem_closedBall (ball_subset_closedBall hy), one_mul]
  let hfLp := memLp_continuous_bounded (μ := stdGaussianConfig n) hff.continuous h₀
  let hgLp := memLp_continuous_bounded (μ := stdGaussianConfig n) (continuous_particleGradient hff)
    (fun x => (norm_particleGradient_le f x).trans (h₁ x))
  let hfa (k : ℕ) := memLp_continuous_bounded (μ := stdGaussianConfig n) (hFf k).continuous (hf₁ k)
  let hga (k : ℕ) := memLp_continuous_bounded (μ := stdGaussianConfig n) (hcont k)
    (fun x => (norm_particleGradient_le (f₁ k) x).trans (hd₁ k x))
  let q : GaussianJet n := (hfLp.toLp f, hgLp.toLp (particleGradient f))
  let qk (k : ℕ) : GaussianJet n := ((hfa k).toLp (f₁ k), (hga k).toLp (particleGradient (f₁ k)))
  have hqk (k : ℕ) : qk k ∈ smoothGaussianJets n := by
    refine ⟨f₁ k, hF k, (cutoffBump n k).hasCompactSupport.mul_right, (hfa k).coeFn_toLp, ?_⟩
    exact (hga k).coeFn_toLp.trans (ae_of_all _ fun y => funext fun i =>
      particleGradient_eq ((hFf k).differentiable one_ne_zero) y i)
  have ht₀ : Tendsto (fun k => (qk k).1) atTop (𝓝 q.1) :=
    toLp_tendsto_of_bounded (fun k => (hFf k).continuous) hff.continuous hfa hfLp
      (fun k x => (norm_sub_le _ _).trans (add_le_add (hf₁ k x) (h₀ x)))
      (fun x => (he x).mono fun _ h => h.eq_of_nhds)
  have ht₁ : Tendsto (fun k => (qk k).2) atTop (𝓝 q.2) := by
    apply toLp_tendsto_of_bounded hcont (continuous_particleGradient hff) hga hgLp
    · intro k x
      exact (norm_sub_le _ _).trans (add_le_add
        ((norm_particleGradient_le _ _).trans (hd₁ k x))
        ((norm_particleGradient_le _ _).trans (h₁ x)))
    · intro x
      filter_upwards [he x] with k h
      funext i
      simp only [particleGradient, h.fderiv_eq]
  exact ⟨q, mem_closure_of_tendsto (ht₀.prodMk_nhds ht₁) (Eventually.of_forall hqk),
    hfLp.coeFn_toLp, hgLp.coeFn_toLp⟩

end KPZ.Kernel
