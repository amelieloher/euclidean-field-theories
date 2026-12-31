module

public import Phi44Eps.Statements.Foundations.FndB.FormDomain
import Phi44Eps.Proofs.Foundations.GaussianParts.ByParts
import Phi44Eps.Proofs.Foundations.GaussianParts.FormGraph
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Conditional means with a Gaussian noise preserve the form domain

`FormDomainTransition.Stmt` (paper `paper/phi44eps.tex`, lines 7928 and 8660–8690). Let `η = h + A φ + ζ` and `T u(φ) = E[u(η) | φ] = ∫ u(h + A φ + z) dγ(z)`.
* For a test function `f` one differentiates under the integral: `T f` is smooth, bounded with its gradient, and `∂(T f) = Aᵀ T(∂f)`. It has no compact support, but it is in the form domain
  (`hasFormGradient_of_bounded`).
* By Jensen's inequality `T` is a contraction from `L²` of the law of `η` to `L²` of the law of `φ` (`eLpNorm_mean_le`), also for functions with values in a Euclidean space.
* A pair `(u, V)` in the form domain is a limit of pairs `(f, ∂f)`, and the form domain of the law of `φ` is closed.

The proof uses only that `φ` and `ζ` are independent and that `η` has the law `μ'`; the densities and the Gaussian law of `ζ` play no role.
-/

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped ContDiff ENNReal Topology

namespace Phi44Eps.Proofs

open GaussianParts

/-! ### Smoothness of means -/

private theorem hasFDerivAt_mean {G E : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : Measure G) [IsFiniteMeasure ν] {f : G → E} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (y : G) : HasFDerivAt (fun y => ∫ z, f (y + z) ∂ν) (∫ z, fderiv ℝ f (y + z) ∂ν) y := by
  have hf' : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  obtain ⟨C₀, h₀⟩ := hf.continuous.bounded_above_of_compact_support hc
  obtain ⟨C₁, h₁⟩ := hf'.bounded_above_of_compact_support (hc.fderiv ℝ)
  have hm (y : G) : AEStronglyMeasurable (fun z => f (y + z)) ν :=
    ((hf.continuous.comp (continuous_const.add continuous_id)).stronglyMeasurable_of_hasCompactSupport (hc.comp_homeomorph (Homeomorph.addLeft y))).aestronglyMeasurable
  have hm' : AEStronglyMeasurable (fun z => fderiv ℝ f (y + z)) ν :=
    ((hf'.comp (continuous_const.add continuous_id)).stronglyMeasurable_of_hasCompactSupport ((hc.fderiv ℝ).comp_homeomorph (Homeomorph.addLeft y))).aestronglyMeasurable
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun y z => fderiv ℝ f (y + z)) (bound := fun _ => C₁) univ_mem (Eventually.of_forall hm)
    (Integrable.of_bound (hm y) C₀ (Eventually.of_forall fun z => h₀ _)) hm' (Eventually.of_forall fun z y _ => h₁ _) (integrable_const _) (Eventually.of_forall fun z y _ => ?_)
  exact (hasFDerivAt_comp_add_right z).2 (hf.differentiable one_ne_zero (y + z)).hasFDerivAt

private theorem contDiff_mean_nat {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] (ν : Measure G) [IsFiniteMeasure ν] (n : ℕ) :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (f : G → E), ContDiff ℝ ∞ f → HasCompactSupport f → ContDiff ℝ n fun y => ∫ z, f (y + z) ∂ν := by
  induction n with
  | zero =>
    intro E _ _ f hf hc
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun y => (hasFDerivAt_mean ν (hf.of_le (by simp)) hc y).continuousAt)
  | succ n ih =>
    intro E _ _ f hf hc
    have hd (y : G) := hasFDerivAt_mean ν (hf.of_le (by simp)) hc y
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun y => (hd y).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (fun y => ∫ z, f (y + z) ∂ν) = fun y => ∫ z, fderiv ℝ f (y + z) ∂ν from funext fun y => (hd y).fderiv]
    exact ih _ _ (hf.fderiv_right (by simp)) (hc.fderiv ℝ)

/-! ### Jensen's inequality -/

private theorem eLpNorm_two_sq {α E : Type*} [MeasurableSpace α] {ν : Measure α} [NormedAddCommGroup E] {f : α → E} (hf : AEStronglyMeasurable f ν) : eLpNorm f 2 ν ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  simp

/-- The mean over a part of the variables is a contraction in `L²`. -/
private theorem eLpNorm_mean_le {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {γ : Measure β} [SFinite μ]
    [IsProbabilityMeasure γ] {H : α × β → E} (hH : AEStronglyMeasurable H (μ.prod γ)) : eLpNorm (fun a => ∫ b, H (a, b) ∂γ) 2 μ ≤ eLpNorm H 2 (μ.prod γ) := by
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, eLpNorm_two_sq hH.integral_prod_right', eLpNorm_two_sq hH, lintegral_prod _ (hH.enorm.pow_const 2)]
  refine lintegral_mono_ae ?_
  filter_upwards [hH.prodMk_left] with a ha
  rw [← eLpNorm_two_sq ha]
  gcongr
  exact (enorm_integral_le_lintegral_enorm _).trans ((eLpNorm_one_eq_lintegral_enorm ha).symm.le.trans (eLpNorm_le_eLpNorm_of_exponent_le one_le_two))

/-! ### The transition -/

section Transition

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- `Aᵀ` between the Euclidean spaces. -/
private noncomputable def adj (A : Matrix Y X ℝ) : EuclideanSpace ℝ Y →L[ℝ] EuclideanSpace ℝ X :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun _ : X => ℝ).symm : (X → ℝ) →L[ℝ] EuclideanSpace ℝ X).comp
    ((Matrix.toLin' Aᵀ).toContinuousLinearMap.comp ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Y => ℝ) : EuclideanSpace ℝ Y →L[ℝ] (Y → ℝ)))

omit [Fintype X] [DecidableEq X] in
private theorem adj_apply (A : Matrix Y X ℝ) (v : EuclideanSpace ℝ Y) : (adj A v).ofLp = Aᵀ *ᵥ v.ofLp := rfl

/-- The mean of a test function over the noise, as a function of `φ`: it is in the form domain, and its gradient is `Aᵀ` applied to the mean of the gradient. -/
private theorem hasFormGradient_mean (μ : Measure (X → ℝ)) [IsFiniteMeasure μ] (γ : Measure (Y → ℝ)) [IsProbabilityMeasure γ] (A : Matrix Y X ℝ) (h : Y → ℝ) (f : SpinTestFunction Y) :
    HasFormGradient μ (fun φ => ∫ z, f.1 (h + A *ᵥ φ + z) ∂γ) fun φ => adj A (∫ z, gradE f.1 (h + A *ᵥ φ + z) ∂γ) := by
  have hf₁ : ContDiff ℝ 1 f.1 := f.2.1.of_le (by simp)
  have hg : Continuous (gradE f.1) := gradE_continuous hf₁
  obtain ⟨C₀, h₀⟩ := hf₁.continuous.bounded_above_of_compact_support f.2.2
  obtain ⟨C₁, h₁⟩ := hg.bounded_above_of_compact_support (gradE_hasCompactSupport f.2.2)
  obtain ⟨C₂, h₂⟩ := (hf₁.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (f.2.2.fderiv ℝ)
  let L : (X → ℝ) →L[ℝ] (Y → ℝ) := (Matrix.toLin' A).toContinuousLinearMap
  have hL (φ : X → ℝ) : L φ = A *ᵥ φ := rfl
  have hs : ContDiff ℝ ∞ fun φ => ∫ z, f.1 (h + A *ᵥ φ + z) ∂γ :=
    (contDiff_infty.2 fun n => contDiff_mean_nat γ n ℝ f.1 f.2.1 f.2.2).comp (contDiff_const.add L.contDiff)
  have hi (y : Y → ℝ) : Integrable (fun z => gradE f.1 (y + z)) γ :=
    Integrable.of_bound (hg.comp (continuous_const.add continuous_id)).aestronglyMeasurable C₁ (Eventually.of_forall fun z => h₁ _)
  have hi' (y : Y → ℝ) : Integrable (fun z => fderiv ℝ f.1 (y + z)) γ :=
    Integrable.of_bound ((hf₁.continuous_fderiv one_ne_zero).comp (continuous_const.add continuous_id)).aestronglyMeasurable C₂ (Eventually.of_forall fun z => h₂ _)
  have hgrad : gradE (fun φ => ∫ z, f.1 (h + A *ᵥ φ + z) ∂γ) = fun φ => adj A (∫ z, gradE f.1 (h + A *ᵥ φ + z) ∂γ) := by
    funext φ
    ext x
    have hd : HasFDerivAt (fun φ => ∫ z, f.1 (h + A *ᵥ φ + z) ∂γ) ((∫ z, fderiv ℝ f.1 (h + A *ᵥ φ + z) ∂γ).comp L) φ :=
      HasFDerivAt.comp (g := fun y => ∫ z, f.1 (y + z) ∂γ) (f := fun φ => h + L φ) φ (hasFDerivAt_mean γ hf₁ f.2.2 (h + L φ)) (L.hasFDerivAt.const_add h)
    rw [gradE_apply, hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.integral_apply (hi' _), hL]
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun z => ?_)) (((EuclideanSpace.proj x : EuclideanSpace ℝ X →L[ℝ] ℝ).comp (adj A)).integral_comp_comm (hi (h + A *ᵥ φ)))
    change fderiv ℝ f.1 (h + A *ᵥ φ + z) (A *ᵥ Pi.single x 1) = (Aᵀ *ᵥ spinGradient f.1 (h + A *ᵥ φ + z)) x
    rw [← dotProduct_spinGradient, mulVec_single_one]
    rfl
  rw [← hgrad]
  have hn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : (Y → ℝ) → E} {C : ℝ} (hC : ∀ y, ‖g y‖ ≤ C) (y : Y → ℝ) : ‖∫ z, g (y + z) ∂γ‖ ≤ C := by
    simpa using norm_integral_le_of_norm_le_const (μ := γ) (Eventually.of_forall fun z => hC (y + z))
  refine hasFormGradient_of_bounded hs (C := max C₀ (‖adj A‖ * C₁)) (fun φ => (hn h₀ _).trans (le_max_left _ _)) fun φ => ?_
  rw [hgrad]
  exact ((adj A).le_opNorm_of_le (hn h₁ _)).trans (le_max_right _ _)

private theorem memLp_testFunction {μ : Measure (Y → ℝ)} [IsFiniteMeasure μ] (f : SpinTestFunction Y) : MemLp f.1 2 μ ∧ MemLp (gradE f.1) 2 μ :=
  ⟨f.2.1.continuous.memLp_of_hasCompactSupport f.2.2, (gradE_continuous (f.2.1.of_le (by simp))).memLp_of_hasCompactSupport (gradE_hasCompactSupport f.2.2)⟩

omit [DecidableEq X] [DecidableEq Y] in
/-- Convergence of the means in `L²`. -/
private theorem tendsto_mean {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure (X → ℝ)} [IsFiniteMeasure μ] {γ μ' : Measure (Y → ℝ)} [IsProbabilityMeasure γ]
    {τ : (X → ℝ) × (Y → ℝ) → Y → ℝ} (hτ : MeasurePreserving τ (μ.prod γ) μ') {f : ℕ → (Y → ℝ) → E} {u : (Y → ℝ) → E} (hf : ∀ n, MemLp (f n) 2 μ') (hu : MemLp u 2 μ')
    (hlim : Tendsto (fun n => eLpNorm (f n - u) 2 μ') atTop (𝓝 0)) : Tendsto (fun n => eLpNorm ((fun φ => ∫ z, f n (τ (φ, z)) ∂γ) - fun φ => ∫ z, u (τ (φ, z)) ∂γ) 2 μ) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) fun n => ?_
  have h₁ := (hf n).comp_measurePreserving hτ
  have h₂ := hu.comp_measurePreserving hτ
  have he : ((fun φ => ∫ z, f n (τ (φ, z)) ∂γ) - fun φ => ∫ z, u (τ (φ, z)) ∂γ) =ᵐ[μ] fun φ => ∫ z, ((f n - u) ∘ τ) (φ, z) ∂γ := by
    filter_upwards [(h₁.integrable one_le_two).prod_right_ae, (h₂.integrable one_le_two).prod_right_ae] with φ h₃ h₄
    exact (integral_sub h₃ h₄).symm
  have h₅ := ((hf n).sub hu).aestronglyMeasurable
  rw [eLpNorm_congr_ae he, ← eLpNorm_comp_measurePreserving h₅ hτ]
  exact eLpNorm_mean_le (h₅.comp_measurePreserving hτ)

end Transition

/-- **Conditional means with a Gaussian noise preserve the form domain.** -/
public theorem formDomainTransition : FormDomainTransition.Stmt := by
  intro X Y _ _ _ _ U U' A S h _ _ hprob _ hlaw u V huV
  let τ : (X → ℝ) × (Y → ℝ) → Y → ℝ := fun p => h + A *ᵥ p.1 + p.2
  have hτm : Measurable τ := (((measurable_mulVec A).comp measurable_fst).const_add h).add measurable_snd
  have hτ : MeasurePreserving τ ((gibbsMeasure U).prod (centredGaussian S)) (gibbsMeasure U') := ⟨hτm, hlaw⟩
  have hprob' : IsProbabilityMeasure (gibbsMeasure U') := hlaw ▸ (Measure.isProbabilityMeasure_map_iff hτm.aemeasurable).2 inferInstance
  obtain ⟨f, hf₀, hf₁⟩ := (hasFormGradient_coe huV).exists_seq
  have hu := Lp.memLp u
  have hV := Lp.memLp V
  have hu' := hu.comp_measurePreserving hτ
  have hV' := hV.comp_measurePreserving hτ
  have t₀ := tendsto_mean hτ (fun n => (memLp_testFunction (f n)).1) hu hf₀
  have t₁ := tendsto_mean hτ (fun n => (memLp_testFunction (f n)).2) hV hf₁
  have m₀ : MemLp (fun φ => ∫ z, u (τ (φ, z)) ∂centredGaussian S) 2 (gibbsMeasure U) := (eLpNorm_mean_le hu'.aestronglyMeasurable).trans_lt hu'
  have m₁ : MemLp (fun φ => ∫ z, V (τ (φ, z)) ∂centredGaussian S) 2 (gibbsMeasure U) := (eLpNorm_mean_le hV'.aestronglyMeasurable).trans_lt hV'
  have m₂ : MemLp (fun φ => adj A (∫ z, V (τ (φ, z)) ∂centredGaussian S)) 2 (gibbsMeasure U) := (adj A).comp_memLp' m₁
  have hlim : HasFormGradient (gibbsMeasure U) (fun φ => ∫ z, u (τ (φ, z)) ∂centredGaussian S) fun φ => adj A (∫ z, V (τ (φ, z)) ∂centredGaussian S) := by
    have hT (n : ℕ) := hasFormGradient_mean (gibbsMeasure U) (centredGaussian S) A h (f n)
    refine HasFormGradient.of_tendsto hT m₀ m₂ t₀ ?_
    have hc := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ‖adj A‖) t₁ (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at hc
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun _ => zero_le) fun n => ?_
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((hT n).choose_spec.choose.sub m₂).aestronglyMeasurable (Eventually.of_forall fun φ => ?_) 2
    simp only [Pi.sub_apply, ← map_sub]
    exact (adj A).le_opNorm _
  obtain ⟨n₀, n₁, hd⟩ := hlim
  refine ⟨n₀.toLp _, n₁.toLp _, hd, n₀.coeFn_toLp, ?_⟩
  filter_upwards [n₁.coeFn_toLp, (hV'.integrable one_le_two).prod_right_ae] with φ h₁ h₂
  rw [h₁, adj_apply]
  congr 1
  funext y
  exact ((EuclideanSpace.proj y : EuclideanSpace ℝ Y →L[ℝ] ℝ).integral_comp_comm h₂).symm

end Phi44Eps.Proofs
