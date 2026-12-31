module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Compact approximation for the form

Smooth cutoffs exhaust the particle space in the form estimate at
Step 3 of the proof of Lemma 8.4. They preserve a smooth input locally for
all sufficiently large radii and dominate each directional derivative by a
linear combination of the input and its original derivative.

The cutoff construction is adapted from LiebThirring,
`LiebThirring.Sobolev.exists_compact_smooth_schwartz_cutoff_sequence`.
-/

open Filter MeasureTheory
open scoped Topology ENNReal

namespace KPZ.Foundations.FormBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Compact smooth approximations with pointwise domination of values and derivatives. -/
public theorem exists_compact_cutoff_sequence {u : E → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ∃ (C : ℝ) (uₖ : ℕ → E → ℝ), 0 ≤ C ∧
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (uₖ k) ∧ HasCompactSupport (uₖ k)) ∧
      (∀ x, ∀ᶠ k in atTop, uₖ k =ᶠ[𝓝 x] u) ∧
      (∀ k x, |uₖ k x| ≤ |u x|) ∧
      ∀ k x v, |fderiv ℝ (uₖ k) x v| ≤ |fderiv ℝ u x v| + C * ‖v‖ * |u x| := by
  let χ : ContDiffBump (0 : E) := default
  let s : ℕ → ℝ := fun k => ((k : ℝ) + 1)⁻¹
  have hs₀ (k : ℕ) : 0 < s k := inv_pos.mpr (by positivity)
  have hs₁ (k : ℕ) : s k ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith only [Nat.cast_nonneg (α := ℝ) k])
  have hs : Tendsto s atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1
      (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop))
  let p (k : ℕ) (x : E) := χ (s k • x)
  have hp (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (p k) :=
    χ.contDiff.comp (contDiff_id.const_smul (s k))
  have hpK (k : ℕ) : HasCompactSupport (p k) := χ.hasCompactSupport.comp_smul (hs₀ k).ne'
  have hp_bd (k : ℕ) (x : E) : |p k x| ≤ 1 := by
    rw [abs_of_nonneg χ.nonneg]
    exact χ.le_one
  have hd (k : ℕ) (x : E) : fderiv ℝ (p k) x = s k • fderiv ℝ χ (s k • x) := by
    have hh : HasFDerivAt (p k)
        ((fderiv ℝ χ (s k • x)).comp (s k • ContinuousLinearMap.id ℝ E)) x :=
      (((χ.contDiff : ContDiff ℝ (⊤ : ℕ∞) (χ : E → ℝ)).differentiable (by simp)
        (s k • x)).hasFDerivAt).comp x ((hasFDerivAt_id x).const_smul (s k))
    rw [hh.fderiv]
    ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_smul]
  obtain ⟨C, hC⟩ := (χ.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    ((χ.contDiff : ContDiff ℝ (⊤ : ℕ∞) (χ : E → ℝ)).continuous_fderiv (by simp))
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hd_bd (k : ℕ) (x : E) : ‖fderiv ℝ (p k) x‖ ≤ C := by
    rw [hd, norm_smul, Real.norm_eq_abs, abs_of_pos (hs₀ k)]
    exact (mul_le_mul_of_nonneg_left (hC _) (hs₀ k).le).trans (mul_le_of_le_one_left hC₀ (hs₁ k))
  let uₖ (k : ℕ) (x : E) := p k x * u x
  refine ⟨C, uₖ, hC₀, fun k => ⟨(hp k).mul hu, (hpK k).mul_right⟩, ?_, ?_, ?_⟩
  · intro x
    have hx : Tendsto (fun k => s k • x) atTop (𝓝 (0 : E)) := by
      simpa only [zero_smul] using hs.smul_const x
    filter_upwards [hx.eventually (Metric.ball_mem_nhds _ χ.rIn_pos)] with k hk
    have hloc := (χ.eventuallyEq_one_of_mem_ball hk).comp_tendsto
      ((continuous_id.const_smul (s k)).tendsto x)
    filter_upwards [hloc] with y hy
    change p k y = 1 at hy
    simp only [uₖ, hy, one_mul]
  · intro k x
    change |p k x * u x| ≤ |u x|
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hp_bd k x)
  · intro k x v
    have hd₁ := ((hp k).differentiable (by simp) x).hasFDerivAt
    have hd₂ := (hu.differentiable (by simp) x).hasFDerivAt
    change |fderiv ℝ (p k * u) x v| ≤ _
    rw [(hd₁.mul hd₂).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    calc
      _ ≤ |p k x * fderiv ℝ u x v| + |u x * fderiv ℝ (p k) x v| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul, abs_mul, mul_comm |u x|]
        refine add_le_add (mul_le_of_le_one_left (abs_nonneg _) (hp_bd k x)) ?_
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        exact ((fderiv ℝ (p k) x).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (hd_bd k x) (norm_nonneg v))

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

/-- A bounded-potential quadratic form inequality passes from compactly supported smooth
tests to smooth tests with square-integrable values and directional derivatives. -/
public theorem form_on_smooth_of_compact {ι : Type*} [Fintype ι] (v : ι → E)
    {V : E → ℝ} (hV : Measurable V) {K Λ : ℝ} (hK : ∀ x, |V x| ≤ K)
    (hform : ∀ f : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      (∫ x, V x * f x ^ 2 ∂μ) ≤ Λ * (∫ x, f x ^ 2 ∂μ) +
        (∫ x, ∑ i, (fderiv ℝ f x (v i)) ^ 2 ∂μ) / 2)
    {u : E → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hu₂ : MemLp u 2 μ)
    (hd₂ : ∀ i, MemLp (fun x => fderiv ℝ u x (v i)) 2 μ) :
    (∫ x, V x * u x ^ 2 ∂μ) ≤ Λ * (∫ x, u x ^ 2 ∂μ) +
      (∫ x, ∑ i, (fderiv ℝ u x (v i)) ^ 2 ∂μ) / 2 := by
  obtain ⟨C, w, hC, hw, hloc, hw_bd, hd_bd⟩ := exists_compact_cutoff_sequence hu
  have hK₀ : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hval : Tendsto (fun k => ∫ x, w k x ^ 2 ∂μ) atTop (𝓝 (∫ x, u x ^ 2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => u x ^ 2)
      (fun k => ((hw k).1.continuous.pow 2).aestronglyMeasurable) hu₂.integrable_sq
      (fun k => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sq_le_sq.mpr (hw_bd k x)
    · apply tendsto_const_nhds.congr'
      filter_upwards [hloc x] with k hk
      rw [hk.self_of_nhds]
  have hpot : Tendsto (fun k => ∫ x, V x * w k x ^ 2 ∂μ) atTop
      (𝓝 (∫ x, V x * u x ^ 2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => K * u x ^ 2)
      (fun k => (hV.mul ((hw k).1.continuous.measurable.pow_const 2)).aestronglyMeasurable)
      (hu₂.integrable_sq.const_mul K)
      (fun k => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (w k x))]
      exact mul_le_mul (hK x) (sq_le_sq.mpr (hw_bd k x)) (sq_nonneg _) hK₀
    · apply tendsto_const_nhds.congr'
      filter_upwards [hloc x] with k hk
      rw [hk.self_of_nhds]
  let b (i : ι) (x : E) := 2 * ((fderiv ℝ u x (v i)) ^ 2 + (C * ‖v i‖) ^ 2 * u x ^ 2)
  have hb (i : ι) : Integrable (b i) μ :=
    ((hd₂ i).integrable_sq.add (hu₂.integrable_sq.const_mul ((C * ‖v i‖) ^ 2))).const_mul 2
  have hgrad : Tendsto (fun k => ∫ x, ∑ i, (fderiv ℝ (w k) x (v i)) ^ 2 ∂μ)
      atTop (𝓝 (∫ x, ∑ i, (fderiv ℝ u x (v i)) ^ 2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ∑ i, b i x) ?_
      (integrable_finsetSum _ fun i _ => hb i)
      (fun k => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · intro k
      exact (continuous_finsetSum _ fun i _ =>
        ((((hw k).1.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine Finset.sum_le_sum fun i _ => ?_
      have hh := pow_le_pow_left₀ (abs_nonneg _) (hd_bd k x (v i)) 2
      have ht := two_mul_le_add_sq (|fderiv ℝ u x (v i)|) (C * ‖v i‖ * |u x|)
      unfold b
      simp only [mul_pow, sq_abs] at ht
      rw [sq_abs] at hh
      refine hh.trans ?_
      rw [add_sq, sq_abs, mul_pow, sq_abs]
      linarith only [ht]
    · apply tendsto_const_nhds.congr'
      filter_upwards [hloc x] with k hk
      rw [hk.fderiv_eq]
  exact le_of_tendsto_of_tendsto hpot ((hval.const_mul Λ).add (hgrad.div_const 2))
    (Eventually.of_forall fun k => hform (w k) (hw k).1 (hw k).2)

end KPZ.Foundations.FormBound
