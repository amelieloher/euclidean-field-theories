module

public import Phi44Eps.Proofs.Foundations.Reversible.Flow.BrownianAverage
public import Phi44Eps.Proofs.Foundations.Reversible.Energy.Calculus
import Phi44Eps.Proofs.Foundations.Reversible.Flow.BoundedEvolution
import Phi44Eps.Proofs.Foundations.Reversible.Flow.Cutoff
import Phi44Eps.Proofs.Foundations.Reversible.Flow.PathLocalize
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Compact-test evolution of the Brownian diffusion

Localization extends the generator identity to potentials with a global lower bound of the Hessian and only
local bounds on their derivatives.

Background for the finite reversible diffusions (paper `paper/phi44eps.tex`, lines 5673, 6137). Ported from
the formalization of the four-dimensional model, `Phi44/Proofs/S1314/TorusRev`.
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace Set Filter Metric
open scoped Gradient NNReal Topology Laplacian

namespace Phi44Eps.Proofs.Reversible.Flow

open Energy

variable {ι : Type*} [Fintype ι]
variable (Ψ : EuclideanSpace ℝ ι → ℝ) (hΨ : ContDiff ℝ 2 Ψ) (K : ℝ)
  (hess : ∀ x u : EuclideanSpace ℝ ι, -K * ‖u‖ ^ 2 ≤ ⟪u, Energy.hess Ψ x u⟫_ℝ)

private theorem semigroupLocalized_average_limit
    (χ : ℕ → EuclideanSpace ℝ ι → ℝ)
    (hχ : ∀ (n : ℕ) x, ‖x‖ < (n : ℝ) + 1 → χ n =ᶠ[𝓝 x] fun _ => 1)
    (Φ : ℕ → EuclideanSpace ℝ ι → ℝ) (hΦ : ∀ n x, Φ n x = χ n x * Ψ x)
    (hΦc : ∀ n, ContDiff ℝ 2 (Φ n)) (K' : ℕ → ℝ)
    (H' : ∀ n x u, -K' n * ‖u‖ ^ 2 ≤ ⟪u, Energy.hess (Φ n) x u⟫_ℝ)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C)
    (s : ℝ≥0) (x : EuclideanSpace ℝ ι) :
    Tendsto (fun n => gradientBrownianAverage (Φ n) (hΦc n) (K' n) (H' n) s f
      (gradientBrownian_integrable_bounded hf.measurable ⟨C, hC⟩) x)
      atTop (𝓝 (gradientBrownianAverage Ψ hΨ K hess s f
        (gradientBrownian_integrable_bounded hf.measurable ⟨C, hC⟩) x)) := by
  simp_rw [gradientBrownianAverage_of_path _ _ _ _ hf.measurable]
  refine tendsto_integral_of_dominated_convergence (fun _ => C) ?_ (integrable_const C)
    (fun _ => ae_of_all _ fun _ => hC _) (ae_of_all _ fun w => ?_)
  · intro n
    exact (hf.comp ((continuous_gradientDiffusionPath_eval (Φ n) (hΦc n) (K' n) (H' n) s).comp
      (continuous_const.prodMk (continuous_const_smul _)))).aestronglyMeasurable
  · let W := Real.sqrt 2 • w
    let X (r : ℝ) := gradientDiffusionPath Ψ hΨ K hess x W r.toNNReal
    have hc : Continuous X :=
      (gradientDiffusionPath Ψ hΨ K hess x W).continuous.comp continuous_real_toNNReal
    obtain ⟨R, hR⟩ := (isCompact_Icc (a := 0) (b := (s : ℝ))).bddAbove_image hc.norm.continuousOn
    obtain ⟨N, hN⟩ := exists_nat_gt R
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    congr 1
    apply semigroupDiffusionPath_eq_of_gradient_eq_along hΨ (hΦc n) hess (H' n)
    intro r hr
    have hx : ‖X r‖ < (n : ℝ) + 1 :=
      ((hR ⟨r, hr, rfl⟩).trans_lt hN).trans_le
        ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one))
    have he : Φ n =ᶠ[𝓝 (X r)] Ψ := by
      filter_upwards [hχ n (X r) hx] with y hy
      rw [hΦ, hy, one_mul]
    change ∇ Ψ (X r) = ∇ (Φ n) (X r)
    rw [← (toDual ℝ _).injective.eq_iff, toDual_gradient, toDual_gradient]
    exact he.fderiv_eq.symm

private theorem semigroupLocalized_generator_zero {V g : EuclideanSpace ℝ ι → ℝ}
    {x : EuclideanSpace ℝ ι} (hx : x ∉ tsupport g) : generator V g x = 0 := by
  have he : g =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  rw [generator, (laplacian_congr_nhds he).eq_of_nhds, he.fderiv_eq]
  simp

omit [Fintype ι] in
private theorem semigroupLocalized_paired_limit {ν : Measure (EuclideanSpace ℝ ι)}
    {A : EuclideanSpace ℝ ι → ℝ} (hA : Integrable A ν)
    {u : ℕ → EuclideanSpace ℝ ι → ℝ} {v : EuclideanSpace ℝ ι → ℝ}
    (hu : ∀ n, Measurable (u n)) {C : ℝ} (hC : ∀ n x, ‖u n x‖ ≤ C)
    (hlim : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (v x))) :
    Tendsto (fun n => ∫ x, A x * u n x ∂ν) atTop (𝓝 (∫ x, A x * v x ∂ν)) :=
  tendsto_integral_of_dominated_convergence (fun x => ‖A x‖ * C)
    (fun n => hA.aestronglyMeasurable.mul (hu n).aestronglyMeasurable) (hA.norm.mul_const C)
    (fun n => ae_of_all _ fun x => by rw [norm_mul]; gcongr; exact hC n x)
    (ae_of_all _ fun x => (hlim x).const_mul _)

private theorem semigroupBrownian_compact_evolution_unnormalized {f g : EuclideanSpace ℝ ι → ℝ}
    (hf : SemigroupC1b f) (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) (t : ℝ≥0) :
    (∫ x, Real.exp (-Ψ x) * g x * gradientBrownianAverage Ψ hΨ K hess t f hf.gradientBrownian_integrable x) -
      (∫ x, Real.exp (-Ψ x) * g x * f x) =
        ∫ s in 0..(t : ℝ), ∫ x, Real.exp (-Ψ x) * generator Ψ g x *
          gradientBrownianAverage Ψ hΨ K hess s.toNNReal f hf.gradientBrownian_integrable x := by
  obtain ⟨χ, hχc, _, _, hχ⟩ := semigroupCompactCutoffs (E := EuclideanSpace ℝ ι)
  let Φ (n : ℕ) (x : EuclideanSpace ℝ ι) := χ n x * Ψ x
  have hΦc (n : ℕ) : ContDiff ℝ 2 (Φ n) := (hχc n).1.of_le (by simp) |>.mul hΨ
  have hΦs (n : ℕ) : HasCompactSupport (Φ n) := (hχc n).2.mul_right
  have hbounds (n : ℕ) := semigroupCompactPotential_bounds (hΦc n) (hΦs n)
  choose B hB using fun n => (hbounds n).1
  choose L hL using fun n => (hbounds n).2
  obtain ⟨C, hC⟩ := hf.bounded
  let P (s : ℝ≥0) := gradientBrownianAverage Ψ hΨ K hess s f hf.gradientBrownian_integrable
  let Q (n : ℕ) (s : ℝ≥0) := gradientBrownianAverage (Φ n) (hΦc n) (L n) (hL n) s f hf.gradientBrownian_integrable
  let a (x : EuclideanSpace ℝ ι) := Real.exp (-Ψ x) * g x
  let b (x : EuclideanSpace ℝ ι) := Real.exp (-Ψ x) * generator Ψ g x
  let a' (n : ℕ) (x : EuclideanSpace ℝ ι) := Real.exp (-Φ n x) * g x
  let b' (n : ℕ) (x : EuclideanSpace ℝ ι) := Real.exp (-Φ n x) * generator (Φ n) g x
  have hai : Integrable a :=
    ((Real.continuous_exp.comp hΨ.continuous.neg).mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left
  have hbi : Integrable b :=
    ((Real.continuous_exp.comp hΨ.continuous.neg).mul (continuous_generator (hΨ.of_le (by norm_num)) hg)).integrable_of_hasCompactSupport (compact_generator Ψ hgc).mul_left
  have hu (n : ℕ) (s : ℝ≥0) : Measurable (Q n s) := gradientBrownianAverage_measurable _ _ _ _
    hf.contDiff.continuous.measurable _ hf.gradientBrownian_integrable
  have hb (n : ℕ) (s : ℝ≥0) (x : EuclideanSpace ℝ ι) : ‖Q n s x‖ ≤ C :=
    gradientBrownianAverage_norm_le _ _ _ _ hf.contDiff.continuous.measurable hC _ _
  have hlim (s : ℝ≥0) (x : EuclideanSpace ℝ ι) :
      Tendsto (fun n => Q n s x) atTop (𝓝 (P s x)) :=
    semigroupLocalized_average_limit Ψ hΨ K hess χ hχ Φ (fun _ _ => rfl) hΦc L hL
      hf.contDiff.continuous hC s x
  have hevent : ∀ᶠ n in atTop, a' n = a ∧ b' n = b := by
    obtain ⟨R, hR⟩ := hgc.isBounded.subset_closedBall (0 : EuclideanSpace ℝ ι)
    obtain ⟨N, hN⟩ := exists_nat_gt R
    filter_upwards [eventually_ge_atTop N] with n hn
    have he (x : EuclideanSpace ℝ ι) (hx : x ∈ tsupport g) : Φ n =ᶠ[𝓝 x] Ψ := by
      have hh : ‖x‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hR hx
      have hx' : ‖x‖ < (n : ℝ) + 1 :=
        (hh.trans_lt hN).trans_le ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one))
      filter_upwards [hχ n x hx'] with y hy
      simp only [Φ, hy, one_mul]
    constructor
    · funext x
      by_cases hx : x ∈ tsupport g
      · simp only [a', a, (he x hx).eq_of_nhds]
      · simp only [a', a, image_eq_zero_of_notMem_tsupport hx, mul_zero]
    · funext x
      by_cases hx : x ∈ tsupport g
      · dsimp only [b', b, generator]
        have hgrad : ∇ (Φ n) x = ∇ Ψ x := (toDual ℝ _).injective (by
          rw [toDual_gradient, toDual_gradient]
          exact (he x hx).fderiv_eq)
        rw [(he x hx).eq_of_nhds, hgrad]
      · simp only [b', b, semigroupLocalized_generator_zero hx, mul_zero]
  have hleft := (semigroupLocalized_paired_limit hai (fun n => hu n t) (fun n => hb n t)
    (hlim t)).sub (tendsto_const_nhds (x := ∫ x, a x * f x))
  have hright : Tendsto (fun n => ∫ s in 0..(t : ℝ), ∫ x, b x * Q n s.toNNReal x)
      atTop (𝓝 (∫ s in 0..(t : ℝ), ∫ x, b x * P s.toNNReal x)) := by
    have hI (F : ℝ → ℝ) : (∫ s in 0..(t : ℝ), F s) = ∫ s in Ioc 0 (t : ℝ), F s :=
      intervalIntegral.integral_of_le t.2
    simp_rw [hI]
    let B₀ := ∫ x, ‖b x‖ * C
    refine tendsto_integral_of_dominated_convergence (fun _ => B₀) ?_ (integrable_const _) ?_ ?_
    · intro n
      exact (semigroupBrownian_paired_continuous (Φ n) (hΦc n) (L n) (hL n)
        hf.contDiff.continuous hC hbi).aestronglyMeasurable
    · intro n
      refine ae_of_all _ fun s => (norm_integral_le_integral_norm _).trans ?_
      have hb₀ : Integrable (fun x => ‖b x‖ * C) := hbi.norm.mul_const _
      have hdom (x : EuclideanSpace ℝ ι) : ‖b x * Q n s.toNNReal x‖ ≤ ‖b x‖ * C := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hb n _ _) (norm_nonneg _)
      exact integral_mono (hb₀.mono' (hbi.aestronglyMeasurable.mul
        (hu n _).aestronglyMeasurable) (ae_of_all _ hdom)).norm hb₀ hdom
    · exact ae_of_all _ fun s => semigroupLocalized_paired_limit hbi (fun n => hu n _)
        (fun n => hb n _) (hlim s.toNNReal)
  apply tendsto_nhds_unique_of_eventuallyEq hleft hright
  filter_upwards [hevent] with n hn
  have hn' := semigroupBrownian_bounded_compact_evolution (Φ n) (hΦc n) (L n) (hL n)
    hf hg hgc (hB n) t
  change (∫ x, a' n x * Q n t x) - (∫ x, a' n x * f x) =
    ∫ s in 0..(t : ℝ), ∫ x, b' n x * Q n s.toNNReal x at hn'
  simpa only [hn.1, hn.2] using hn'

/-- The Brownian diffusion solves the weak scalar generator equation against
compact tests, for every semiconvex potential. -/
theorem semigroupBrownian_compact_evolution {f g : EuclideanSpace ℝ ι → ℝ}
    (hf : SemigroupC1b f) (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) (t : ℝ≥0) :
    (∫ x, g x * gradientBrownianAverage Ψ hΨ K hess t f hf.gradientBrownian_integrable x ∂gibbs Ψ) -
      (∫ x, g x * f x ∂gibbs Ψ) =
        ∫ s in 0..(t : ℝ), ∫ x, generator Ψ g x *
          gradientBrownianAverage Ψ hΨ K hess s.toNNReal f hf.gradientBrownian_integrable x ∂gibbs Ψ := by
  simp_rw [integral_gibbs, ← mul_assoc, ← mul_sub, intervalIntegral.integral_const_mul,
    semigroupBrownian_compact_evolution_unnormalized Ψ hΨ K hess hf hg hgc t]

end Phi44Eps.Proofs.Reversible.Flow
