module

public import Phi44.Proofs.S1314.TorusRev.Infra.Semigroup2.Invariance
public import Phi44.Proofs.S1314.TorusRev.Infra.Semigroup2.KernelL2
public import Mathlib.Analysis.InnerProductSpace.Symmetric
import Phi44.Proofs.S1314.TorusRev.Infra.Semigroup2.Symmetry
import Phi44.Proofs.S1314.TorusRev.Infra.Semigroup2.TestApproximation
import Phi44.Proofs.S1314.TorusRev.Infra.HelfferSjostrand.Form
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Gibbs reversibility of the Brownian semigroup

The Brownian operators from the Langevin dynamics of the paper
are symmetric contractions on scalar (L^2(mu)).
Taking indicator tests gives detailed balance.
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace Set Filter
open scoped Gradient NNReal Topology ContDiff MeasureTheory

namespace Phi44.Proofs.TorusRev.Infra

open HelfferSjostrand

variable {ι : Type*} [Fintype ι]
variable (Ψ : EuclideanSpace ℝ ι → ℝ) (hΨ : ContDiff ℝ 2 Ψ) (K : ℝ)
  (hess : ∀ x u : EuclideanSpace ℝ ι, -K * ‖u‖ ^ 2 ≤ ⟪u, HelfferSjostrand.hess Ψ x u⟫_ℝ)

/-- The variance-two Brownian transition as an operator on scalar Gibbs
(L^2). -/
@[expose] noncomputable def gradientBrownianL2 (hZ : Integrable (fun x => Real.exp (-Ψ x)))
    (t : ℝ≥0) : Lp ℝ 2 (gibbs Ψ) →L[ℝ] Lp ℝ 2 (gibbs Ψ) :=
  letI : IsProbabilityMeasure (gibbs Ψ) := isProbabilityMeasure_tilted hZ
  semigroupKernelL2 (gradientBrownianKernel Ψ hΨ K hess t)
    (semigroupBrownian_invariant Ψ hΨ K hess hZ t)

variable (hZ : Integrable (fun x => Real.exp (-Ψ x)))
include hZ

theorem gradientBrownianL2_apply_ae (t : ℝ≥0) {u : Lp ℝ 2 (gibbs Ψ)}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : u =ᵐ[gibbs Ψ] f) :
    ∀ᵐ x ∂gibbs Ψ, Integrable f (gradientBrownianKernel Ψ hΨ K hess t x) ∧
      gradientBrownianL2 Ψ hΨ K hess hZ t u x = ∫ y, f y ∂gradientBrownianKernel Ψ hΨ K hess t x := by
  let : IsProbabilityMeasure (gibbs Ψ) := isProbabilityMeasure_tilted hZ
  let κ := gradientBrownianKernel Ψ hΨ K hess t
  have he : ∀ᵐ x ∂gibbs Ψ, ∀ᵐ y ∂κ x, u y = f y :=
    Measure.ae_ae_of_ae_comp (by rw [(semigroupBrownian_invariant Ψ hΨ K hess hZ t).def]; exact hf)
  have hi : Integrable u (κ ∘ₘ gibbs Ψ) := by
    rw [(semigroupBrownian_invariant Ψ hΨ K hess hZ t).def]
    exact (Lp.memLp u).integrable (by norm_num)
  filter_upwards [semigroupKernelL2_ae κ (semigroupBrownian_invariant Ψ hΨ K hess hZ t) u,
    he, Measure.ae_integrable_of_integrable_comp hi] with x hx hxe hix
  exact ⟨hix.congr hxe, hx.trans (integral_congr_ae hxe)⟩

theorem gradientBrownianL2_apply_average_ae (t : ℝ≥0) {u : Lp ℝ 2 (gibbs Ψ)}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : u =ᵐ[gibbs Ψ] f)
    (hi : ∀ x, Integrable f (gradientBrownianKernel Ψ hΨ K hess t x)) :
    (gradientBrownianL2 Ψ hΨ K hess hZ t u : EuclideanSpace ℝ ι → ℝ) =ᵐ[gibbs Ψ]
      gradientBrownianAverage Ψ hΨ K hess t f hi :=
  (gradientBrownianL2_apply_ae Ψ hΨ K hess hZ t hf).mono fun _ hx => hx.2

theorem gradientBrownianL2_add (s t : ℝ≥0) :
    gradientBrownianL2 Ψ hΨ K hess hZ (s + t) =
      (gradientBrownianL2 Ψ hΨ K hess hZ s).comp (gradientBrownianL2 Ψ hΨ K hess hZ t) := by
  ext u : 1
  let μ := gibbs Ψ
  let : IsProbabilityMeasure μ := isProbabilityMeasure_tilted hZ
  let κ := gradientBrownianKernel Ψ hΨ K hess s
  let η := gradientBrownianKernel Ψ hΨ K hess t
  have hInv (r : ℝ≥0) := (semigroupBrownian_invariant Ψ hΨ K hess hZ r).def
  have hi : Integrable u ((η ∘ₖ κ) ∘ₘ μ) := by
    rw [← Measure.comp_assoc]
    have hs : κ ∘ₘ μ = μ := hInv s
    have ht : η ∘ₘ μ = μ := hInv t
    rw [hs, ht]
    exact (Lp.memLp u).integrable (by norm_num)
  have he := Measure.ae_integrable_of_integrable_comp hi
  apply Lp.ext
  filter_upwards [gradientBrownianL2_apply_ae Ψ hΨ K hess hZ (s + t) (EventuallyEq.rfl (f := ⇑u)),
    gradientBrownianL2_apply_ae Ψ hΨ K hess hZ s
      ((gradientBrownianL2_apply_ae Ψ hΨ K hess hZ t (EventuallyEq.rfl (f := ⇑u))).mono
        fun _ hx => hx.2), he]
    with x hx hy hi
  change _ = gradientBrownianL2 Ψ hΨ K hess hZ s (gradientBrownianL2 Ψ hΨ K hess hZ t u) x
  rw [hx.2, hy.2, gradientBrownianKernel_add]
  exact Kernel.integral_comp hi

/-- Symmetry of the constructed Brownian transition on all of Gibbs
(L^2). -/
theorem gradientBrownianL2_isSymmetric (t : ℝ≥0) :
    (gradientBrownianL2 Ψ hΨ K hess hZ t).toLinearMap.IsSymmetric := by
  let μ := gibbs Ψ
  let : IsProbabilityMeasure μ := isProbabilityMeasure_tilted hZ
  let T := gradientBrownianL2 Ψ hΨ K hess hZ t
  let S : Set (Lp ℝ 2 μ) := {u | ∃ f : EuclideanSpace ℝ ι → ℝ,
    u =ᵐ[μ] f ∧ HasCompactSupport f ∧ ContDiff ℝ ∞ f}
  have hd : Dense S := Lp.dense_hasCompactSupport_contDiff (μ := μ) (p := 2) (by simp)
  have hs (u : Lp ℝ 2 μ) (hu : u ∈ S) (v : Lp ℝ 2 μ) (hv : v ∈ S) :
      ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ := by
    obtain ⟨f, huf, hfc, hfs⟩ := hu
    obtain ⟨g, hvg, hgc, hgs⟩ := hv
    have hf := semigroupC1b_of_compact (hfs.of_le (by simp)) hfc
    have hg := semigroupC1b_of_compact (hgs.of_le (by simp)) hgc
    rw [inner_eq_integral_of_ae
      (gradientBrownianL2_apply_average_ae Ψ hΨ K hess hZ t huf hf.gradientBrownian_integrable) hvg,
      inner_eq_integral_of_ae huf
        (gradientBrownianL2_apply_average_ae Ψ hΨ K hess hZ t hvg hg.gradientBrownian_integrable)]
    have he := semigroupBrownian_symmetric_c1 Ψ hΨ K hess hZ hf hg t
    simp only [Real.inner_apply]
    simpa only [mul_comm (gradientBrownianAverage Ψ hΨ K hess t f hf.gradientBrownian_integrable _)]
      using he
  have hall (u : Lp ℝ 2 μ) (hu : u ∈ S) (v : Lp ℝ 2 μ) :
      ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ :=
    closure_minimal (fun v hv => hs u hu v hv)
      (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner T.continuous)) (hd v)
  intro u v
  exact closure_minimal (fun u hu => hall u hu v)
    (isClosed_eq (T.continuous.inner continuous_const) (continuous_id.inner continuous_const)) (hd u)

/-- Detailed balance for the variance-two Brownian kernel of
`conditional#derivative-flow`. -/
theorem semigroupBrownian_reversible (t : ℝ≥0) :
    (gradientBrownianKernel Ψ hΨ K hess t).IsReversible (gibbs Ψ) := by
  let μ := gibbs Ψ
  let : IsProbabilityMeasure μ := isProbabilityMeasure_tilted hZ
  let κ := gradientBrownianKernel Ψ hΨ K hess t
  intro A B hA hB
  let iA := indicatorConstLp (μ := μ) 2 hA (measure_ne_top μ A) (1 : ℝ)
  let iB := indicatorConstLp (μ := μ) 2 hB (measure_ne_top μ B) (1 : ℝ)
  have hiA : iA =ᵐ[μ] A.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
  have hiB : iB =ᵐ[μ] B.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
  have h := (gradientBrownianL2_isSymmetric Ψ hΨ K hess hZ t) iA iB
  change ⟪gradientBrownianL2 Ψ hΨ K hess hZ t iA, iB⟫_ℝ =
    ⟪iA, gradientBrownianL2 Ψ hΨ K hess hZ t iB⟫_ℝ at h
  rw [inner_eq_integral_of_ae
    ((gradientBrownianL2_apply_ae Ψ hΨ K hess hZ t hiA).mono fun _ hx => hx.2) hiB,
    inner_eq_integral_of_ae hiA
      ((gradientBrownianL2_apply_ae Ψ hΨ K hess hZ t hiB).mono fun _ hx => hx.2)] at h
  have he (S : Set (EuclideanSpace ℝ ι)) (hS : MeasurableSet S) (x : EuclideanSpace ℝ ι) :
      (∫ y, S.indicator (fun _ => (1 : ℝ)) y ∂κ x) = (κ x S).toReal := by
    rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one]
    rfl
  have h₁ (x : EuclideanSpace ℝ ι) : (κ x A).toReal * B.indicator (fun _ => (1 : ℝ)) x =
      B.indicator (fun y => (κ y A).toReal) x := by
    by_cases hx : x ∈ B <;> simp [hx]
  have h₂ (x : EuclideanSpace ℝ ι) : A.indicator (fun _ => (1 : ℝ)) x * (κ x B).toReal =
      A.indicator (fun y => (κ y B).toReal) x := by
    by_cases hx : x ∈ A <;> simp [hx]
  change (∫ x, ⟪(∫ y, A.indicator (fun _ => (1 : ℝ)) y ∂κ x),
      B.indicator (fun _ => (1 : ℝ)) x⟫_ℝ ∂μ) =
    (∫ x, ⟪A.indicator (fun _ => (1 : ℝ)) x,
      (∫ y, B.indicator (fun _ => (1 : ℝ)) y ∂κ x)⟫_ℝ ∂μ) at h
  simp_rw [Real.inner_apply, he A hA, he B hB, h₁, h₂, integral_indicator hA, integral_indicator hB] at h
  have hfin (S U : Set (EuclideanSpace ℝ ι)) : (∫⁻ x in S, κ x U ∂μ) ≠ ⊤ := by
    refine ne_of_lt ((lintegral_mono (g := fun _ => 1) (fun x => ?_)).trans_lt ?_)
    · exact (measure_mono (subset_univ U)).trans_eq (measure_univ (μ := κ x))
    · rw [lintegral_const]
      simpa only [one_mul] using measure_lt_top (μ.restrict S) univ
  apply (ENNReal.toReal_eq_toReal_iff' (hfin A B) (hfin B A)).mp
  rw [← integral_toReal (κ.measurable_coe hB).aemeasurable (ae_of_all _ fun x => measure_lt_top (κ x) B),
    ← integral_toReal (κ.measurable_coe hA).aemeasurable (ae_of_all _ fun x => measure_lt_top (κ x) A)]
  exact h.symm

end Phi44.Proofs.TorusRev.Infra
