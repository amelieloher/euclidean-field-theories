module

public import Phi44.Proofs.S12.Metric.MeanIntegration
public import Phi44.Proofs.S12.Metric.MeanStep
public import Phi44.Proofs.S12.Metric.Induction

/-!
# The mean step for a conditional transport

Using the actual conditional Gibbs kernel, the link and transport
equations give the two joint expectations in paper lines 3975 and
3982. The entrywise moment estimates then give (e.meanstep).
-/

open Filter MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal Matrix ContDiff

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N]
variable {μ : Measure (TorusField N)} [IsProbabilityMeasure μ]

/-- Joint disintegration and the quantitative mean recursion at one
native step. The means of both forms are taken in their level laws. -/
public theorem metric_conditional_mean_step (hSchur : SchurTest.Stmt)
    (hGrad : ConditionalExpectation.Gradient.Stmt)
    {V : TorusField (b * N) → ℝ} (hVm : Measurable V) (hV : HasBoundedHigherDerivs V)
    {c : ℝ} (hc : 0 < c) (hH : ∀ s : TorusField N, HessianGE c (conditionalPotential b V s))
    (hprob : ∀ s, IsProbabilityMeasure (conditionalLaw b V s))
    (J : Matrix (TorusSite (b * N)) (TorusSite N) ℝ)
    (L : TorusField N → TorusField (b * N) → Matrix (TorusSite (b * N)) (TorusSite N) ℝ)
    (hL : IsLink b V L)
    (Q : TorusField (b * N) → Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ)
    (Qnext : TorusField N → Matrix (TorusSite N) (TorusSite N) ℝ)
    (C : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ)
    (hQnext : ∀ s y z, Qnext s y z = ((b : ℝ) ^ 2)⁻¹ *
      ∫ φ, ((L s φ)ᵀ * Q φ * L s φ) y z ∂conditionalLaw b V s)
    (ν : Measure (TorusField (b * N)))
    (hν : (μ ⊗ₘ metric_conditionalKernel hVm).map Prod.snd = ν)
    (hQint : ∀ x z, Integrable (fun φ => Q φ x z) ν)
    (P T : Matrix (TorusSite (b * N)) (TorusSite N) ℝ)
    (U W S : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ)
    {p e u w s kΓ kH kJ kQ : ℝ} (hP : MetricSchurBound P p) (hT : MetricSchurBound T e)
    (hU : MetricSchurBound U u) (hW : MetricSchurBound W w) (hS : MetricSchurBound S s)
    (hΓ₀ : 0 ≤ kΓ) (hH₀ : 0 ≤ kH) (hJ₀ : 0 ≤ kJ) (hQ₀ : 0 ≤ kQ)
    (hCD : IsUnit (C + (blockAvg b N)ᵀ * blockAvg b N).det)
    (hJref : (C + (blockAvg b N)ᵀ * blockAvg b N) * J = (blockAvg b N)ᵀ)
    (hΓ : MetricBilinearBound (C + (blockAvg b N)ᵀ * blockAvg b N)⁻¹ kΓ)
    (hHmean : MetricBilinearBound (Matrix.of (fun x z => ∫ φ, hessian V φ x z ∂ν) - C) kH)
    (hJmean : MetricBilinearBound J kJ) (hQmean : MetricBilinearBound (metric_mean_form ν Q) kQ)
    (hJ : ∀ x y, |J x y| ≤ P x y)
    (hLbound : ∀ x y s φ, |L s φ x y| ≤ P x y)
    (hQbar : ∀ x z, |metric_mean_form ν Q x z| ≤ U x z) :
    let τ := μ ⊗ₘ metric_conditionalKernel hVm
    (∀ x y, MemLp (fun p => L p.1 p.2 x y - J x y) 2 τ ∧
      lpNorm (fun p => L p.1 p.2 x y - J x y) 2 τ ≤ T x y) →
    (∀ x z, MemLp (fun p => Q p.2 x z - metric_mean_form ν Q x z) 2 τ ∧
      lpNorm (fun p => Q p.2 x z - metric_mean_form ν Q x z) 2 τ ≤ W x z) →
    (∀ x z, MemLp (fun p => hessian V p.2 x z - C x z) 2 τ ∧
      lpNorm (fun p => hessian V p.2 x z - C x z) 2 τ ≤ S x z) →
    (∀ y z, Integrable (fun φ => Qnext φ y z) μ) ∧
    FormLE (metric_mean_form μ Qnext - ((b : ℝ) ^ 2)⁻¹ • (Jᵀ * metric_mean_form ν Q * J))
      ((((b : ℝ) ^ 2)⁻¹ *
        (2 * kJ * kQ * (kΓ * (kH * kJ + s * e)) + (e ^ 2 * u + 2 * p * w * e))) • 1) := by
  intro τ hE hQ hHlp
  let : IsMarkovKernel (metric_conditionalKernel hVm) := metric_conditionalKernel_markov hVm hprob
  let D := (blockAvg b N)ᵀ * blockAvg b N
  let Qbar := metric_mean_form ν Q
  let Q₀ := fun p : TorusField N × TorusField (b * N) => Q p.2 - Qbar
  let E := fun p : TorusField N × TorusField (b * N) => L p.1 p.2 - J
  let H := fun p : TorusField N × TorusField (b * N) => hessian V p.2
  have hE' (x y) : MemLp (fun p => E p x y) 2 τ ∧ lpNorm (fun p => E p x y) 2 τ ≤ T x y := hE x y
  have hQ' (x z) : MemLp (fun p => Q₀ p x z) 2 τ ∧ lpNorm (fun p => Q₀ p x z) 2 τ ≤ W x z := hQ x z
  have hLE (p) : J + E p = L p.1 p.2 := by dsimp only [E]; abel
  have hQQ (p) : Qbar + Q₀ p = Q p.2 := by dsimp only [Q₀]; abel
  have hL' (x y) : ∀ᵐ p ∂τ, |J x y + E p x y| ≤ P x y := ae_of_all _ fun p => by
    rw [← Matrix.add_apply, hLE]
    exact hLbound x y p.1 p.2
  have hrem := metric_mean_remainder (μ := τ) J Qbar E Q₀ P T U W hP.entry_nonneg hT.entry_nonneg
    hU.entry_nonneg hW.entry_nonneg hJ hL' hQbar hE' hQ'
  have hQf (x z) : Integrable (fun p => Q p.2 x z) τ := by
    have hh := hQint x z
    rw [← hν] at hh
    exact (integrable_map_measure hh.aestronglyMeasurable measurable_snd.aemeasurable).mp hh
  have hQcenter (x z) : ∫ p, Q₀ p x z ∂τ = 0 := by
    have hi := hQint x z
    rw [← hν] at hi
    have hh := integral_map measurable_snd.aemeasurable hi.aestronglyMeasurable
    rw [hν] at hh
    change ∫ p, Q p.2 x z - Qbar x z ∂τ = 0
    rw [integral_sub (hQf x z) (integrable_const _), integral_const, probReal_univ, one_smul]
    exact sub_eq_zero.mpr hh.symm
  have hmean (y z) : Integrable (fun φ => Qnext φ y z) μ ∧
      (∫ φ, Qnext φ y z ∂μ) = ((b : ℝ) ^ 2)⁻¹ *
        ∫ p, ((J + E p)ᵀ * (Qbar + Q₀ p) * (J + E p)) y z ∂τ := by
    have hh := (metric_mean_expansion (μ := τ) J Qbar E Q₀
      (fun x y => (hE' x y).1) (fun x z => ⟨(hQ' x z).1, hQcenter x z⟩) y z (hrem y z).1).1
    simp_rw [hLE, hQQ] at hh ⊢
    exact metric_joint_mean_transport hVm hprob L Q Qnext y z hh (fun φ => hQnext φ y z)
  have hHi (x z) : Integrable (fun p => H p x z) τ := by
    have hh := memLp_one_iff_integrable.mp ((hHlp x z).1.mono_exponent (by norm_num))
    have hi := hh.add (integrable_const (C x z))
    change Integrable (fun p => (H p x z - C x z) + C x z) τ at hi
    simpa only [sub_add_cancel] using hi
  have hHmean' : MetricBilinearBound (Matrix.of (fun x z => ∫ p, H p x z ∂τ) - C) kH := by
    have hm (x z) : Continuous (fun φ => hessian V φ x z) := by
      have hh := hV.contDiff.differentiable_iteratedFDeriv (m := 2)
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 2))
      exact (hh.continuousMultilinear_apply_const (fun i => Pi.single (![x, z] i) (1 : ℝ))).continuous
    have hh (x z) := integral_map (μ := τ) measurable_snd.aemeasurable
      ((hm x z).aestronglyMeasurable (μ := τ.map Prod.snd))
    rw [hν] at hh
    simpa only [H, ← hh] using hHmean
  have heq (x y) : ∫ p, ((H p + D) * (J + E p)) x y ∂τ = ((C + D) * J) x y := by
    simp_rw [hLE]
    change (∫ p, ((hessian V p.2 + D) * L p.1 p.2) x y ∂τ) = _
    have hi : Integrable (fun p => ((hessian V p.2 + D) * L p.1 p.2) x y) τ := by
      simp only [Matrix.mul_apply, Matrix.add_apply]
      refine integrable_finsetSum _ fun z _ => ?_
      have h := (hHi x z).add (integrable_const (D x z))
      have hLm : AEStronglyMeasurable (fun p => L p.1 p.2 z y) τ := by
        have h := (hE z y).1.aestronglyMeasurable.add (aestronglyMeasurable_const (b := J z y))
        change AEStronglyMeasurable (fun p => (L p.1 p.2 z y - J z y) + J z y) τ at h
        simpa only [sub_add_cancel] using h
      refine (h.abs.const_mul (P z y)).mono' (h.aestronglyMeasurable.mul hLm) ?_
      filter_upwards with p
      simp only [H, Real.norm_eq_abs, abs_mul, Pi.add_apply]
      rw [mul_comm (P z y)]
      exact mul_le_mul_of_nonneg_left (hLbound z y p.1 p.2) (abs_nonneg _)
    rw [metric_joint_mean_link hVm hGrad hV hc hH hprob hL x y hi, hJref]
    rfl
  refine ⟨fun y z => (hmean y z).1, ?_⟩
  exact metric_mean_step_of_moments (μ := τ) hSchur H E Q₀ C D Qbar J
    (metric_mean_form μ Qnext) P T U W S hP hT hU hW hS hΓ₀ hH₀ hJ₀ hQ₀
    (inv_nonneg.mpr (sq_nonneg _)) hCD hΓ hHmean' hJmean hQmean hJ hL' hQbar
    hE' hQ' hQcenter hHlp heq (fun y z => (hmean y z).2)

end Phi44.Proofs
