module

public import Phi44.Proofs.S12.OneForm.Cutoff
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Weighted integration by parts with a smooth factor

Testing the distributional gradient against the smooth factor times
the Gibbs density gives the adjoint identity used at lines 4804–4808.
The compactly supported tests are extended by dominated convergence.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology ComplexConjugate

namespace Phi44.Proofs

variable {X : Type} [Fintype X] [DecidableEq X]

private theorem cubic_weighted_adj_compact {H : (X → ℝ) → ℝ} (hH : ContDiff ℝ ∞ H)
    {f : (X → ℝ) → ℂ} {G : (X → ℝ) → X → ℂ}
    (hf : IsWeakGrad (gibbsLaw H) f G) (i : X) (v : (X → ℝ) → ℝ)
    (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) :
    (∫ φ, G φ i * (v φ : ℂ) ∂gibbsLaw H) =
      ∫ φ, f φ * ((sitePartial i H φ * v φ - sitePartial i v φ : ℝ) : ℂ) ∂gibbsLaw H := by
  let μ := gibbsLaw H
  let ρ (φ : X → ℝ) := Real.exp (-H φ)
  let a (φ : X → ℝ) := sitePartial i H φ * v φ - sitePartial i v φ
  have hρ : ContDiff ℝ ∞ ρ := Real.contDiff_exp.comp (show ContDiff ℝ ∞ (-H) from hH.neg)
  have hder (φ : X → ℝ) : partialAt (fun ψ => ρ ψ * v ψ) i φ = -ρ φ * a φ := by
    have h := ((hH.differentiable (by simp) φ).hasFDerivAt.neg.exp.mul
      ((hv.differentiable (by simp) φ).hasFDerivAt)).fderiv
    unfold partialAt
    rw [show fderiv ℝ (fun ψ => ρ ψ * v ψ) φ = _ from h]
    simp only [_root_.add_apply, _root_.smul_apply, _root_.neg_apply, smul_eq_mul, Pi.neg_apply, sitePartial, ρ, a]
    ring
  have hform := (hf.2.2 _ (hρ.mul hv) hc.mul_left i).2.2
  have he₁ (φ : X → ℝ) :
      f φ * ((partialAt (fun ψ => ρ ψ * v ψ) i φ : ℝ) : ℂ) = -(ρ φ • (f φ * (a φ : ℂ))) := by
    simp only [hder, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_neg]
    ring
  have he₂ (φ : X → ℝ) :
      G φ i * ((ρ φ * v φ : ℝ) : ℂ) = ρ φ • (G φ i * (v φ : ℂ)) := by
    simp only [Complex.real_smul, Complex.ofReal_mul]
    ring
  simp_rw [he₁, he₂, integral_neg] at hform
  have hs (g : (X → ℝ) → ℂ) :
      (∫ φ, g φ ∂μ) = (∫ φ, ρ φ)⁻¹ • ∫ φ, ρ φ • g φ := by
    unfold μ gibbsLaw
    rw [integral_tilted, ← integral_smul]
    apply integral_congr_ae
    exact ae_of_all _ fun φ => by
      change (ρ φ / (∫ ψ, ρ ψ)) • g φ = (∫ ψ, ρ ψ)⁻¹ • (ρ φ • g φ)
      rw [smul_smul, div_eq_mul_inv, mul_comm (∫ ψ, ρ ψ)⁻¹]
  change (∫ φ, G φ i * (v φ : ℂ) ∂μ) = ∫ φ, f φ * (a φ : ℂ) ∂μ
  rw [hs, hs, neg_inj.mp hform]

omit [DecidableEq X] in
private theorem cubic_cutoff_dominated {μ : Measure (X → ℝ)}
    {F : (X → ℝ) → ℂ} (hF : Integrable F μ) :
    Tendsto (fun n : ℕ => ∫ φ, OneForm.cutoff n φ • F φ ∂μ) atTop (𝓝 (∫ φ, F φ ∂μ)) := by
  have hn := tendsto_integral_of_dominated_convergence (μ := μ) (fun φ => ‖F φ‖)
    (F := fun n φ => OneForm.cutoff n φ • F φ) (f := F)
    (fun n => (OneForm.cutoffSmooth n).continuous.aestronglyMeasurable.smul hF.aestronglyMeasurable)
    hF.norm
    (fun n => ae_of_all _ fun φ => by
      rw [norm_smul, Real.norm_of_nonneg (OneForm.cutoffRange n φ).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (OneForm.cutoffRange n φ).2)
    (ae_of_all _ fun φ => by
      apply tendsto_const_nhds.congr'
      filter_upwards [OneForm.cutoffEventuallyOne φ] with _ hh
      rw [hh φ (Metric.mem_ball_self zero_lt_one), one_smul])
  exact hn

private theorem cubic_cutoff_error_dominated {μ : Measure (X → ℝ)}
    {F : (X → ℝ) → ℂ} (hF : Integrable F μ) (i : X) :
    Tendsto (fun n : ℕ => ∫ φ, partialAt (OneForm.cutoff n) i φ • F φ ∂μ) atTop (𝓝 0) := by
  obtain ⟨B, -, hB⟩ := OneForm.cutoffDerivativeBound (X := X)
  have hn := tendsto_integral_of_dominated_convergence (μ := μ) (fun φ => B i * ‖F φ‖)
    (F := fun n φ => partialAt (OneForm.cutoff n) i φ • F φ)
    (f := fun _ => 0)
    (fun n => (OneForm.smoothPartial (OneForm.cutoffSmooth n) i).continuous.aestronglyMeasurable.smul
      hF.aestronglyMeasurable)
    (hF.norm.const_mul _)
    (fun n => ae_of_all _ fun φ => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hB n φ i) (norm_nonneg _))
    (ae_of_all _ fun φ => by
      apply tendsto_const_nhds.congr'
      filter_upwards [OneForm.cutoffDerivativeEventuallyZero φ i] with _ hh
      rw [hh, zero_smul])
  simpa only [integral_zero] using hn

/-- Global integration by parts for a real smooth factor with the
factor and its weighted adjoint in the Gibbs `L²` space. -/
public theorem cubic_weighted_adjoint {H : (X → ℝ) → ℝ} (hH : ContDiff ℝ ∞ H)
    {f : (X → ℝ) → ℂ} {G : (X → ℝ) → X → ℂ}
    (hf : IsWeakGrad (gibbsLaw H) f G) (i : X) (v : (X → ℝ) → ℝ)
    (hv : ContDiff ℝ ∞ v) (hv₂ : MemLp (fun φ => (v φ : ℂ)) 2 (gibbsLaw H))
    (ha₂ : MemLp (fun φ => ((sitePartial i H φ * v φ - sitePartial i v φ : ℝ) : ℂ)) 2 (gibbsLaw H)) :
    (∫ φ, G φ i * (v φ : ℂ) ∂gibbsLaw H) =
      ∫ φ, f φ * ((sitePartial i H φ * v φ - sitePartial i v φ : ℝ) : ℂ) ∂gibbsLaw H := by
  let μ := gibbsLaw H
  let A (φ : X → ℝ) := G φ i * (v φ : ℂ)
  let B (φ : X → ℝ) := f φ * ((sitePartial i H φ * v φ - sitePartial i v φ : ℝ) : ℂ)
  let E (φ : X → ℝ) := f φ * (v φ : ℂ)
  have hAi : Integrable A μ := (hf.2.1 i).integrable_mul hv₂
  have hBi : Integrable B μ := hf.1.integrable_mul ha₂
  have hEi : Integrable E μ := hf.1.integrable_mul hv₂
  let AN n (φ : X → ℝ) := OneForm.cutoff n φ • A φ
  let BN n (φ : X → ℝ) := OneForm.cutoff n φ • B φ
  let EN n (φ : X → ℝ) := partialAt (OneForm.cutoff n) i φ • E φ
  have he (n : ℕ) : (∫ φ, AN n φ ∂μ) = (∫ φ, BN n φ ∂μ) - ∫ φ, EN n φ ∂μ := by
    let w (φ : X → ℝ) := OneForm.cutoff n φ * v φ
    have hw := (OneForm.cutoffSmooth n).mul hv
    have hp := cubic_weighted_adj_compact hH hf i w hw (OneForm.cutoffCompact n).mul_right
    have hder (φ : X → ℝ) : sitePartial i w φ =
        partialAt (OneForm.cutoff n) i φ * v φ + OneForm.cutoff n φ * sitePartial i v φ := by
      have hh := ((((OneForm.cutoffSmooth n).differentiable (by simp) φ).hasFDerivAt).mul
        ((hv.differentiable (by simp) φ).hasFDerivAt)).fderiv
      unfold sitePartial
      rw [show fderiv ℝ w φ = _ from hh]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, partialAt]
      ring
    have hl (φ : X → ℝ) : G φ i * (w φ : ℂ) = AN n φ := by
      simp only [AN, A, w, Complex.ofReal_mul, Complex.real_smul]
      ring
    have hr (φ : X → ℝ) : f φ * ((sitePartial i H φ * w φ - sitePartial i w φ : ℝ) : ℂ) =
        BN n φ - EN n φ := by
      simp only [hder, BN, EN, B, E, w, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add,
        Complex.real_smul]
      ring
    simp_rw [hl, hr] at hp
    obtain ⟨C, -, hCB⟩ := OneForm.cutoffDerivativeBound (X := X)
    have hBni : Integrable (BN n) μ := (hBi.norm.mono'
      ((OneForm.cutoffSmooth n).continuous.aestronglyMeasurable.smul hBi.aestronglyMeasurable)
      (ae_of_all _ fun φ => by
        change ‖OneForm.cutoff n φ • B φ‖ ≤ _
        rw [norm_smul, Real.norm_of_nonneg (OneForm.cutoffRange n φ).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (OneForm.cutoffRange n φ).2))
    have hEni : Integrable (EN n) μ := (hEi.norm.const_mul (C i)).mono'
      ((OneForm.smoothPartial (OneForm.cutoffSmooth n) i).continuous.aestronglyMeasurable.smul
        hEi.aestronglyMeasurable) (ae_of_all _ fun φ => by
          change ‖partialAt (OneForm.cutoff n) i φ • E φ‖ ≤ _
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hCB n φ i) (norm_nonneg _))
    exact hp.trans (integral_sub hBni hEni)
  have ht := (cubic_cutoff_dominated hBi).sub (cubic_cutoff_error_dominated hEi i)
  simp only [sub_zero] at ht
  exact tendsto_nhds_unique (cubic_cutoff_dominated hAi) (ht.congr fun n => (he n).symm)

end Phi44.Proofs
