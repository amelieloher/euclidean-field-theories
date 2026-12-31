module

public import Phi44.Defs.S12.WeakCalculus
public import Phi44.Defs.S8b.Waves
import Phi44.Proofs.S12.OneForm.Smooth
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Weak gradients of smooth functions and equivalent representatives

The smooth clipping argument and the zero wave use the weak form
of ordinary differentiation. The strictly positive Gibbs density also
allows changes of representatives in distributional tests.
-/

open Filter MeasureTheory
open scoped ContDiff

namespace Phi44.Proofs.TwoGrad

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure (ι → ℝ)}

private theorem real_partial_cast {f : (ι → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (i : ι) (φ : ι → ℝ) :
    partialAt (fun z => (f z : ℂ)) i φ = ((partialAt f i φ : ℝ) : ℂ) :=
  congrArg (fun D : (ι → ℝ) →L[ℝ] ℂ => D (Pi.single i 1))
    (Complex.ofRealCLM.hasFDerivAt.comp φ (hf φ).hasFDerivAt).fderiv

/-- Smooth functions with square-integrable value and gradient are in
the weak form domain. Only the test needs compact support. -/
public theorem weakGrad_of_smooth {f : (ι → ℝ) → ℂ}
    (hs : ContDiff ℝ ∞ f) (hf : MemLp f 2 μ)
    (hG : ∀ i, MemLp (fun φ => partialAt f i φ) 2 μ) :
    IsWeakGrad μ f (classicalGrad f) := by
  refine ⟨hf, hG, ?_⟩
  intro ψ hψ hψc i
  let ψ' (z : ι → ℝ) := (ψ z : ℂ)
  have hψ' : ContDiff ℝ ∞ ψ' := Complex.ofRealCLM.contDiff.comp hψ
  have hcψ' : HasCompactSupport ψ' := hψc.comp_left Complex.ofReal_zero
  have hi : Integrable (fun z => partialAt f i z * ψ' z) volume :=
    ((OneForm.smoothPartial hs i).continuous.mul hψ'.continuous).integrable_of_hasCompactSupport hcψ'.mul_left
  have hi' : Integrable (fun z => f z * partialAt ψ' i z) volume :=
    (hs.continuous.mul (OneForm.smoothPartial hψ' i).continuous).integrable_of_hasCompactSupport
      (OneForm.compactPartial hcψ' i).mul_left
  have hi₀ : Integrable (fun z => f z * ψ' z) volume :=
    (hs.continuous.mul hψ'.continuous).integrable_of_hasCompactSupport hcψ'.mul_left
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi hi' hi₀
    (fun z _ => hs.differentiable (by simp) z)
    (fun z _ => hψ'.differentiable (by simp) z)
  have hcast (φ : ι → ℝ) : partialAt ψ' i φ = ((partialAt ψ i φ : ℝ) : ℂ) :=
    real_partial_cast (hψ.differentiable (by simp)) i φ
  simp_rw [hcast] at hi'
  refine ⟨hi', hi, ?_⟩
  change (∫ z, f z * partialAt ψ' i z) = -(∫ z, partialAt f i z * ψ' z) at he
  change (∫ z, f z * ((partialAt ψ i z : ℝ) : ℂ)) =
    -(∫ z, partialAt f i z * ψ' z)
  simpa only [hcast] using he

/-- A differentiable function with bounded partials has the
classical partials as its weak gradient whenever its value is
square integrable. This applies to the bounded lifted tests. -/
public theorem weakGrad_of_bounded_partials [IsFiniteMeasure μ]
    {f : (ι → ℝ) → ℂ} (hd : Differentiable ℝ f) (hf : MemLp f 2 μ)
    (hB : ∀ i, ∃ B, ∀ φ, ‖partialAt f i φ‖ ≤ B) :
    IsWeakGrad μ f (classicalGrad f) := by
  have hm (i : ι) : Measurable (fun φ => partialAt f i φ) := measurable_fderiv_apply_const ℝ f (Pi.single i 1)
  have hLp (i : ι) : MemLp (fun φ => partialAt f i φ) 2 μ := by
    obtain ⟨B,hB⟩ := hB i
    exact (memLp_top_of_bound (hm i).aestronglyMeasurable B (ae_of_all _ hB)).mono_exponent (by simp)
  refine ⟨hf, hLp, ?_⟩
  intro ψ hs hc i
  let ψ' (z : ι → ℝ) := (ψ z : ℂ)
  have hψ' : ContDiff ℝ ∞ ψ' := Complex.ofRealCLM.contDiff.comp hs
  have hcψ' : HasCompactSupport ψ' := hc.comp_left Complex.ofReal_zero
  have hψ'i : Integrable ψ' volume := hψ'.continuous.integrable_of_hasCompactSupport hcψ'
  have hu : Integrable (fun z => partialAt f i z * ψ' z) volume := by
    obtain ⟨B,hB⟩ := hB i
    exact (hψ'i.norm.const_mul B).mono' ((hm i).aestronglyMeasurable.mul hψ'i.aestronglyMeasurable)
      (ae_of_all _ fun z => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hB z) (norm_nonneg _))
  have hi : Integrable (fun z => f z * partialAt ψ' i z) volume :=
    (hd.continuous.mul (OneForm.smoothPartial hψ' i).continuous).integrable_of_hasCompactSupport
      (OneForm.compactPartial hcψ' i).mul_left
  have hI : Integrable (fun z => f z * ψ' z) volume :=
    (hd.continuous.mul hψ'.continuous).integrable_of_hasCompactSupport hcψ'.mul_left
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hu hi hI
    (fun z _ => hd z) (fun z _ => hψ'.differentiable (by simp) z)
  have hcast (φ : ι → ℝ) : partialAt ψ' i φ = ((partialAt ψ i φ : ℝ) : ℂ) :=
    real_partial_cast (hs.differentiable (by simp)) i φ
  simp_rw [hcast] at hi
  refine ⟨hi, hu, ?_⟩
  change (∫ z, f z * partialAt ψ' i z) = -(∫ z, partialAt f i z * ψ' z) at he
  change (∫ z, f z * ((partialAt ψ i z : ℝ) : ℂ)) = -(∫ z, partialAt f i z * ψ' z)
  simpa only [hcast] using he

/-- Under a law equivalent to volume, the weak-gradient relation is
independent of its almost-everywhere representatives. -/
public theorem weakGrad_congr_ae (hμ : (volume : Measure (ι → ℝ)) ≪ μ)
    {f f' : (ι → ℝ) → ℂ} {G G' : (ι → ℝ) → ι → ℂ} (h : IsWeakGrad μ f G)
    (hf : f =ᵐ[μ] f') (hG : ∀ i, (fun φ => G φ i) =ᵐ[μ] fun φ => G' φ i) :
    IsWeakGrad μ f' G' := by
  refine ⟨h.1.ae_eq hf, fun i => (h.2.1 i).ae_eq (hG i), ?_⟩
  intro ψ hs hc i
  obtain ⟨hi, hj, he⟩ := h.2.2 ψ hs hc i
  have hfv : f =ᵐ[(volume : Measure (ι → ℝ))] f' := hμ.ae_le hf
  have hGv : (fun φ => G φ i) =ᵐ[(volume : Measure (ι → ℝ))] fun φ => G' φ i := hμ.ae_le (hG i)
  have ei := hfv.mono fun φ hφ =>
    congrArg (fun a : ℂ => a * ((partialAt ψ i φ : ℝ) : ℂ)) hφ
  have ej := hGv.mono fun φ hφ => congrArg (fun a : ℂ => a * (ψ φ : ℂ)) hφ
  refine ⟨hi.congr ei, hj.congr ej, ?_⟩
  rw [← integral_congr_ae ei, ← integral_congr_ae ej]
  exact he

omit [Fintype ι] [DecidableEq ι] in
/-- The zero-momentum wave coefficients are real and constant. -/
public theorem waveCoeff_zero_eq {L : ℕ} [NeZero L] (x : TorusSite L) :
    waveCoeff 0 x = ((L : ℂ) ^ 2)⁻¹ := by
  simp [waveCoeff, wavePhase]

/-- The wave itself is in the spin form domain when (S4) gives its
square integrability. This proof works at any momentum. -/
public theorem weakGrad_wave {L : ℕ} [NeZero L] {μ : Measure (TorusField L)}
    [IsFiniteMeasure μ] (p : TorusSite L) (hLp : MemLp (wave p) 2 μ) :
    IsWeakGrad μ (wave p) (fun _ x => waveCoeff p x) := by
  let coord (x : TorusSite L) : TorusField L →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj x)
  let A : TorusField L →L[ℝ] ℂ := ∑ x, waveCoeff p x • coord x
  have hA : (A : TorusField L → ℂ) = wave p := by
    funext φ
    simp [A, coord, wave]
  have hS : ContDiff ℝ ∞ (wave p) := hA ▸ A.contDiff
  have hE : classicalGrad (wave p) = (fun _ x => waveCoeff p x) := by
    funext φ x
    rw [← hA]
    unfold classicalGrad partialAt
    rw [A.fderiv]
    simp [A, coord, Pi.single_apply, apply_ite Complex.ofReal]
  rw [← hE]
  apply weakGrad_of_smooth hS hLp
  intro i
  change MemLp (fun φ => classicalGrad (wave p) φ i) 2 μ
  rw [hE]
  exact memLp_const _

end Phi44.Proofs.TwoGrad
