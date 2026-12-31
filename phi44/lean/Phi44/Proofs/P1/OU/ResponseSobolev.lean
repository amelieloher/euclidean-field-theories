module

public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion

/-!
# Smooth representatives and the interior gain of one derivative

Two facts on the `L²` Sobolev scale of tempered distributions used for the
local elliptic regularity step in paper line 4954: a
square integrable function in every Sobolev space has a smooth representative,
and a distribution in `H^s` with Laplacian in `H^{s-1}` lies in `H^{s+1}`.
-/

public section

open MeasureTheory FourierTransform TemperedDistribution Laplacian LineDeriv
open scoped SchwartzMap ENNReal ContDiff RealInnerProductSpace

namespace Phi44.Proofs.OURegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem sobolev_besselTwo (f : 𝓢'(E, ℂ)) :
    besselPotential E ℂ 2 f = f - ((2 * Real.pi) ^ 2 : ℝ)⁻¹ • Δ f := by
  have h : (fun x : E => ((((1 + ‖x‖ ^ 2) ^ ((2 : ℝ) / 2) : ℝ)) : ℂ)) =
      ∑ i : Bool, (fun x : E => bif i then (1 : ℂ) else Complex.ofReal (‖x‖ ^ 2)) := by
    funext x
    simp
  have hpi : (2 * Real.pi) ^ 2 ≠ 0 := by positivity
  rw [besselPotential, h]
  have hs := fourierMultiplierCLM_sum (F := ℂ) (s := Finset.univ)
    (g := fun (i : Bool) (x : E) => bif i then (1 : ℂ) else Complex.ofReal (‖x‖ ^ 2))
    (fun i _ => by cases i <;> simp only [Bool.cond_true, Bool.cond_false] <;> fun_prop)
  have he : (∑ i : Bool, fun x : E => bif i then (1 : ℂ) else Complex.ofReal (‖x‖ ^ 2)) =
      fun x => ∑ i : Bool, (fun x : E => bif i then (1 : ℂ) else Complex.ofReal (‖x‖ ^ 2)) x := by
    funext x
    rw [Finset.sum_apply]
  rw [he, hs, laplacian_eq_fourierMultiplierCLM]
  simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, fourierMultiplierCLM_const, one_smul,
    add_apply, ContinuousLinearMap.id_apply, smul_smul]
  rw [mul_neg, inv_mul_cancel₀ hpi, neg_one_smul, sub_neg_eq_add]

/-- A distribution in `H^s` whose Laplacian is in `H^{s-1}` is in `H^{s+1}`. -/
theorem sobolev_gain {s : ℝ} {f : 𝓢'(E, ℂ)} (hf : MemSobolev s 2 f)
    (hL : MemSobolev (s - 1) 2 (Δ f)) : MemSobolev (s + 1) 2 f := by
  have h : MemSobolev (s - 1) 2 (besselPotential E ℂ 2 f) := by
    rw [sobolev_besselTwo]
    refine (hf.mono (by linarith)).sub ?_
    have h := hL.smul ((((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℝ) : ℂ)
    rwa [Complex.coe_smul] at h
  rw [memSobolev_besselPotential_iff] at h
  convert h using 1
  ring

private theorem sobolev_flip (v : E → ℂ) (hv : Integrable v) (ψ : 𝓢(E, ℂ)) :
    ∫ x, (𝓕⁻ ψ : 𝓢(E, ℂ)) x • v x = ∫ x, ψ x • (𝓕⁻ v) x := by
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume)
    (L := innerₗ E) Real.continuous_fourierChar continuous_inner ψ.integrable hv.comp_neg
  rw [← integral_neg_eq_self (μ := volume) (fun x => (𝓕⁻ ψ : 𝓢(E, ℂ)) x • v x)]
  have h₁ (x : E) : (𝓕⁻ ψ : 𝓢(E, ℂ)) (-x) = (𝓕 (ψ : E → ℂ)) x := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, neg_neg]
  simp only [h₁, Real.fourierInv_eq_fourier_comp_neg]
  have h₂ : (innerₗ E).flip = innerₗ E := by
    ext x y
    simp
  rw [h₂] at h
  exact h

/-- A square integrable function in all Sobolev spaces has a smooth
representative. -/
theorem sobolev_smooth (f : Lp ℂ 2 (volume : Measure E))
    (hf : ∀ n : ℕ, MemSobolev (n : ℝ) 2 (f : 𝓢'(E, ℂ))) :
    ∃ g : E → ℂ, ContDiff ℝ ∞ g ∧ f =ᵐ[volume] g := by
  have hfs (s : ℝ) : MemSobolev s 2 (f : 𝓢'(E, ℂ)) := by
    obtain ⟨n, hn⟩ := exists_nat_ge s
    exact (hf n).mono hn
  have hdim : ∃ s : ℝ, (Module.finrank ℝ E : ℝ) < 2 * s :=
    ⟨Module.finrank ℝ E + 1, by have : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _; linarith⟩
  obtain ⟨s, hs⟩ := hdim
  have hw (r : ℝ) : ∃ w : Lp ℂ 1 (volume : Measure E),
      𝓕 (besselPotential E ℂ r (f : 𝓢'(E, ℂ))) = (w : 𝓢'(E, ℂ)) :=
    MemSobolev.fourier_memL1 hs (memSobolev_besselPotential_iff.mpr (hfs (r + s)))
  obtain ⟨v, hv⟩ := hw 0
  rw [besselPotential_zero, ContinuousLinearMap.id_apply] at hv
  have hvI : Integrable v := memLp_one_iff_integrable.mp (Lp.memLp v)
  have hweight (r : ℝ) : Integrable (fun x : E => (((1 + ‖x‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) * v x) := by
    obtain ⟨w, hw⟩ := hw r
    have hwI : Integrable w := memLp_one_iff_integrable.mp (Lp.memLp w)
    let q := fun x : E => (((1 + ‖x‖ ^ 2) ^ (r / 2) : ℝ) : ℂ)
    have hq : q.HasTemperateGrowth := by fun_prop
    have hqc : Continuous q := hq.1.continuous
    have hqv : LocallyIntegrable (fun x => q x * v x) := by
      simpa only [smul_eq_mul] using hvI.locallyIntegrable.continuous_smul hqc
    refine hwI.congr (ae_eq_of_integral_contDiff_smul_eq hwI.locallyIntegrable hqv
      fun g hg hcg => ?_)
    let G : 𝓢(E, ℂ) := (hcg.comp_left Complex.ofReal_zero : HasCompactSupport fun x =>
      (g x : ℂ)).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
    have h := congrArg (fun T : 𝓢'(E, ℂ) => T G) hw
    simp only [fourier_besselPotential_eq_smulLeftCLM_fourier_apply, hv, smulLeftCLM_apply_apply,
      Lp.toTemperedDistribution_apply] at h
    refine Eq.trans ?_ (h.symm.trans ?_)
    · exact integral_congr_ae (Filter.Eventually.of_forall fun x => (Complex.coe_smul _ _).symm)
    · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      change SchwartzMap.smulLeftCLM ℂ q G x • v x = g x • (q x * v x)
      rw [SchwartzMap.smulLeftCLM_apply_apply hq]
      change (q x * (g x : ℂ)) * v x = (g x : ℂ) * (q x * v x)
      ring
  have hpow (n : ℕ) : Integrable (fun x : E => ‖x‖ ^ n * ‖v x‖) := by
    refine (hweight n).norm.mono'
      ((continuous_norm.pow n).aestronglyMeasurable.mul hvI.aestronglyMeasurable.norm)
      (Filter.Eventually.of_forall fun x => ?_)
    have h₀ : (0 : ℝ) ≤ 1 + ‖x‖ ^ 2 := by positivity
    rw [norm_mul, norm_pow, norm_norm, norm_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg h₀ _)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h₁ : ‖x‖ ^ n = (‖x‖ ^ 2) ^ ((n : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      congr 1
      push_cast
      ring
    rw [h₁]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  have hsm : ContDiff ℝ ∞ (𝓕⁻ (v : E → ℂ)) := by
    have h := Real.contDiff_fourier (N := ⊤) (f := (v : E → ℂ)) fun n _ => hpow n
    have he : 𝓕⁻ (v : E → ℂ) = fun x => 𝓕 (v : E → ℂ) (-x) :=
      funext fun x => Real.fourierInv_eq_fourier_neg _ _
    rw [he]
    exact h.comp contDiff_neg
  refine ⟨𝓕⁻ (v : E → ℂ), hsm, ?_⟩
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp f).locallyIntegrable (by norm_num))
    hsm.continuous.locallyIntegrable fun g hg hcg => ?_
  let G : 𝓢(E, ℂ) := (hcg.comp_left Complex.ofReal_zero : HasCompactSupport fun x =>
    (g x : ℂ)).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
  have h := congrArg (fun T : 𝓢'(E, ℂ) => T (𝓕⁻ G)) hv
  change (f : 𝓢'(E, ℂ)) (𝓕 (𝓕⁻ G)) = (v : 𝓢'(E, ℂ)) (𝓕⁻ G) at h
  rw [fourier_fourierInv_eq, Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply,
    sobolev_flip _ hvI] at h
  refine Eq.trans ?_ (h.trans ?_)
  · exact integral_congr_ae (Filter.Eventually.of_forall fun x => (Complex.coe_smul _ _).symm)
  · exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
      Complex.coe_smul (g x) ((𝓕⁻ (v : E → ℂ)) x))

end Phi44.Proofs.OURegularity
