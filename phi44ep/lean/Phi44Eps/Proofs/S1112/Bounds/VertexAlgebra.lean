module

public import Phi44Eps.Statements.S1112.CutoffFacts
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Phi44Eps.Proofs.S10.Calculus.Signed

/-!
# Traces and the transform of a star

Paper lines 4286–4294 and 4456–4466. The four independent displacements
of a star multiply the Fourier transforms when the frequencies sum to zero.
-/

open MeasureTheory Set Finset
open scoped ENNReal RealInnerProductSpace

namespace Phi44Eps.Proofs.Bounds

public theorem continuous_config_phase {m : ℕ} (q : Fin m → Space) :
    Continuous (fun z : Fin m → Space => ∑ i, ⟪q i, z i⟫) := by fun_prop

public theorem config_phase_pin {m : ℕ} [NeZero m] (q z : Fin m → Space) (hq : ∑ i, q i = 0) :
    ∑ i, ⟪q i, pinConfig z i⟫ = ∑ i, ⟪q i, z i⟫ := by
  simp only [pinConfig, inner_sub_right, sum_sub_distrib, ← sum_inner, hq, inner_zero_left, sub_zero]

private theorem integral_complex_cosine_eq (μ : Measure Space) [IsFiniteMeasure μ] (he : IsEvenMeasure μ) (q : Space) :
    (∫ x, Complex.exp ((⟪q, x⟫ : ℂ) * Complex.I) ∂μ) = (measureFourier μ q : ℂ) := by
  have hi : Integrable (fun x : Space => Complex.exp ((⟪q, x⟫ : ℂ) * Complex.I)) μ :=
    .of_bound (by fun_prop) 1 (.of_forall fun x => (Complex.norm_exp_ofReal_mul_I _).le)
  have hs : ∫ x, Real.sin ⟪q, x⟫ ∂μ = 0 := by
    have hh : ∫ x, Real.sin ⟪q, x⟫ ∂μ.map (fun x => -x) = ∫ x, Real.sin ⟪q, -x⟫ ∂μ :=
      integral_map (by fun_prop) (by fun_prop)
    rw [show μ.map (fun x => -x) = μ from he] at hh
    simp only [inner_neg_right, Real.sin_neg, integral_neg] at hh
    linarith
  apply Complex.ext
  · have hh := integral_re hi
    simp only [RCLike.re_to_complex, Complex.exp_ofReal_mul_I_re] at hh
    rw [← hh, Complex.ofReal_re, measureFourier]
  · have hh := integral_im hi
    simp only [RCLike.im_to_complex, Complex.exp_ofReal_mul_I_im] at hh
    rw [← hh, Complex.ofReal_im, hs]

public theorem star_fourier {m : ℕ} [NeZero m] (ν : Fin m → Measure Space) [∀ i, IsFiniteMeasure (ν i)]
    (he : ∀ i, IsEvenMeasure (ν i)) (q : Fin m → Space) (hq : ∑ i, q i = 0) :
    configFourier (starConfig ν) q = ∏ i, measureFourier (ν i) (q i) := by
  have hc : Continuous (fun z : Fin m → Space => Real.cos (∑ i, ⟪q i, z i⟫)) := Real.continuous_cos.comp (continuous_config_phase q)
  rw [configFourier, starConfig, integral_map (by unfold pinConfig; fun_prop) hc.aestronglyMeasurable]
  simp_rw [config_phase_pin q _ hq]
  have hi : Integrable (fun z : Fin m → Space => Complex.exp (((∑ i, ⟪q i, z i⟫ : ℝ) : ℂ) * Complex.I)) (Measure.pi ν) :=
    .of_bound ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_config_phase q)).mul continuous_const)).aestronglyMeasurable) 1 (.of_forall fun z => (Complex.norm_exp_ofReal_mul_I _).le)
  have h : (∫ z, Complex.exp (((∑ i, ⟪q i, z i⟫ : ℝ) : ℂ) * Complex.I) ∂Measure.pi ν) =
      ∏ i, (measureFourier (ν i) (q i) : ℂ) := by
    simp only [Complex.ofReal_sum, sum_mul, Complex.exp_sum]
    rw [integral_fintype_prod_eq_prod (fun i (x : Space) => Complex.exp ((⟪q i, x⟫ : ℂ) * Complex.I))]
    exact prod_congr rfl fun i _ => integral_complex_cosine_eq _ (he i) (q i)
  have hh := congrArg Complex.re h
  have hh' := integral_re hi
  simp only [RCLike.re_to_complex, Complex.exp_ofReal_mul_I_re] at hh'
  rw [← hh', ← Complex.ofReal_prod, Complex.ofReal_re] at hh
  exact hh

public theorem configTrace_bound {m : ℕ} (k : Space → ℝ) {K : ℝ} (_hk : Measurable k) (hb : ∀ x, k x ≤ K)
    (μ : Measure (Fin (m + 2) → Space)) :
    configTrace k μ ≤ ENNReal.ofReal K • μ.map (fun z i => z (Fin.castAdd 2 i)) := by
  unfold configTrace
  have hm : Measurable (fun (z : Fin (m + 2) → Space) (i : Fin m) => z (Fin.castAdd 2 i)) := by fun_prop
  rw [← Measure.map_smul _ hm.aemeasurable, ← withDensity_const]
  exact Measure.map_mono (withDensity_mono (.of_forall fun _ => ENNReal.ofReal_le_ofReal (hb _))) hm

public theorem finite_configTrace {m : ℕ} (k : Space → ℝ) {K : ℝ} (hk : Measurable k) (hb : ∀ x, k x ≤ K)
    (μ : Measure (Fin (m + 2) → Space)) [IsFiniteMeasure μ] : IsFiniteMeasure (configTrace k μ) := by
  have h := configTrace_bound k hk hb μ
  exact ⟨(h univ).trans_lt (by rw [Measure.smul_apply, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))⟩

private theorem configTrace_even {m : ℕ} {k : Space → ℝ} (hk : Measurable k) (he : ∀ x, k (-x) = k x)
    {μ : Measure (Fin (m + 2) → Space)} (hμ : IsEvenMeasure μ) : IsEvenMeasure (configTrace k μ) := by
  apply Measure.ext_of_lintegral _ fun f hf => ?_
  have hm : Measurable (fun (z : Fin (m + 2) → Space) (i : Fin m) => z (Fin.castAdd 2 i)) := by fun_prop
  have hkd : Measurable (fun z : Fin (m + 2) → Space => ENNReal.ofReal (k (z (Fin.natAdd m 0) - z (Fin.natAdd m 1)))) := (hk.comp (by fun_prop)).ennreal_ofReal
  have hfn : Measurable (fun z : Fin m → Space => f (-z)) := hf.comp measurable_neg
  have h1 : Measurable (fun z : Fin (m + 2) → Space => f (-(fun i => z (Fin.castAdd 2 i)))) := hfn.comp hm
  have h2 : Measurable (fun z : Fin (m + 2) → Space => f (fun i => z (Fin.castAdd 2 i))) := hf.comp hm
  rw [lintegral_map hf measurable_neg, configTrace, lintegral_map hfn hm, lintegral_map hf hm,
    lintegral_withDensity_eq_lintegral_mul _ hkd h1, lintegral_withDensity_eq_lintegral_mul _ hkd h2]
  conv_rhs => rw [← show μ.map (fun z => -z) = μ from hμ]
  rw [lintegral_map (hkd.mul h2) measurable_neg]
  congr 1
  funext z
  simp only [Pi.mul_apply, Pi.neg_apply]
  rw [show -z (Fin.natAdd m 0) - -z (Fin.natAdd m 1) = -(z (Fin.natAdd m 0) - z (Fin.natAdd m 1)) by abel, he]
  rfl

public theorem pairTrace_even {ε r : ℝ} {μ : Measure (Fin 4 → Space)} (hμ : IsEvenMeasure μ) : IsEvenMeasure (pairTrace ε r μ) := by
  have hk : Measurable (cutDensity ε r) := by unfold cutDensity spaceHeatKernel; fun_prop
  have he (x : Space) : cutDensity ε r (-x) = cutDensity ε r x := by simp [cutDensity, spaceHeatKernel]
  have H := configTrace_even (m := 2) hk he hμ
  let ν := configTrace (cutDensity ε r) (m := 2) μ
  let f : (Fin 2 → Space) → Space := fun z => z 0 - z 1
  change (ν.map f).map (fun x => -x) = ν.map f
  rw [Measure.map_map measurable_neg (by fun_prop : Measurable f)]
  have hh : (fun x : Space => -x) ∘ f = f ∘ (fun z : Fin 2 → Space => -z) := by
    funext z; simp [f]; abel
  rw [hh, ← Measure.map_map (by fun_prop : Measurable f) measurable_neg, show ν.map (fun z => -z) = ν from H]

public theorem signed_config_diff_fourier {m : ℕ} (μ ν : Measure (Fin m → Space)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (q : Fin m → Space) :
    signedConfigFourier (signedDiff μ ν) q = configFourier μ q - configFourier ν q := by
  have hc (ρ : Measure (Fin m → Space)) [IsFiniteMeasure ρ] : Integrable (fun z => Real.cos (∑ i, ⟪q i, z i⟫)) ρ :=
    .of_bound ((Real.continuous_cos.comp (continuous_config_phase q)).aestronglyMeasurable) 1 (.of_forall fun _ => Real.abs_cos_le_one _)
  exact KernelNorm.integral_signedDiff _ _ (hc _) (hc _)

public theorem config_fourier_smul {m : ℕ} (μ : Measure (Fin m → Space)) {c : ℝ} (hc : 0 ≤ c) (q : Fin m → Space) :
    configFourier (ENNReal.ofReal c • μ) q = c * configFourier μ q := by
  rw [configFourier, integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul]
  rfl

public theorem config_fourier_add {m : ℕ} (μ ν : Measure (Fin m → Space)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (q : Fin m → Space) :
    configFourier (μ + ν) q = configFourier μ q + configFourier ν q := by
  have hc (ρ : Measure (Fin m → Space)) [IsFiniteMeasure ρ] : Integrable (fun z => Real.cos (∑ i, ⟪q i, z i⟫)) ρ :=
    .of_bound ((Real.continuous_cos.comp (continuous_config_phase q)).aestronglyMeasurable) 1 (.of_forall fun _ => Real.abs_cos_le_one _)
  exact integral_add_measure (hc _) (hc _)

public theorem config_fourier_sum {m : ℕ} {ι : Type*} (s : Finset ι) (μ : ι → Measure (Fin m → Space))
    [∀ i, IsFiniteMeasure (μ i)] (q : Fin m → Space) :
    configFourier (∑ i ∈ s, μ i) q = ∑ i ∈ s, configFourier (μ i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [configFourier]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, config_fourier_add, ih]

public theorem cutDensity_upper {ε r : ℝ} (ha : 0 ≤ alphaExp ε * cutMass ε r) (x : Space) :
    cutDensity ε r x ≤ cutDensity ε r 0 := by
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) ha
  rw [Real.exp_le_exp, norm_zero]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero, Left.neg_nonpos_iff]
  positivity

end Phi44Eps.Proofs.Bounds
