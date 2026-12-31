module

public import Phi44Eps.Defs.S1112.CutoffFixedPoint
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Phi44Eps.Proofs.S10.Calculus.Signed
import Phi44Eps.Proofs.S1112.CutoffData.Cosines
import Phi44Eps.Proofs.S1112.CutoffData.Transforms
import Phi44Eps.Proofs.S1112.Free.Heat
import Phi44Eps.Proofs.S1112.Free.Increment

/-!
# Transforms of stars, pairs and traces

Paper `paper/phi44eps.tex`, lines 4286–4294 and 4537–4560. Independent displacements multiply the transforms, and the transform of a trace is an integral over the frequency of the line that is closed
(the second line of e.ampl.tr).
-/

public section

open Finset MeasureTheory
open scoped RealInnerProductSpace

namespace Phi44Eps.Proofs.SmallEps

theorem measureFourier_neg (μ : Measure Space) (q : Space) : measureFourier μ (-q) = measureFourier μ q := by simp only [measureFourier, inner_neg_left, Real.cos_neg]

private theorem integral_exp_eq (μ : Measure Space) [IsFiniteMeasure μ] (he : IsEvenMeasure μ) (q : Space) :
    ∫ x, Complex.exp ((⟪q, x⟫ : ℂ) * Complex.I) ∂μ = (measureFourier μ q : ℂ) := by
  have hi : Integrable (fun x : Space => Complex.exp ((⟪q, x⟫ : ℂ) * Complex.I)) μ := .of_bound (by fun_prop) 1 (.of_forall fun x => (Complex.norm_exp_ofReal_mul_I _).le)
  have hs := CutoffData.integral_sin_eq_zero (μ := μ) he (innerSL ℝ q)
  simp only [innerSL_apply_apply] at hs
  apply Complex.ext
  · have hh := integral_re hi
    simp only [RCLike.re_to_complex, Complex.exp_ofReal_mul_I_re] at hh
    rw [← hh, Complex.ofReal_re, measureFourier]
  · have hh := integral_im hi
    simp only [RCLike.im_to_complex, Complex.exp_ofReal_mul_I_im] at hh
    rw [← hh, Complex.ofReal_im, hs]

/-- Independent points. -/
theorem integral_cos_pi {m : ℕ} (ν : Fin m → Measure Space) [∀ i, IsFiniteMeasure (ν i)] (he : ∀ i, IsEvenMeasure (ν i)) (q : Fin m → Space) :
    ∫ z, Real.cos (∑ i, ⟪q i, z i⟫) ∂Measure.pi ν = ∏ i, measureFourier (ν i) (q i) := by
  have hc : Continuous fun z : Fin m → Space => ∑ i, ⟪q i, z i⟫ := by fun_prop
  have hi : Integrable (fun z : Fin m → Space => Complex.exp (((∑ i, ⟪q i, z i⟫ : ℝ) : ℂ) * Complex.I)) (Measure.pi ν) :=
    .of_bound (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hc).mul continuous_const)).aestronglyMeasurable 1 (.of_forall fun z => (Complex.norm_exp_ofReal_mul_I _).le)
  have h : ∫ z, Complex.exp (((∑ i, ⟪q i, z i⟫ : ℝ) : ℂ) * Complex.I) ∂Measure.pi ν = ∏ i, (measureFourier (ν i) (q i) : ℂ) := by
    simp only [Complex.ofReal_sum, sum_mul, Complex.exp_sum]
    rw [integral_fintype_prod_eq_prod fun i (x : Space) => Complex.exp ((⟪q i, x⟫ : ℂ) * Complex.I)]
    exact prod_congr rfl fun i _ => integral_exp_eq _ (he i) (q i)
  have h1 := congrArg Complex.re h
  have h2 := integral_re hi
  simp only [RCLike.re_to_complex, Complex.exp_ofReal_mul_I_re] at h2
  rwa [← h2, ← Complex.ofReal_prod, Complex.ofReal_re] at h1

private theorem phase_pin {m : ℕ} [NeZero m] (q z : Fin m → Space) (hq : ∑ i, q i = 0) : ∑ i, ⟪q i, pinConfig z i⟫ = ∑ i, ⟪q i, z i⟫ := by
  simp only [pinConfig, inner_sub_right, sum_sub_distrib, ← sum_inner, hq, inner_zero_left, sub_zero]

/-- The transform of a star. -/
theorem configFourier_star {m : ℕ} [NeZero m] (ν : Fin m → Measure Space) [∀ i, IsFiniteMeasure (ν i)] (he : ∀ i, IsEvenMeasure (ν i)) (q : Fin m → Space) (hq : ∑ i, q i = 0) :
    configFourier (starConfig ν) q = ∏ i, measureFourier (ν i) (q i) := by
  rw [configFourier, starConfig, integral_map (by unfold pinConfig; fun_prop) (Continuous.aestronglyMeasurable (by fun_prop))]
  simp_rw [phase_pin q _ hq]
  exact integral_cos_pi ν he q

/-- The transform of two joined vertices. -/
theorem configFourier_pair {m : ℕ} [NeZero m] (P : Measure Space) [IsFiniteMeasure P] (he : IsEvenMeasure P) (B : Finset (Fin m)) (q : Fin m → Space) (hq : ∑ i, q i = 0) :
    configFourier (pairConfig P B) q = (∏ i, measureFourier P (q i)) * measureFourier P (∑ i ∈ B, q i) := by
  have hB : ∑ i ∈ Bᶜ, q i = -∑ i ∈ B, q i := by
    rw [← sum_add_sum_compl B] at hq
    exact eq_neg_of_add_eq_zero_right hq
  have h1 (i : Fin m) : Continuous fun p : (Fin m → Space) × Space => p.1 i + if i ∈ B then 0 else p.2 := by split_ifs <;> fun_prop
  have hT : Continuous fun p : (Fin m → Space) × Space => (pinConfig fun i => p.1 i + if i ∈ B then 0 else p.2 : Fin m → Space) := continuous_pi fun i => (h1 i).sub (h1 0)
  rw [configFourier, pairConfig, integral_map hT.measurable.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  have h2 (p : (Fin m → Space) × Space) : ∑ i, ⟪q i, pinConfig (fun i => p.1 i + if i ∈ B then 0 else p.2) i⟫ = ∑ i, ⟪q i, p.1 i⟫ + ⟪-∑ i ∈ B, q i, p.2⟫ := by
    rw [phase_pin q _ hq, ← hB]
    simp only [inner_add_right, sum_add_distrib]
    congr 1
    rw [sum_inner, ← sum_add_sum_compl B, sum_eq_zero fun i hi => by simp [hi], zero_add]
    exact sum_congr rfl fun i hi => by simp [mem_compl.1 hi]
  simp only [h2]
  rw [integral_prod _ (.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (.of_forall fun _ => Real.abs_cos_le_one _))]
  have h3 (a : ℝ) := CutoffData.integral_cos_add (μ := P) he (innerSL ℝ (-∑ i ∈ B, q i)) a
  simp only [innerSL_apply_apply] at h3
  simp only [h3]
  rw [integral_mul_const, integral_cos_pi (fun _ => P) fun _ => he]
  congr 1
  exact measureFourier_neg P _

/-- The frequencies `(q,k,-k)`. -/
@[expose] def closeLine {m : ℕ} (q : Fin m → Space) (k : Space) : Fin (m + 2) → Space := Fin.append q ![k, -k]

theorem sum_closeLine {m : ℕ} (q : Fin m → Space) (k : Space) : ∑ i, closeLine q k i = ∑ i, q i := by simp [closeLine, Fin.sum_univ_add]

theorem continuous_closeLine {m : ℕ} (q : Fin m → Space) : Continuous (closeLine q) := by
  refine continuous_pi fun i => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [closeLine, Fin.append_left]; fun_prop
  · simp only [closeLine, Fin.append_right]; fin_cases i <;> simp <;> fun_prop

theorem integrable_cutDensityFourier (ε : ℝ) {r : ℝ} (hr : 0 < r) : Integrable (cutDensityFourier ε r) :=
  (FreeField.integrable_gauss (b := r ^ 2) (by positivity)).const_mul (alphaExp ε * cutMass ε r)

theorem cutDensityFourier_neg (ε r : ℝ) (q : Space) : cutDensityFourier ε r (-q) = cutDensityFourier ε r q := by simp only [cutDensityFourier, norm_neg]

private theorem cutDensity_mul_cos (ε : ℝ) {r : ℝ} (hr : 0 < r) (a : ℝ) (w : Space) :
    cutDensity ε r w * Real.cos a = (2 * Real.pi)⁻¹ ^ 3 * ∫ k : Space, cutDensityFourier ε r k * Real.cos (a + ⟪k, w⟫) := by
  have hi := integrable_cutDensityFourier ε hr
  have h1 : Integrable fun k : Space => cutDensityFourier ε r k * Real.cos ⟪k, w⟫ := hi.mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun _ => Real.abs_cos_le_one _)
  have h2 : Integrable fun k : Space => cutDensityFourier ε r k * Real.sin ⟪k, w⟫ := hi.mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun _ => Real.abs_sin_le_one _)
  have h3 : ∫ k : Space, cutDensityFourier ε r k * Real.sin ⟪k, w⟫ = 0 := by
    have h := integral_neg_eq_self (fun k : Space => cutDensityFourier ε r k * Real.sin ⟪k, w⟫) volume
    simp only [cutDensityFourier_neg, inner_neg_left, Real.sin_neg, mul_neg, integral_neg] at h
    linarith
  have h4 (k : Space) : cutDensityFourier ε r k * Real.cos (a + ⟪k, w⟫) = Real.cos a * (cutDensityFourier ε r k * Real.cos ⟪k, w⟫) - Real.sin a * (cutDensityFourier ε r k * Real.sin ⟪k, w⟫) := by
    rw [Real.cos_add]; ring
  simp only [h4]
  rw [integral_sub (h1.const_mul _) (h2.const_mul _), integral_const_mul, integral_const_mul, h3, FreeField.cutDensity_eq ε hr]
  ring

/-- The second line of e.ampl.tr. -/
theorem configFourier_trace {ε r : ℝ} (hd : 0 ≤ alphaExp ε * cutMass ε r) (hr : 0 < r) {m : ℕ} (μ : Measure (Fin (m + 2) → Space)) [IsFiniteMeasure μ] (q : Fin m → Space) :
    configFourier (configTrace (cutDensity ε r) μ) q = (2 * Real.pi)⁻¹ ^ 3 * ∫ k : Space, cutDensityFourier ε r k * configFourier μ (closeLine q k) := by
  have hk : Continuous (cutDensity ε r) := continuous_const.mul (CutoffData.continuous_heatKernel r)
  have hs (k : Space) (z : Fin (m + 2) → Space) :
      ∑ i, ⟪closeLine q k i, z i⟫ = ∑ i, ⟪q i, z (Fin.castAdd 2 i)⟫ + ⟪k, z (Fin.natAdd m 0) - z (Fin.natAdd m 1)⟫ := by
    rw [inner_sub_right]
    simp [closeLine, Fin.sum_univ_add, sub_eq_add_neg]
  rw [configFourier, CutoffData.integral_configTrace hk (fun x => mul_nonneg hd (spaceHeatKernel_nonneg r x)) _ (by fun_prop)]
  simp only [cutDensity_mul_cos ε hr]
  rw [integral_const_mul, integral_integral_swap]
  · simp only [integral_const_mul, configFourier, hs]
  · exact ((integrable_cutDensityFourier ε hr).comp_snd μ).mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun _ => Real.abs_cos_le_one _)

theorem measureFourier_pairTrace {ε r : ℝ} (hd : 0 ≤ alphaExp ε * cutMass ε r) (hr : 0 < r) (μ : Measure (Fin 4 → Space)) [IsFiniteMeasure μ] (q : Space) :
    measureFourier (pairTrace ε r μ) q = (2 * Real.pi)⁻¹ ^ 3 * ∫ k : Space, cutDensityFourier ε r k * configFourier μ (closeLine ![q, -q] k) := by
  rw [CutoffData.measureFourier_pairTrace, configFourier_trace hd hr (m := 2)]

theorem signedConfigFourier_diff {m : ℕ} (μ ν : Measure (Fin m → Space)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (q : Fin m → Space) :
    signedConfigFourier (signedDiff μ ν) q = configFourier μ q - configFourier ν q := by
  have hc (ρ : Measure (Fin m → Space)) [IsFiniteMeasure ρ] : Integrable (fun z => Real.cos (∑ i, ⟪q i, z i⟫)) ρ :=
    .of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (.of_forall fun _ => Real.abs_cos_le_one _)
  exact KernelNorm.integral_signedDiff _ _ (hc _) (hc _)

theorem abs_configFourier_le {m : ℕ} (μ : Measure (Fin m → Space)) [IsFiniteMeasure μ] (q : Fin m → Space) : |configFourier μ q| ≤ μ.real Set.univ := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun z => Real.cos (∑ i, ⟪q i, z i⟫)) (C := 1) (.of_forall fun _ => Real.abs_cos_le_one _)
  rwa [one_mul] at h

theorem continuous_configFourier {m : ℕ} (μ : Measure (Fin m → Space)) [IsFiniteMeasure μ] : Continuous (configFourier μ) :=
  continuous_of_dominated (bound := fun _ => 1) (fun q => Continuous.aestronglyMeasurable (by fun_prop)) (fun q => .of_forall fun z => Real.abs_cos_le_one _) (integrable_const _)
    (.of_forall fun z => by fun_prop)

theorem abs_measureFourier_le (μ : Measure Space) [IsFiniteMeasure μ] (q : Space) : |measureFourier μ q| ≤ μ.real Set.univ := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun z => Real.cos ⟪q, z⟫) (C := 1) (.of_forall fun _ => Real.abs_cos_le_one _)
  rwa [one_mul] at h

theorem continuous_measureFourier (μ : Measure Space) [IsFiniteMeasure μ] : Continuous (measureFourier μ) :=
  continuous_of_dominated (bound := fun _ => 1) (fun q => Continuous.aestronglyMeasurable (by fun_prop)) (fun q => .of_forall fun z => Real.abs_cos_le_one _) (integrable_const _)
    (.of_forall fun z => by fun_prop)

end Phi44Eps.Proofs.SmallEps
