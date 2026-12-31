module

public import KPZ.Proofs.Sec07.Covariance.Lattice
import KPZ.Proofs.Sec07.Covariance.Spectrum
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Uniform spatial decay and variation of the differentiated covariance spectrum. -/

noncomputable section

open MeasureTheory Set Metric
open scoped SchwartzMap InnerProductSpace

namespace KPZ.Covariance

@[expose] public def heatRate (k : Plane) : ℝ := ‖k‖ ^ 2 / 2

@[expose] public def planarWeight (ψ : MatrixBump) (k : Plane) : ℝ :=
  k 0 ^ 2 * ‖k‖ ^ 2 * cosineTransform ψ.val k ^ 4

@[expose] public def spectralWeight (η : Mollifier) (ψ : MatrixBump) (d : ℝ) (k : Plane) : ℝ :=
  planarWeight ψ k * cosineTransform η (d • k) ^ 6

@[expose] public def planarJet (ψ : MatrixBump) (j : ℕ) (s : ℝ) (k : Plane) : ℝ :=
  planarWeight ψ k * (-heatRate k) ^ j * Real.exp (-heatRate k * s)

public theorem heatRate_nonneg (k : Plane) : 0 ≤ heatRate k := by unfold heatRate; positivity

public theorem heatRate_continuous : Continuous heatRate := by unfold heatRate; fun_prop

public theorem spectralWeight_nonneg (η : Mollifier) (ψ : MatrixBump) (d : ℝ) (k : Plane) :
    0 ≤ spectralWeight η ψ d k := by
  unfold spectralWeight planarWeight
  positivity

public theorem spectrum_eq (η : Mollifier) (ψ : MatrixBump) (d s : ℝ) (k : Plane) :
    directionalSpectrum η ψ d s k = spectralWeight η ψ d k * Real.exp (-heatRate k * s) := by
  unfold directionalSpectrum spectralWeight planarWeight heatRate
  ring_nf

public theorem spectralWeight_zero (η : Mollifier) (ψ : MatrixBump) (k : Plane) :
    spectralWeight η ψ 0 k = planarWeight ψ k := by
  rw [spectralWeight, zero_smul, cosineTransform_zero, one_pow, mul_one]

private theorem temperateFactor (ψ : MatrixBump) (j : ℕ) :
    (fun k : Plane => k 0 ^ 2 * ‖k‖ ^ 2 * cosineSchwartz ψ.val k ^ 3 *
      (-heatRate k) ^ j).HasTemperateGrowth := by
  have h0 : (fun k : Plane => k 0).HasTemperateGrowth :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) (0 : Fin 2) : Plane →L[ℝ] ℝ).hasTemperateGrowth
  have hq : (fun k : Plane => -heatRate k).HasTemperateGrowth := by
    have hc : (fun _ : Plane => -(1 / 2 : ℝ)).HasTemperateGrowth := by fun_prop
    convert hc.mul (Function.hasTemperateGrowth_norm_sq (H := Plane)) using 1
    ext x
    unfold heatRate
    simp only [Pi.mul_apply]
    ring
  exact (((h0.pow 2).mul (Function.hasTemperateGrowth_norm_sq Plane)).mul
    ((cosineSchwartz ψ.val).hasTemperateGrowth.pow 3)).mul (hq.pow j)

private def jetWeight (ψ : MatrixBump) (j : ℕ) : 𝓢(Plane, ℝ) :=
  SchwartzMap.smulLeftCLM ℝ
    (fun k : Plane => k 0 ^ 2 * ‖k‖ ^ 2 * cosineSchwartz ψ.val k ^ 3 * (-heatRate k) ^ j)
    (cosineSchwartz ψ.val)

private theorem jetWeight_apply (ψ : MatrixBump) (j : ℕ) (k : Plane) :
    jetWeight ψ j k = planarWeight ψ k * (-heatRate k) ^ j := by
  rw [jetWeight, SchwartzMap.smulLeftCLM_apply_apply (temperateFactor ψ j), smul_eq_mul]
  simp only [cosineSchwartz_apply, planarWeight]
  ring

private theorem schwartz_decay (f : 𝓢(Plane, ℝ)) (n p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C * ((1 + ‖x‖) ^ p)⁻¹ := by
  let c₀ := SchwartzMap.seminorm ℝ 0 n f
  let c₁ := SchwartzMap.seminorm ℝ p n f
  refine ⟨2 ^ p * (c₀ + c₁), by positivity, fun x => ?_⟩
  have h₀ := SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ f n x
  have h₁ := SchwartzMap.le_seminorm ℝ p n f x
  have h := pow_mul_le_of_le_of_pow_mul_le (k := 0) (l := p)
    (norm_nonneg x) (norm_nonneg (iteratedFDeriv ℝ n f x)) h₀ (by simpa using h₁)
  simpa only [pow_zero, one_mul, Real.rpow_neg (by positivity : 0 ≤ 1 + ‖x‖),
    Real.rpow_natCast] using h

public theorem jetWeight_bound (ψ : MatrixBump) (j : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ k, ‖planarWeight ψ k * (-heatRate k) ^ j‖ ≤ A *
      ((1 + ‖k‖) ^ 5)⁻¹ := by
  obtain ⟨A, hA, h⟩ := schwartz_decay (jetWeight ψ j) 0 5
  refine ⟨A, hA, fun k => ?_⟩
  simpa only [norm_iteratedFDeriv_zero, jetWeight_apply] using h k

private theorem expSpatial_derivative (k : Plane) (s : ℝ) :
    HasFDerivAt (fun x : Plane => Real.exp (-heatRate x * s))
      ((Real.exp (-heatRate k * s) * (-s)) • innerSL ℝ k) k := by
  have h : HasFDerivAt (fun x : Plane => -heatRate x * s) ((-s) • innerSL ℝ k) k := by
    have hd : HasFDerivAt (fun x : Plane => ‖x‖ ^ 2) (2 • innerSL ℝ k) k := by
      simpa only [id_eq, ContinuousLinearMap.comp_id] using (hasFDerivAt_id k).norm_sq
    convert (hd.const_mul (-(1 / 2 : ℝ))).mul_const s using 1
    · ext x
      unfold heatRate
      ring
    · ext x
      simp only [smul_apply, smul_eq_mul]
      ring
  simpa only [smul_smul] using h.exp

private theorem planarJet_decay (ψ : MatrixBump) (j : ℕ) :
    ∃ A D : ℝ, 0 ≤ A ∧ 0 ≤ D ∧
      ∀ s ∈ Icc (0 : ℝ) 2, ∀ k,
        ‖planarJet ψ j s k‖ ≤ A * planeEnvelope k ∧
        ‖fderiv ℝ (planarJet ψ j s) k‖ ≤ D * planeEnvelope k := by
  let f := jetWeight ψ j
  obtain ⟨A, hA, h₀⟩ := schwartz_decay f 0 4
  obtain ⟨D, hD, h₁⟩ := schwartz_decay f 1 3
  have hh₀ (k : Plane) : ‖f k‖ ≤ A * ((1 + ‖k‖) ^ 4)⁻¹ := by
    simpa only [norm_iteratedFDeriv_zero] using h₀ k
  have hh₁ (k : Plane) : ‖fderiv ℝ f k‖ ≤ D * planeEnvelope k := by
    simpa only [norm_iteratedFDeriv_one, planeEnvelope] using h₁ k
  refine ⟨A, D + 2 * A, hA, by positivity, fun s hs k => ?_⟩
  have he : Real.exp (-heatRate k * s) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (heatRate_nonneg k)) hs.1)
  have he₀ := (Real.exp_pos (-heatRate k * s)).le
  have hj : planarJet ψ j s = fun x => f x * Real.exp (-heatRate x * s) := by
    ext x
    rw [planarJet, show f x = _ from jetWeight_apply ψ j x]
  have hpow : ((1 + ‖k‖) ^ 4)⁻¹ * (1 + ‖k‖) = planeEnvelope k := by
    rw [planeEnvelope, show (4 : ℕ) = 3 + 1 by decide, pow_succ]
    field_simp
  have hb : ‖f k‖ * (1 + ‖k‖) ≤ A * planeEnvelope k := by
    calc
      _ ≤ (A * ((1 + ‖k‖) ^ 4)⁻¹) * (1 + ‖k‖) :=
        mul_le_mul_of_nonneg_right (hh₀ k) (by positivity)
      _ = _ := by rw [mul_assoc, hpow]
  have hb₀ : ‖f k‖ ≤ A * planeEnvelope k :=
    (le_mul_of_one_le_right (norm_nonneg _) (by simp)).trans hb
  have hb₁ : ‖f k‖ * ‖k‖ ≤ A * planeEnvelope k :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)).trans hb
  rw [hj]
  constructor
  · rw [norm_mul, Real.norm_of_nonneg he₀]
    exact (mul_le_of_le_one_right (norm_nonneg _) he).trans hb₀
  · have hf : Differentiable ℝ f := (f.smooth (n := 1)).differentiable (by simp)
    have hder := (hf k).hasFDerivAt.mul (expSpatial_derivative k s)
    change ‖fderiv ℝ (⇑f * fun x => Real.exp (-heatRate x * s)) k‖ ≤ _
    rw [hder.fderiv]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, norm_mul, Real.norm_of_nonneg he₀,
      norm_neg, Real.norm_of_nonneg hs.1, innerSL_apply_norm]
    have h₁' : Real.exp (-heatRate k * s) * ‖fderiv ℝ f k‖ ≤ D * planeEnvelope k :=
      (mul_le_of_le_one_left (norm_nonneg _) he).trans (hh₁ k)
    have h₂' : ‖f k‖ * (Real.exp (-heatRate k * s) * s) * ‖k‖ ≤ 2 * (A * planeEnvelope k) := by
      calc
        _ = (Real.exp (-heatRate k * s) * s) * (‖f k‖ * ‖k‖) := by ring
        _ ≤ 2 * (A * planeEnvelope k) := mul_le_mul
          ((mul_le_of_le_one_left hs.1 he).trans hs.2) hb₁ (by positivity) (by norm_num)
    linarith only [h₁', h₂']

public theorem planarJet_integrable (ψ : MatrixBump) (j : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (planarJet ψ j s) := by
  let f := jetWeight ψ j
  have hf : Continuous (planarJet ψ j s) := by
    have he : planarJet ψ j s = fun x => f x * Real.exp (-heatRate x * s) := by
      ext x
      rw [planarJet, show f x = _ from jetWeight_apply ψ j x]
    rw [he]
    exact f.continuous.mul (Real.continuous_exp.comp (heatRate_continuous.neg.mul_const s))
  refine f.integrable.norm.mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [planarJet, ← jetWeight_apply, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (heatRate_nonneg x)) hs))

public theorem planarJet_estimates (ψ : MatrixBump) (j : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ s ∈ Icc (0 : ℝ) 2,
        (∀ x, ‖planarJet ψ j s x‖ ≤ A * planeEnvelope x) ∧
        (∀ h : ℝ, 0 < h → h ≤ 8 → ∀ x y, ‖x - y‖ ≤ 2 * h →
          ‖planarJet ψ j s x - planarJet ψ j s y‖ ≤ B * h * planeEnvelope x) := by
  obtain ⟨A, D, hA, hD, h⟩ := planarJet_decay ψ j
  refine ⟨A, 2 * D * 17 ^ 3, hA, by positivity, fun s hs => ⟨fun x => (h s hs x).1, ?_⟩⟩
  intro δ hδ hδ₈ x y hxy
  have hb (z : Plane) (hz : z ∈ closedBall x (2 * δ)) :
      planeEnvelope z ≤ 17 ^ 3 * planeEnvelope x := by
    rw [mem_closedBall, dist_eq_norm] at hz
    have ht' := norm_add_le (x - z) z
    rw [sub_add_cancel, norm_sub_rev x] at ht'
    have hc : 1 + ‖x‖ ≤ 17 * (1 + ‖z‖) := by
      linarith only [hz, ht', hδ₈, norm_nonneg z]
    rw [planeEnvelope, planeEnvelope, ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) hc 3
  have hd (z : Plane) : DifferentiableAt ℝ (planarJet ψ j s) z := by
    have he : planarJet ψ j s = fun x => jetWeight ψ j x * Real.exp (-heatRate x * s) := by
      ext x
      rw [planarJet, jetWeight_apply]
    rw [he]
    exact (((jetWeight ψ j).smooth (n := 1)).differentiable (by simp) z).mul
      (expSpatial_derivative z s).differentiableAt
  have hm := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z (_ : z ∈ closedBall x (2 * δ)) => hd z)
    (fun z hz => (h s hs z).2.trans (mul_le_mul_of_nonneg_left (hb z hz) hD))
    (convex_closedBall x (2 * δ))
    (mem_closedBall_self (by positivity)) (by simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using hxy)
  rw [norm_sub_rev (planarJet ψ j s y), norm_sub_rev y] at hm
  calc
    _ ≤ (D * (17 ^ 3 * planeEnvelope x)) * ‖x - y‖ := hm
    _ ≤ (D * (17 ^ 3 * planeEnvelope x)) * (2 * δ) :=
      mul_le_mul_of_nonneg_left hxy (mul_nonneg hD (mul_nonneg (by norm_num) (planeEnvelope_nonneg x)))
    _ = _ := by ring

end KPZ.Covariance
