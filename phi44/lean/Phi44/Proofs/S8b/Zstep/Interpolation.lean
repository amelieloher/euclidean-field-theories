module

public import Phi44.Defs.S8a.StepObjects
public import Phi44.Defs.S7b.ConditionalLaw
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Exact algebra of the differentiated interpolation (paper lines 2221–2227) -/

open MeasureTheory
open scoped Interval Matrix

namespace Phi44.Proofs

private theorem zstep_tilt_add_const {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) (c : ℝ) :
    μ.tilted (fun x => f x + c) = μ.tilted f := by
  unfold Measure.tilted
  congr 1
  funext x
  have he : (∫ y, Real.exp (f y + c) ∂μ) = Real.exp c * ∫ y, Real.exp (f y) ∂μ := by
    simp_rw [Real.exp_add, mul_comm (Real.exp (f _)) (Real.exp c), integral_const_mul]
  rw [he, Real.exp_add, mul_comm (Real.exp (f x)), mul_div_mul_left _ _ (Real.exp_pos c).ne']

/-- At the final interpolation parameter the conditional law is the physical
step law. The interpolation convention subtracts a field-independent constant. -/
public theorem zstep_interp_one_law {b N : ℕ} [NeZero b] [NeZero N] {m : ℕ} {ν t : ℝ}
    (H : TorusField (b * N) → ℝ) (φ' : TorusField N) :
    conditionalLaw b (interpEnergy b m (b * N) ν t H 1) φ' = conditionalLaw b H φ' := by
  simp only [conditionalLaw, gibbsLaw]
  have he : (fun φ => -conditionalPotential b (interpEnergy b m (b * N) ν t H 1) φ' φ) =
      fun φ => -conditionalPotential b H φ' φ + H 0 := by
    funext φ
    simp only [conditionalPotential, interpEnergy, one_mul, stepV]
    ring
  rw [he]
  exact zstep_tilt_add_const _ _ _

/-- The perturbation is exactly the sum of its quadratic, quartic and
remaining terms. -/
public theorem zstep_stepV_split {b N : ℕ} [NeZero b] [NeZero N] {m : ℕ} {ν t r gm : ℝ}
    (H : TorusField N → ℝ) (φ : TorusField N) :
    stepV b m N ν t H φ = ν * r * massQuad b m N ν t φ +
      quarticPart b m N ν t gm φ + stepVr b m N ν t r gm H φ := by
  have hq : massQuad b m N ν t 0 = 0 := by simp [massQuad]
  simp only [stepV, stepVr, expandRemainder, hq, mul_zero, sub_zero]
  ring

private theorem zstep_pair_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} (h : HasJointMoments μ ![X, Y]) :
    Integrable X μ ∧ Integrable Y μ ∧ Integrable (fun φ => X φ * Y φ) μ := by
  have h₀ := h {0}
  have h₁ := h {1}
  have h₂ := h Finset.univ
  simp only [Finset.prod_singleton, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h₀ h₁ h₂
  exact ⟨h₀, h₁, h₂⟩

private theorem zstep_covariance_split {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D F Q V V₄ R : Ω → ℝ} (z : ℝ)
    (hD : ∀ φ, D φ = z * Q φ + F φ) (hV : ∀ φ, V φ = V₄ φ + R φ)
    (hQV : HasJointMoments μ ![Q, V₄]) (hQR : HasJointMoments μ ![Q, R])
    (hF : HasJointMoments μ ![F, V]) :
    jointCumulant μ ![D, V] = z * jointCumulant μ ![Q, V₄] +
      z * jointCumulant μ ![Q, R] + jointCumulant μ ![F, V] := by
  obtain ⟨hQ, hV₄, hQV⟩ := zstep_pair_moments hQV
  obtain ⟨_, hR, hQR⟩ := zstep_pair_moments hQR
  obtain ⟨hFi, _, hFVi⟩ := zstep_pair_moments hF
  have hi : (∫ φ, D φ * V φ ∂μ) =
      z * (∫ φ, Q φ * V₄ φ ∂μ) + z * (∫ φ, Q φ * R φ ∂μ) + ∫ φ, F φ * V φ ∂μ := by
    have hh : Integrable (fun φ => z * (Q φ * V₄ φ) + z * (Q φ * R φ)) μ :=
      (hQV.const_mul z).add (hQR.const_mul z)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hQV.const_mul z) (hQR.const_mul z),
      ← integral_add hh hFVi]
    apply integral_congr_ae
    filter_upwards with φ
    rw [hD, hV φ]
    ring
  have hD' : (∫ φ, D φ ∂μ) = z * (∫ φ, Q φ ∂μ) + ∫ φ, F φ ∂μ := by
    simp_rw [hD]
    rw [integral_add (hQ.const_mul z) hFi, integral_const_mul]
  have hV' : (∫ φ, V φ ∂μ) = (∫ φ, V₄ φ ∂μ) + ∫ φ, R φ ∂μ := by
    simp_rw [hV]
    exact integral_add hV₄ hR
  simp only [jointCumulant_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hi, hD']
  have he : z * (∫ φ, Q φ ∂μ) * ((∫ φ, V₄ φ ∂μ) + ∫ φ, R φ ∂μ) =
      z * (∫ φ, Q φ ∂μ) * (∫ φ, V φ ∂μ) := by rw [hV']
  linear_combination he

/-- The second-order interpolation identity separates the (Q_1,V_4)
covariance from the three error terms. -/
public theorem zstep_interpolation_expand {Ω : Type*} [MeasurableSpace Ω]
    {μ : ℝ → Measure Ω} {D F Q V₄ R V : Ω → ℝ} (z : ℝ)
    (hD : ∀ φ, D φ = z * Q φ + F φ) (hV : ∀ φ, V φ = V₄ φ + R φ)
    (hQV : HasJointMoments (μ 0) ![Q, V₄]) (hQR : HasJointMoments (μ 0) ![Q, R])
    (hF : HasJointMoments (μ 0) ![F, V])
    (hInterp : ∫ φ, D φ ∂μ 1 = (∫ φ, D φ ∂μ 0) -
      jointCumulant (μ 0) ![D, V] +
        ∫ u in (0 : ℝ)..1, (1 - u) * jointCumulant (μ u) ![D, V, V]) :
    ∫ φ, D φ ∂μ 1 =
      z * (∫ φ, Q φ ∂μ 0) + (∫ φ, F φ ∂μ 0) - z * jointCumulant (μ 0) ![Q, V₄] +
        ((∫ u in (0 : ℝ)..1, (1 - u) * jointCumulant (μ u) ![D, V, V]) -
          z * jointCumulant (μ 0) ![Q, R] - jointCumulant (μ 0) ![F, V]) := by
  obtain ⟨hQ, _, _⟩ := zstep_pair_moments hQV
  obtain ⟨hFi, _, _⟩ := zstep_pair_moments hF
  rw [hInterp, zstep_covariance_split z hD hV hQV hQR hF]
  simp_rw [hD]
  rw [integral_add (hQ.const_mul z) hFi, integral_const_mul]
  ring

end Phi44.Proofs
