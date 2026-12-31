module

public import SigmaModel.Proofs.Bg.Gauss.Measure.CoordinateTail
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Moments
public import SigmaModel.Proofs.Spin.Contraction.PolynomialError

/-!
# The free Gaussian radius tail used for the source expansion
L3472. Only the chart-radius event is needed here, since the source
test is globally smooth. This is the coordinate tail argument of
`SigmaModel/Proofs/Spin/ChartTail/Tail.lean` in the same repository.
-/

public section

namespace SigmaModel.SpinSource

open Bg MeasureTheory SpinContraction
open scoped ENNReal

/-- Union bound for the centered coordinates of an affine Gaussian law. -/
theorem affine_coordinate_tail {I : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (m : I → ℝ) (K t : ℝ) (hP : P.PosSemidef) (hK : 0 < K)
    (ht : 0 ≤ t) (hdiag : ∀ i, P i i ≤ K) :
    gaussianCoords m P {z | ∃ i, t ≤ |z i - m i|} ≤
      ENNReal.ofReal ((Fintype.card I : ℝ) * 2 * Real.exp (-(t ^ 2) / (2 * K))) := by
  let E : Set (I → ℝ) := {z | ∃ i, t ≤ |z i - m i|}
  have hE : MeasurableSet E := by
    rw [show E = ⋃ i, {z : I → ℝ | t ≤ |z i - m i|} by ext z; simp [E]]
    exact MeasurableSet.iUnion fun i => measurableSet_le measurable_const (by fun_prop)
  have hT : Measurable (fun z : I → ℝ => m + z) := measurable_const.add measurable_id
  change gaussianCoords m P E ≤ _
  rw [← Homotopy.gaussian_coords_translate m P, Measure.map_apply hT hE]
  rw [gaussianCoords, Measure.map_apply (PiLp.continuous_ofLp 2 _).measurable (hE.preimage hT)]
  rw [mul_comm (Fintype.card I : ℝ) 2]
  simpa [E, Pi.add_apply, add_sub_cancel_left] using
    (GaussianCoordinateTail.proof P K t hP hK ht hdiag)

/-- The smaller radius event in supremum norm has arbitrary inverse-noise-power
probability, with a polynomial number of coordinates and a polynomial mean. -/
theorem gaussian_radius_tail (K : ℝ) (hK : 0 < K) (d : ℕ) :
    ∃ b₀ : ℝ, 1 < b₀ ∧ ∀ b σ : ℝ, b₀ ≤ b → 1 + Real.log b / 2 ≤ σ →
      ∀ {I : Type} [Fintype I] [DecidableEq I] (P : Matrix I I ℝ) (m : I → ℝ),
        P.PosSemidef → (∀ i, P i i ≤ K) → (∀ i, |m i| ≤ K * σ ^ 12) →
        (Fintype.card I : ℝ) ≤ K * σ ^ 20 →
        (gaussianCoords m P {z | σ ^ 16 < ‖z‖}).toReal ≤ spinNoise b ^ d := by
  obtain ⟨b₀, hb₀, H⟩ := tail_noise_small 20 d (c := (2 * K)⁻¹)
    (C := 2 * K) (by positivity) (by positivity) (ε := 1) (by norm_num)
  let b₁ := Real.exp (2 * (K + 2))
  have hb₁ : 1 < b₁ := Real.one_lt_exp_iff.mpr (by positivity)
  refine ⟨max b₀ b₁, hb₀.trans_le (le_max_left _ _), ?_⟩
  intro b σ hb hσ I _ _ P m hP hdiag hmean hcard
  have hlog : 2 * (K + 2) ≤ Real.log b := by
    have H' := Real.log_le_log (Real.exp_pos (2 * (K + 2))) ((le_max_right _ _).trans hb)
    simpa [b₁] using H'
  have hσ₁ : 1 ≤ σ := by linarith
  have hσK : K + 1 ≤ σ := by linarith
  have hsub : {z : I → ℝ | σ ^ 16 < ‖z‖} ⊆ {z | ∃ i, σ ^ 2 ≤ |z i - m i|} := by
    intro z hz
    change σ ^ 16 < ‖z‖ at hz
    by_contra he
    change ¬ ∃ i, σ ^ 2 ≤ |z i - m i| at he
    apply (not_lt_of_ge ?_) hz
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    have hi : |z i - m i| ≤ σ ^ 2 := (lt_of_not_ge fun hi => he ⟨i, hi⟩).le
    have hp : σ ^ 2 ≤ σ ^ 12 := pow_le_pow_right₀ hσ₁ (by decide)
    have hp' : σ ^ 13 ≤ σ ^ 16 := pow_le_pow_right₀ hσ₁ (by decide)
    rw [Real.norm_eq_abs, show z i = (z i - m i) + m i by ring]
    refine (abs_add_le _ _).trans ((add_le_add hi (hmean i)).trans ?_)
    calc
      _ ≤ (K + 1) * σ ^ 12 := by nlinarith only [hp]
      _ ≤ σ * σ ^ 12 := mul_le_mul_of_nonneg_right hσK (by positivity)
      _ = σ ^ 13 := by ring
      _ ≤ _ := hp'
  have Htail := (measure_mono hsub).trans
    (affine_coordinate_tail P m K (σ ^ 2) hP hK (by positivity) hdiag)
  have H' := ENNReal.toReal_mono ENNReal.ofReal_ne_top Htail
  rw [ENNReal.toReal_ofReal (by positivity)] at H'
  refine H'.trans ?_
  have h := H b σ ((le_max_left _ _).trans hb) hσ
  calc
    _ ≤ (2 * K) * σ ^ 20 * Real.exp (-( (2 * K)⁻¹) * σ ^ 4) := by
      rw [show -((σ ^ 2) ^ 2) / (2 * K) = -(2 * K)⁻¹ * σ ^ 4 by ring]
      rw [show 2 * K * σ ^ 20 = (K * σ ^ 20) * 2 by ring]
      gcongr
    _ ≤ _ := by simpa using h

end SigmaModel.SpinSource
