module

public import KPZ.Defs.Noise
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# A white noise is an isometry from `H` to `L²(P)`

For a white noise `ξ` (`IsWhiteNoise`) every `ξ h` is square integrable (the finite families are
Gaussian), and `ι h = [ξ h] ∈ L²(P)` preserves inner products. It follows that `ι` is additive and
distance preserving, so that `ξ (h + h') = ξ h + ξ h'` almost surely and
`‖ξ h - ξ h'‖_{L²(P)} = ‖h - h'‖_H`. These are the facts used in `Independence.lean`
(Section 8.5, the proof of Lemma 9.21).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace KPZ.Foundations.NoiseGen

variable {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ξ : NoiseSpace l → Ω → ℝ}

theorem measurable_noise (hξ : IsWhiteNoise l ξ P) (h : NoiseSpace l) : Measurable (ξ h) :=
  hξ.measurable_uncurry.comp measurable_prodMk_left

theorem memLp_two_noise (hξ : IsWhiteNoise l ξ P) (h : NoiseSpace l) : MemLp (ξ h) 2 P :=
  (((hξ.isGaussianProcess.hasGaussianLaw_eval h)).memLp_two)

/-- The class of `ξ h` in `L²(P)`. -/
noncomputable def noiseLp (hξ : IsWhiteNoise l ξ P) (h : NoiseSpace l) : Lp ℝ 2 P :=
  (memLp_two_noise hξ h).toLp (ξ h)

theorem noiseLp_coeFn (hξ : IsWhiteNoise l ξ P) (h : NoiseSpace l) :
    noiseLp hξ h =ᵐ[P] ξ h :=
  MemLp.coeFn_toLp _

theorem inner_noiseLp (hξ : IsWhiteNoise l ξ P) (h h' : NoiseSpace l) :
    ⟪noiseLp hξ h, noiseLp hξ h'⟫_ℝ = ⟪h, h'⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def, ← hξ.integral_mul h h']
  refine integral_congr_ae ?_
  filter_upwards [noiseLp_coeFn hξ h, noiseLp_coeFn hξ h'] with ω h1 h2
  simp [h1, h2, mul_comm]

theorem norm_noiseLp (hξ : IsWhiteNoise l ξ P) (h : NoiseSpace l) :
    ‖noiseLp hξ h‖ = ‖h‖ := by
  have := inner_noiseLp hξ h h
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

theorem noiseLp_add (hξ : IsWhiteNoise l ξ P) (h h' : NoiseSpace l) :
    noiseLp hξ (h + h') = noiseLp hξ h + noiseLp hξ h' := by
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_noiseLp]
  rw [real_inner_comm h h']
  ring

theorem norm_noiseLp_sub (hξ : IsWhiteNoise l ξ P) (h h' : NoiseSpace l) :
    ‖noiseLp hξ h - noiseLp hξ h'‖ = ‖h - h'‖ := by
  have := norm_sub_sq_real (noiseLp hξ h) (noiseLp hξ h')
  rw [inner_noiseLp, norm_noiseLp, norm_noiseLp, ← norm_sub_sq_real] at this
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

/-- `ξ` is additive almost surely. -/
theorem noise_add_ae (hξ : IsWhiteNoise l ξ P) (h h' : NoiseSpace l) :
    ξ (h + h') =ᵐ[P] fun ω => ξ h ω + ξ h' ω := by
  have h1 := noiseLp_coeFn hξ (h + h')
  have h2 := noiseLp_coeFn hξ h
  have h3 := noiseLp_coeFn hξ h'
  have h4 : (↑(noiseLp hξ (h + h')) : Ω → ℝ) =ᵐ[P] ↑(noiseLp hξ h) + ↑(noiseLp hξ h') := by
    rw [noiseLp_add]
    exact Lp.coeFn_add _ _
  filter_upwards [h1, h2, h3, h4] with ω a b c d
  simp only [Pi.add_apply] at d
  rw [← a, d, b, c]

end KPZ.Foundations.NoiseGen
