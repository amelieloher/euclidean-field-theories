module

public import KPZ.Statements.Sec11.PrelimitKernel
import KPZ.Proofs.Foundations.Additivity
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Profile.Gaussian
import KPZ.Proofs.Foundations.TwoEnded.Convex

/-! # The two one-unit convolutions of the free two-ended kernels

These are identities with both sides formulated
as nonnegative integrals.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.DerivativeProof

open Foundations

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} {ξ : NoiseSpace l → Ω → ℝ}

omit [MeasurableSpace Ω] in
private theorem transition_empty {I : Set ℝ} (s t : ℝ)
    (hE : I ∩ Icc s t = ∅) (ω : Ω) (hω : ξ 0 ω = 0) (x y : Plane) :
    transitionKernel η d v ξ I s t x y ω =
      ENNReal.ofReal (heatKernel (t - s) (y - x)) := by
  have hp (X : Path) : pathProfile η d v l ∅ X = 0 := by
    have hf : pathProfileFun η d v l ∅ X = 0 := by
      funext q
      simp [pathProfileFun]
    simp [pathProfile, hf]
  have hw (X : Path) : weight η d v ξ ∅ X ω = 1 := by
    simp [weight, hp, hω]
  simp only [transitionKernel, hE, hw, ENNReal.ofReal_one, lintegral_const, measure_univ, mul_one]

private theorem transition_as_free (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hξ : IsWhiteNoise l ξ P) {s t : ℝ} (hst : s + 2 ≤ t) :
    ∀ᵐ ω ∂P, ∀ x y, transitionKernel η d v ξ (Icc (s + 1) (t - 1)) s t x y ω =
      ENNReal.ofReal (Real.exp (freeHeight η d v ξ s t x y ω)) := by
  filter_upwards [(twoEndedConvex η d v l hd hv hdl Ω P ξ hξ s t hst).1] with ω hω x y
  have hmass : transitionKernel η d v ξ (Icc (s + 1) (t - 1)) s t x y ω =
      ENNReal.ofReal (heatKernel (t - s) (y - x)) * twoEndedMass η d v ξ s t x y ω := by
    simp only [transitionKernel, twoEndedMass, mass, ProbabilityTheory.Kernel.const_apply,
      lintegral_dirac]
  rw [hmass]
  have hp : 0 < heatKernel (t - s) (y - x) := HeightHeat.kernel_pos (by linarith) _
  rw [hω x y, freeHeight, Real.exp_add, Real.exp_log hp,
    ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]

/-- The extra free unit on the right and on the left gives the two kernels
compared by prescribed-end removals. -/
public theorem ae_free_convolutions (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hξ : IsWhiteNoise l ξ P) {s t : ℝ} (hst : s + 2 ≤ t) (x y : Plane) :
    ∀ᵐ ω ∂P,
      (∫⁻ z, ENNReal.ofReal (heatKernel 1 (y - z)) *
          ENNReal.ofReal (Real.exp (freeHeight η d v ξ s t x z ω))) =
        transitionKernel η d v ξ (Icc (s + 1) (t - 1)) s (t + 1) x y ω ∧
      (∫⁻ z, ENNReal.ofReal (heatKernel 1 (x - z)) *
          ENNReal.ofReal (Real.exp (freeHeight η d v ξ (s + 1) (t + 1) z y ω))) =
        transitionKernel η d v ξ (Icc (s + 2) t) s (t + 1) x y ω := by
  let I₁ := Icc (s + 1) (t - 1)
  let I₂ := Icc (s + 2) t
  have h₁ : s < t := by linarith
  have h₂ : s < s + 1 := by linarith
  have h₃ : t < t + 1 := by linarith
  have h₄ : s + 1 < t + 1 := by linarith
  have hright : I₁ ∩ Icc t (t + 1) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
    have ht := hz.1.2
    have hz' := hz.2.1
    linarith
  have hleft : I₂ ∩ Icc s (s + 1) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
    have ht := hz.1.1
    have hz' := hz.2.2
    linarith
  have hzero : ∀ᵐ ω ∂P, ξ 0 ω = 0 := by
    filter_upwards [hξ.ae_eval_smul_add 1 0 0] with ω hω
    simp only [one_smul, add_zero, one_mul] at hω
    linarith
  have hc₁ := chapmanKolmogorov η d v l hd hv hdl Ω P ξ hξ I₁ measurableSet_Icc
    s t (t + 1) h₁ h₃ x y
  have hc₂ := chapmanKolmogorov η d v l hd hv hdl Ω P ξ hξ I₂ measurableSet_Icc
    s (s + 1) (t + 1) h₂ h₄ x y
  have hf₁ := transition_as_free (η := η) hd hv hdl hξ hst
  have hf₂ := transition_as_free (η := η) hd hv hdl hξ
    (s := s + 1) (t := t + 1) (by linarith)
  filter_upwards [hc₁, hc₂, hf₁, hf₂, hzero] with ω hω₁ hω₂ he₁ he₂ hz
  constructor
  · rw [hω₁]
    refine lintegral_congr fun z => ?_
    rw [transition_empty _ _ hright ω hz,
      add_sub_cancel_left, he₁, mul_comm]
  · rw [hω₂]
    refine lintegral_congr fun z => ?_
    rw [transition_empty _ _ hleft ω hz,
      add_sub_cancel_left]
    have hI : Icc (s + 1 + 1) (t + 1 - 1) = I₂ := by
      dsimp [I₂]
      rw [add_sub_cancel_right]
      congr 1
      ring
    rw [← hI, he₂]
    simp only [heatKernel, ← neg_sub z x, norm_neg]

end KPZ.DerivativeProof
