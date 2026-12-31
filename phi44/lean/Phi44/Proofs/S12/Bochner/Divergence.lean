module

public import Phi44.Proofs.S12.Bochner.Tests
public import Phi44.Proofs.S12.OneForm.WeightedApproximation
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.LinearCombination

/-! The ordinary distributional Laplacian, its cutoff formula and its convolution. -/

public section

open MeasureTheory Filter Set
open scoped ENNReal ContDiff Topology ComplexConjugate Convolution

namespace Phi44.Proofs.Bochner

open OneForm

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Distributional divergence of a locally integrable field. -/
@[expose] def WeakDiv (G : (X → ℝ) → X → ℂ) (k : (X → ℝ) → ℂ) : Prop :=
  ∀ ψ : (X → ℝ) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    (∑ i, ∫ z, partialAt ψ i z • G z i) = -(∫ z, ψ z • k z)

section
variable {H : (X → ℝ) → ℝ}

@[expose] noncomputable def drift (H : (X → ℝ) → ℝ) (G : (X → ℝ) → X → ℂ) (z : X → ℝ) : ℂ :=
  ∑ i, sitePartial i H z • G z i

theorem weakGenerator_div (hH : ContDiff ℝ ∞ H) (hd : HasGibbsDensity H)
    {a k : (X → ℝ) → ℂ} {G : (X → ℝ) → X → ℂ}
    (ha : IsWeakGenerator (gibbsLaw H) a G k) :
    WeakDiv G (fun z => k z + drift H G z) := by
  let : IsProbabilityMeasure (gibbsLaw H) := hd.isProbabilityMeasure
  intro ψ hψ hψc
  let d : (X → ℝ) → ℝ := fun z => Real.exp (H z)
  have hdS : ContDiff ℝ ∞ d := hH.exp
  let χ : (X → ℝ) → ℝ := fun z => d z * ψ z
  have hχ : ContDiff ℝ ∞ χ := hdS.mul hψ
  have hχc : HasCompactSupport χ := hψc.mul_left
  have hχC : ContDiff ℝ ∞ (fun z => (χ z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ
  have hw := ha.2.2 _ _ (smoothWeakGrad hχC (hχc.comp_left Complex.ofReal_zero))
  have hχd (i : X) (z : X → ℝ) :
      partialAt χ i z = d z * (partialAt ψ i z + ψ z * sitePartial i H z) := by
    exact (partial_mul (hdS.differentiable (by simp)) (hψ.differentiable (by simp)) i z).trans (by
      rw [show partialAt d i z = d z * sitePartial i H z from
        partial_exp (hH.differentiable (by simp)) i z]
      ring)
  have hint (i : X) : Integrable (fun z => partialAt χ i z • G z i) (gibbsLaw H) := by
    have hm : MemLp (fun z => ((partialAt χ i z : ℝ) : ℂ)) 2 (gibbsLaw H) :=
      (Complex.continuous_ofReal.comp (smoothPartial hχ i).continuous).memLp_of_hasCompactSupport
        ((compactPartial hχc i).comp_left Complex.ofReal_zero)
    refine (hm.integrable_mul (ha.1.2.1 i)).congr (ae_of_all _ fun z => ?_)
    exact Complex.real_smul.symm
  have hGL (i : X) := locallyIntegrableGibbs hH.continuous hd (ha.1.2.1 i)
  have hkL := locallyIntegrableGibbs hH.continuous hd ha.2.1
  have hI₁ (i : X) := testIntegrable (hGL i) (smoothPartial hψ i).continuous (compactPartial hψc i)
  have hI₂ (i : X) : Integrable (fun z => (ψ z * sitePartial i H z) • G z i) volume :=
    testIntegrable (hGL i) (hψ.continuous.mul (smoothPartial hH i).continuous) hψc.mul_right
  have hIk := testIntegrable hkL hψ.continuous hψc
  simp only [l2InnerField, l2Inner, classicalGrad, partial_ofReal (hχ.differentiable (by simp)),
    Complex.conj_ofReal, ← Complex.real_smul] at hw
  rw [integral_finsetSum _ (fun i _ => hint i)] at hw
  simp_rw [hχd] at hw
  change (∑ i, ∫ z, (Real.exp (H z) * (partialAt ψ i z + ψ z * sitePartial i H z)) • G z i
    ∂gibbsLaw H) = -(∫ z, (Real.exp (H z) * ψ z) • k z ∂gibbsLaw H) at hw
  simp_rw [testChangeMeasure, add_smul, integral_add (hI₁ _) (hI₂ _)] at hw
  rw [← Finset.smul_sum, ← smul_neg] at hw
  have he := (smul_right_injective ℂ (inv_ne_zero hd.2.ne')) hw
  rw [Finset.sum_add_distrib] at he
  simp only [drift, smul_add, Finset.smul_sum, smul_smul]
  rw [integral_add hIk (integrable_finsetSum _ fun i _ => hI₂ i),
    integral_finsetSum _ (fun i _ => hI₂ i)]
  linear_combination he

theorem weakDiv_cutoff (hH : Continuous H) (hd : HasGibbsDensity H)
    {a k : (X → ℝ) → ℂ} {G : (X → ℝ) → X → ℂ} {χ : (X → ℝ) → ℝ}
    (ha : IsWeakGrad (gibbsLaw H) a G) (hdiv : WeakDiv G k)
    (hk : LocallyIntegrable k volume)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    WeakDiv (fun z i => χ z • G z i + partialAt χ i z • a z)
      (fun z => χ z • k z + ∑ i, (2 : ℝ) • (partialAt χ i z • G z i) +
        ∑ i, partialAt (partialAt χ i) i z • a z) := by
  intro ψ hψ hψc
  have hGL i := locallyIntegrableGibbs hH hd (ha.2.1 i)
  have haL := locallyIntegrableGibbs hH hd ha.1
  have hD (i : X) := smoothPartial hχ i
  have hDc (i : X) := compactPartial hχc i
  have h1 (i : X) : Integrable (fun z => (partialAt ψ i z * χ z) • G z i) volume :=
    testIntegrable (hGL i) ((smoothPartial hψ i).continuous.mul hχ.continuous) hχc.mul_left
  have h2 (i : X) : Integrable (fun z => (partialAt ψ i z * partialAt χ i z) • a z) volume :=
    testIntegrable haL ((smoothPartial hψ i).continuous.mul (hD i).continuous) (hDc i).mul_left
  have h3 (i : X) : Integrable (fun z => (ψ z * partialAt χ i z) • G z i) volume :=
    testIntegrable (hGL i) (hψ.continuous.mul (hD i).continuous) (hDc i).mul_left
  have h4 (i : X) : Integrable (fun z => (ψ z * partialAt (partialAt χ i) i z) • a z) volume :=
    testIntegrable haL (hψ.continuous.mul (smoothPartial (hD i) i).continuous)
      (compactPartial (hDc i) i).mul_left
  have h5 : Integrable (fun z => (ψ z * χ z) • k z) volume :=
    testIntegrable hk (hψ.continuous.mul hχ.continuous) hχc.mul_left
  have hw := hdiv _ (hψ.mul hχ) hχc.mul_left
  simp only [partial_mul (hψ.differentiable (by simp)) (hχ.differentiable (by simp)),
    add_smul, integral_add (h1 _) (h3 _)] at hw
  have htest (i : X) :
      (∫ z, (partialAt ψ i z * partialAt χ i z) • a z) =
        -(∫ z, (ψ z * partialAt χ i z) • G z i) -
          (∫ z, (ψ z * partialAt (partialAt χ i) i z) • a z) := by
    have he := (ha.2.2 (fun z => ψ z * partialAt χ i z) (hψ.mul (hD i)) (hDc i).mul_left i).2.2
    have hleft (z : X → ℝ) :
        a z * ((partialAt (fun y => ψ y * partialAt χ i y) i z : ℝ) : ℂ) =
          (partialAt ψ i z * partialAt χ i z) • a z +
            (ψ z * partialAt (partialAt χ i) i z) • a z := by
      rw [partial_mul (hψ.differentiable (by simp)) ((hD i).differentiable (by simp)),
        Complex.real_smul, Complex.real_smul, Complex.ofReal_add]
      ring
    simp only [hleft, integral_add (h2 i) (h4 i),
      mul_comm (G _ i) (↑(_ : ℝ) : ℂ), ← Complex.real_smul] at he
    linear_combination he
  have hTwo (i : X) : Integrable (fun z => (2 : ℝ) • ((ψ z * partialAt χ i z) • G z i)) volume :=
    (h3 i).smul (2 : ℝ)
  have hleft (i : X) (z : X → ℝ) :
      partialAt ψ i z • (χ z • G z i + partialAt χ i z • a z) =
        (partialAt ψ i z * χ z) • G z i + (partialAt ψ i z * partialAt χ i z) • a z := by
    rw [smul_add, smul_smul, smul_smul]
  have hright (z : X → ℝ) :
      ψ z • (χ z • k z + ∑ i, (2 : ℝ) • (partialAt χ i z • G z i) +
        ∑ i, partialAt (partialAt χ i) i z • a z) =
        (ψ z * χ z) • k z + (∑ i, (2 : ℝ) • ((ψ z * partialAt χ i z) • G z i)) +
          ∑ i, (ψ z * partialAt (partialAt χ i) i z) • a z := by
    simp only [smul_add, Finset.smul_sum, smul_smul]
    congr 2
    exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm (ψ z) 2]
  simp only [hleft, hright, integral_add (h1 _) (h2 _)]
  have hIs : Integrable (fun z => ∑ i, (2 : ℝ) • ((ψ z * partialAt χ i z) • G z i)) volume :=
    integrable_finsetSum _ fun i _ => hTwo i
  have hIp : Integrable (fun z => ∑ i, (ψ z * partialAt (partialAt χ i) i z) • a z) volume :=
    integrable_finsetSum _ fun i _ => h4 i
  let b₁ := fun z => (ψ z * χ z) • k z
  let b₂ := fun z => ∑ i, (2 : ℝ) • ((ψ z * partialAt χ i z) • G z i)
  let b₃ := fun z => ∑ i, (ψ z * partialAt (partialAt χ i) i z) • a z
  have int₁ : (∫ z, b₁ z + b₂ z + b₃ z) = (∫ z, b₁ z + b₂ z) + ∫ z, b₃ z :=
    integral_add (h5.add hIs) hIp
  change _ = -(∫ z, b₁ z + b₂ z + b₃ z)
  rw [int₁, integral_add h5 hIs]
  dsimp only [b₁, b₂, b₃]
  rw [integral_finsetSum _ (fun i _ => hTwo i), integral_finsetSum _ (fun i _ => h4 i)]
  simp only [integral_smul, htest, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, ← Finset.smul_sum] at hw ⊢
  rw [Complex.real_smul, Complex.ofReal_ofNat]
  linear_combination hw

end

private theorem partialReflected {ρ : (X → ℝ) → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (x z : X → ℝ) (i : X) :
    partialAt (fun y => ρ (z - y)) i x = -partialAt ρ i (z - x) := by
  have hd := (hasFDerivAt_const (𝕜 := ℝ) z x).sub (hasFDerivAt_id x)
  have he := (hρ.differentiable (by simp) (z - x)).hasFDerivAt.comp x hd
  unfold partialAt
  rw [show fderiv ℝ (fun y => ρ (z - y)) x = _ from he.fderiv]
  simp

private theorem mollify_derivative {ρ : (X → ℝ) → ℝ} {a : (X → ℝ) → ℂ}
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (ha : LocallyIntegrable a volume) (i : X) (z : X → ℝ) :
    partialAt (mollify ρ a) i z = ∫ y, partialAt ρ i (z - y) • a y := by
  let L : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ
  let e : X → ℝ := Pi.single i 1
  have hd := hρc.hasFDerivAt_convolution_left L (hρ.of_le (by simp)) ha z
  have hi : Integrable (fun y => L.precompL (X → ℝ) (fderiv ℝ ρ y) (a (z - y))) volume :=
    (hρc.fderiv ℝ).convolutionExists_left (L.precompL (X → ℝ))
      (hρ.continuous_fderiv (by simp)) ha z
  change fderiv ℝ (ρ ⋆[L, volume] a) z e = _
  rw [hd.fderiv]
  have he :
      ((fderiv ℝ ρ ⋆[L.precompL (X → ℝ), volume] a) z) e =
        mollify (partialAt ρ i) a z := by
    rw [convolution_def, mollify, convolution_def]
    exact ContinuousLinearMap.integral_apply hi e
  rw [he]
  simp only [mollify, convolution_eq_swap, ContinuousLinearMap.lsmul_apply]

theorem mollify_div {ρ : (X → ℝ) → ℝ} {G : (X → ℝ) → X → ℂ} {k : (X → ℝ) → ℂ}
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (hG : ∀ i, LocallyIntegrable (fun y => G y i) volume) (hdiv : WeakDiv G k) (z : X → ℝ) :
    ∑ i, partialAt (mollify ρ (fun y => G y i)) i z = mollify ρ k z := by
  let ψ := fun y : X → ℝ => ρ (z - y)
  have hψ : ContDiff ℝ ∞ ψ := hρ.comp (contDiff_const.sub contDiff_id)
  have hψc : HasCompactSupport ψ := hρc.comp_homeomorph (Homeomorph.subLeft z)
  have hw := hdiv ψ hψ hψc
  simp_rw [show ∀ y i, partialAt ψ i y = -partialAt ρ i (z - y) from
    fun y i => partialReflected hρ y z i, neg_smul, integral_neg,
    Finset.sum_neg_distrib, neg_inj] at hw
  simp_rw [mollify_derivative hρ hρc (hG _) _ z]
  simpa only [mollify, convolution_eq_swap, ContinuousLinearMap.lsmul_apply] using hw

end Phi44.Proofs.Bochner
