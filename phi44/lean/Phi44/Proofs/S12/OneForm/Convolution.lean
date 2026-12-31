module

public import Phi44.Defs.S12.WeakCalculus
public import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Mollification of the distributional gradient on the fields of a finite torus. -/

public section

open MeasureTheory
open scoped ContDiff Convolution

namespace Phi44.Proofs.OneForm

variable {X : Type*} [Fintype X] [DecidableEq X]

@[expose] noncomputable def mollify (ρ : (X → ℝ) → ℝ) (a : (X → ℝ) → ℂ) : (X → ℝ) → ℂ :=
  ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] a

omit [DecidableEq X] in
theorem mollifySmooth {ρ : (X → ℝ) → ℝ} {a : (X → ℝ) → ℂ}
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) (ha : LocallyIntegrable a volume) :
    ContDiff ℝ ∞ (mollify ρ a) :=
  hρc.contDiff_convolution_left _ hρ ha

omit [DecidableEq X] in
theorem mollifyCompact {ρ : (X → ℝ) → ℝ} {a : (X → ℝ) → ℂ}
    (hρc : HasCompactSupport ρ) (hac : HasCompactSupport a) :
    HasCompactSupport (mollify ρ a) :=
  hρc.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hac

private theorem partialReflected {ρ : (X → ℝ) → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (x z : X → ℝ) (i : X) :
    partialAt (fun y => ρ (z - y)) i x = -partialAt ρ i (z - x) := by
  have hd := (hasFDerivAt_const (𝕜 := ℝ) z x).sub (hasFDerivAt_id x)
  have he := (hρ.differentiable (by simp) (z - x)).hasFDerivAt.comp x hd
  unfold partialAt
  rw [show fderiv ℝ (fun y => ρ (z - y)) x = _ from he.fderiv]
  simp

theorem mollifyPartial {μ : Measure (X → ℝ)} {a : (X → ℝ) → ℂ}
    {G : (X → ℝ) → X → ℂ} {ρ : (X → ℝ) → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (ha : LocallyIntegrable a volume) (hG : IsWeakGrad μ a G) (i : X) (z : X → ℝ) :
    partialAt (mollify ρ a) i z = mollify ρ (fun y => G y i) z := by
  let L : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ
  let e : X → ℝ := Pi.single i 1
  let ψ := fun y : X → ℝ => ρ (z - y)
  have hψ : ContDiff ℝ ∞ ψ := hρ.comp (contDiff_const.sub contDiff_id)
  have hψc : HasCompactSupport ψ := hρc.comp_homeomorph (Homeomorph.subLeft z)
  have hd := hρc.hasFDerivAt_convolution_left L (hρ.of_le (by simp)) ha z
  have hi : Integrable (fun y => L.precompL (X → ℝ) (fderiv ℝ ρ y) (a (z - y))) volume :=
    (hρc.fderiv ℝ).convolutionExists_left (L.precompL (X → ℝ))
      (hρ.continuous_fderiv (by simp)) ha z
  have heval :
      ((fderiv ℝ ρ ⋆[L.precompL (X → ℝ), volume] a) z) e =
        mollify (partialAt ρ i) a z := by
    rw [convolution_def, mollify, convolution_def]
    exact ContinuousLinearMap.integral_apply hi e
  change fderiv ℝ (ρ ⋆[L, volume] a) z e = _
  rw [hd.fderiv, heval]
  have hw := (hG.2.2 ψ hψ hψc i).2.2
  simp_rw [show ∀ y, partialAt ψ i y = -partialAt ρ i (z - y) from
    fun y => partialReflected hρ y z i, Complex.ofReal_neg, mul_neg, integral_neg] at hw
  simp only [mollify, convolution_eq_swap, ContinuousLinearMap.lsmul_apply]
  calc
    _ = ∫ y, a y * ((partialAt ρ i (z - y) : ℝ) : ℂ) :=
      integral_congr_ae (ae_of_all _ fun y => by rw [Complex.real_smul, mul_comm])
    _ = ∫ y, G y i * (ψ y : ℂ) := neg_injective hw
    _ = _ := integral_congr_ae (ae_of_all _ fun y => by rw [Complex.real_smul, mul_comm])

end Phi44.Proofs.OneForm
