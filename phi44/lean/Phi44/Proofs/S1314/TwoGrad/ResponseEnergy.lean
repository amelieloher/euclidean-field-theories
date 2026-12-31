module

public import Phi44.Statements.S1314.Columns
public import Phi44.Statements.S12.ResponseIdentities
import Phi44.Proofs.S1314.TwoGrad.OneFormBilinear
import Phi44.Proofs.S1314.TwoGrad.OneFormEnergy
import Phi44.Proofs.S1314.TwoGrad.ResponseFormRelation
import Phi44.Proofs.S1314.TwoGrad.WeakDomain
import Phi44.Proofs.S1314.TwoGrad.WeakLinear
import Phi44.Proofs.S12.OneForm.L2Calculus

/-!
# Energy of the response gradient

At line 5285 the corrector column relation identifies the action
of the one-form operator on the response gradient. Testing the
scalar equation with minus its generator then gives the energy.
-/

open Filter MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs.TwoGrad

variable {L : ℕ} [NeZero L]

private theorem gradient_of_response_generator (hIdent : ResponseIdentities.Stmt)
    {mass g r : ℝ} (hg : 0 < g) (hr : 0 < r)
    (A : ℝ → ℝ) (Z : ℝ → TorusField L → ℂ) (G : ℝ → TorusField L → TorusSite L → ℂ)
    (hResp : IsResponseFamily (torusGibbs L mass g) (wave 0) (waveCoeff 0) A Z G)
    (hX : IsWeakGrad (torusGibbs L mass g) (wave 0) (fun _ x => waveCoeff 0 x)) :
    let μ := torusGibbs L mass g
    let h (φ : TorusField L) :=
      -((((sqNorm μ (wave 0)).toReal⁻¹ : ℝ) : ℂ) * wave 0 φ -
         (((r ^ 2)⁻¹ : ℝ) : ℂ) * nonlinearResponse μ (wave 0) (Z r) φ)
    IsWeakGenerator μ (Z r) (G r) h ∧
      IsWeakGrad μ (fun φ => -h φ)
        (fun φ x => (A r : ℂ) * waveCoeff 0 x - (((r ^ 2)⁻¹ : ℝ) : ℂ) * G r φ x) := by
  intro μ h
  have hi := hIdent L mass g hg 0 A Z G hResp r hr
  have hA : A r = (sqNorm μ (wave 0)).toReal⁻¹ + (r ^ 2)⁻¹ * responseCoeff μ (wave 0) (Z r) :=
    hi.2.2.2.1
  refine ⟨by simpa only [h, μ, Complex.ofReal_inv, Complex.ofReal_pow] using hi.2.2.2.2.2, ?_⟩
  have he (u v : ℂ) :
      (A r : ℂ) * u + (-(((r ^ 2)⁻¹ : ℝ) : ℂ)) * v =
        (((sqNorm μ (wave 0)).toReal⁻¹ : ℝ) : ℂ) * u -
          (((r ^ 2)⁻¹ : ℝ) : ℂ) * (v - (responseCoeff μ (wave 0) (Z r) : ℂ) * u) := by
    rw [hA, Complex.ofReal_add, Complex.ofReal_mul]
    ring
  have hweak := weakGrad_lincomb hX (hResp r hr).2.1 (A r : ℂ) (-(((r ^ 2)⁻¹ : ℝ) : ℂ))
  have hh : (fun φ => (A r : ℂ) * wave 0 φ + (-(((r ^ 2)⁻¹ : ℝ) : ℂ)) * Z r φ) =
      fun φ => -h φ := by
    funext φ
    rw [he]
    simp only [h, neg_neg, nonlinearResponse]
  rw [hh] at hweak
  simpa only [neg_mul, sub_eq_add_neg] using hweak

/-- The linear combination of two response gradients has energy
equal to the squared norm of the generator of the combination. -/
public theorem response_linear_gradient_energy (hIdent : ResponseIdentities.Stmt)
    (hBridge : CorrectorResponseBridge.Stmt) {mass g : ℝ} (hg : 0 < g)
    (hD : HasGibbsDensity (gibbsEnergy L mass g))
    (hX : MemLp (wave (0 : TorusSite L)) 2 (torusGibbs L mass g))
    (A : ℝ → ℝ) (Z : ℝ → TorusField L → ℂ) (G : ℝ → TorusField L → TorusSite L → ℂ)
    (hResp : IsResponseFamily (torusGibbs L mass g) (wave 0) (waveCoeff 0) A Z G)
    {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    {N₁ N₂ : TorusField L → TorusSite L → ℂ}
    {U₁ U₂ : TorusSite L → TorusField L → TorusSite L → ℂ}
    (h₁ : IsCorrector (torusGibbs L mass g) mass g R N₁ U₁)
    (h₂ : IsCorrector (torusGibbs L mass g) mass g r N₂ U₂)
    (a b : ℂ) :
    let μ := torusGibbs L mass g
    let J (s : ℝ) (φ : TorusField L) :=
      -((((sqNorm μ (wave 0)).toReal⁻¹ : ℝ) : ℂ) * wave 0 φ -
         (((s ^ 2)⁻¹ : ℝ) : ℂ) * nonlinearResponse μ (wave 0) (Z s) φ)
    let h := fun φ => a * J R φ + b * J r φ
    let F := fun φ => a * Z R φ + b * Z r φ
    let GF := fun φ x => a * G R φ x + b * G r φ x
    IsWeakGenerator μ F GF h ∧ ∃ GG, HVecDomain μ GF GG ∧
      (hForm μ mass g GF GG GF GG).re = (sqNorm μ h).toReal := by
  intro μ J h F GF
  have _hp : IsProbabilityMeasure μ := hD.isProbabilityMeasure
  have hX' := weakGrad_wave 0 hX
  obtain ⟨hJR, hgradR⟩ := gradient_of_response_generator hIdent hg hR A Z G hResp hX'
  obtain ⟨hJr, hgradr⟩ := gradient_of_response_generator hIdent hg hr A Z G hResp hX'
  let dZ (s : ℝ) (φ : TorusField L) (x : TorusSite L) :=
    (A s : ℂ) * waveCoeff 0 x - (((s ^ 2)⁻¹ : ℝ) : ℂ) * G s φ x
  have hGR : IsWeakGrad μ (fun φ => -J R φ) (dZ R) := hgradR
  have hGr : IsWeakGrad μ (fun φ => -J r φ) (dZ r) := hgradr
  have hgen : IsWeakGenerator μ F GF h := weakGenerator_lincomb hJR hJr a b
  let dh (φ : TorusField L) (x : TorusSite L) := a * dZ R φ x + b * dZ r φ x
  have hdh : IsWeakGrad μ (fun φ => -h φ) dh := by
    simpa only [mul_neg, ← neg_add, h, dh] using weakGrad_lincomb hGR hGr a b
  obtain ⟨VR, hVR, hVR'⟩ := response_gradient_form hBridge hg hR hD (Z R) (G R) N₁ U₁ (hResp R hR) h₁
  obtain ⟨Vr, hVr, hVr'⟩ := response_gradient_form hBridge hg hr hD (Z r) (G r) N₂ U₂ (hResp r hr) h₂
  let GG (x : TorusSite L) (φ : TorusField L) (y : TorusSite L) := a * VR x φ y + b * Vr x φ y
  have hGG : HVecDomain μ GF GG := hVecDomain_lincomb hVR hVr a b
  refine ⟨hgen, GG, hGG, ?_⟩
  have hh : hForm μ mass g GF GG GF GG = l2InnerField μ GF dh := by
    calc
      _ = a * hForm μ mass g GF GG (G R) VR + b * hForm μ mass g GF GG (G r) Vr :=
        hForm_lincomb mass g hGG hVR hVr a b
      _ = a * l2InnerField μ GF (dZ R) + b * l2InnerField μ GF (dZ r) := by
        rw [show hForm μ mass g GF GG (G R) VR = l2InnerField μ GF (dZ R) from hVR' GF GG hGG,
          show hForm μ mass g GF GG (G r) Vr = l2InnerField μ GF (dZ r) from hVr' GF GG hGG]
      _ = _ := (l2InnerField_lincomb hgen.1.2.1 hGR.2.1 hGr.2.1 a b).symm
  have hs : l2InnerField μ dh GF = -l2Inner μ (fun φ => -h φ) h := hgen.2.2 _ _ hdh
  have he : l2InnerField μ GF dh = conj (l2InnerField μ dh GF) := by
    unfold l2InnerField
    rw [← integral_conj]
    apply integral_congr_ae
    exact ae_of_all _ fun φ => by simp [mul_comm]
  rw [hh, he, hs, Complex.conj_re]
  unfold l2Inner
  simp only [map_neg, neg_mul, integral_neg, neg_neg]
  have hval (φ : TorusField L) : conj (h φ) * h φ = (‖h φ‖ ^ 2 : ℝ) := by
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  simp_rw [hval, integral_complex_ofReal, Complex.ofReal_re]
  exact (OneForm.sqNormReal hgen.2.1).symm

end Phi44.Proofs.TwoGrad
