module

public import Phi44.Proofs.S1314.Cubic.SectorResolvent
public import Phi44.Proofs.S1314.Cubic.ScoreSymmetry
public import Phi44.Proofs.S1314.Cubic.ProjectionCoefficient

/-!
# The reference Wick resolvent under the interacting law

Its full weak generator is the Gaussian generator minus the
nonlinear score paired with its gradient. Projecting it to the
orthogonal sector gives the datum in line 4804.
-/

open Matrix MeasureTheory Finset Complex
open scoped Matrix ENNReal ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

/-- At zero momentum the Wick polynomial, under the interacting
law, solves the projected equation with its score correction. -/
public theorem cubic_interacting_reference_form {b : ℕ} [NeZero b] (m : ℕ) {ν t u : ℝ}
    (hC : (refCov b m N ν t).PosDef) (hu : 0 < u)
    {H : TorusField N → ℝ} (hH : ContDiff ℝ ∞ H)
    [IsFiniteMeasure (gibbsLaw H)]
    (hmom : ∀ i : TorusSite N, ∀ n : ℕ, MemLp (fun φ => φ i) n (gibbsLaw H))
    {L : ℝ} (hL : ∀ φ, ‖iteratedFDeriv ℝ 2 H φ‖ ≤ L)
    {Gᵧ : TorusField N → TorusSite N → ℂ} {LY : TorusField N → ℂ}
    (hY : IsWeakGenerator (gibbsLaw H) (wave (0 : TorusSite N)) Gᵧ LY)
    (hYpos : 0 < (sqNorm (gibbsLaw H) (wave (0 : TorusSite N))).toReal)
    (hS : ∀ a (φ : TorusField N), cubicReferenceSolution b m N ν t u (fun x => φ (x + a)) =
      cubicReferenceSolution b m N ν t u φ) :
    let μ := gibbsLaw H
    let Y := wave (0 : TorusSite N)
    let F (φ : TorusField N) := (cubicReferenceSolution b m N ν t u φ : ℂ)
    let G (φ : TorusField N) (i : TorusSite N) := (sitePartial i (cubicReferenceSolution b m N ν t u) φ : ℂ)
    let Z (φ : TorusField N) := (cubicScoreCorrection (refCov b m N ν t)⁻¹ H
      (cubicReferenceSolution b m N ν t u) φ : ℂ)
    let a := cubicProjCoeff μ Y F
    IsWeakGrad μ F G ∧
    IsFormResolvent μ (sectorPerp μ (0 : TorusSite N)) u
      (perpPart μ Y (wickCube b m N ν t 0 + Z + a • LY)) (perpPart μ Y F) (G - a • Gᵧ) := by
  intro μ Y F G Z a
  let f := cubicReferenceSolution b m N ν t u
  let J (φ : TorusField N) : ℂ :=
    ((∑ i, (sitePartial i (sitePartial i f) φ - sitePartial i H φ * sitePartial i f φ) : ℝ) : ℂ)
  obtain ⟨B, hB, hscore⟩ := cubic_score_linear_growth H hH hL
  obtain ⟨h₁, h₂⟩ := cubic_referenceKernel_symmetric m hC hu
  have hf : IsWeakGenerator μ F G J := cubic_wickTensor_weakGenerator H hH hmom hB hscore (refCov b m N ν t)
    (cubicReferenceKernel b m N ν t u) h₁ h₂
  have hfS : InSector μ (0 : TorusSite N) F := by
    intro x
    refine ae_of_all _ fun φ => ?_
    have he := hS (-x) φ
    change (f (fun i => φ (i - x)) : ℂ) = exp (wavePhase (0 : TorusSite N) x * I) * (f φ : ℂ)
    simpa [wavePhase, sub_eq_add_neg] using congrArg Complex.ofReal he
  have hYS : InSector μ (0 : TorusSite N) Y := by
    intro x
    refine ae_of_all _ fun φ => ?_
    simpa [Y, wave, waveCoeff, wavePhase, torusShiftField, sub_eq_add_neg] using
      Equiv.sum_comp (Equiv.addRight (-x)) (fun k => ((N : ℂ) ^ 2)⁻¹ * (φ k : ℂ))
  have hz (φ : TorusField N) :
      (wickCube b m N ν t 0 + Z) φ = (u : ℂ) * F φ - J φ := by
    rw [Pi.add_apply, ← cubic_referenceSolution_equation m hC hu φ]
    change ((∑ i, (((refCov b m N ν t)⁻¹ *ᵥ φ) i * sitePartial i f φ -
      sitePartial i (sitePartial i f) φ)) + u * f φ : ℝ) + Z φ = (u : ℂ) * F φ - J φ
    simp only [Z, F, J, cubicScoreCorrection, cubicScore, f, ofReal_sum, ofReal_sub, ofReal_add, ofReal_mul,
      Finset.sum_sub_distrib, sub_mul]
    let U (i : TorusSite N) : ℂ := (((refCov b m N ν t)⁻¹ *ᵥ φ) i : ℝ) *
      (sitePartial i f φ : ℝ)
    let V (i : TorusSite N) : ℂ := (sitePartial i H φ : ℝ) * (sitePartial i f φ : ℝ)
    let W (i : TorusSite N) : ℂ := sitePartial i (sitePartial i f) φ
    change (∑ i, U i) - (∑ i, W i) + (u : ℂ) * (f φ : ℂ) +
        ((∑ i, V i) - (∑ i, U i)) = (u : ℂ) * (f φ : ℂ) - ((∑ i, W i) - (∑ i, V i))
    ring
  exact ⟨hf.1, cubic_projected_form_resolvent 0 hf hY hfS hYS hYpos hz⟩

end Phi44.Proofs
