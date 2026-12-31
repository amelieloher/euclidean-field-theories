module

public import SigmaModel.Proofs.Bg.Oper.Spectrum.Continuous
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Topology.TietzeExtension

/-!
# Scalar measures of the unit resolvent

The scalar measures for `SpectrumResolventMeasure` and `SpectrumResolventPairing`
(L217–L226). The Riesz functional follows the formalization of the four-dimensional model,
`archive/v1/Phi44/Spectral/Measure.lean`.
-/

public section

noncomputable section

namespace SigmaModel.Bg.Spectrum

open MeasureTheory RCLike
open scoped InnerProductSpace CompactlySupported ENNReal

local notation "I" => ResolventInterval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Continuous spectral data on `[0,1]`, prior to testing the atom at zero. -/
structure CompactSpectrum (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] where
  resolvent : E →L[ℂ] E
  positive : resolvent.IsPositive
  contraction : ‖resolvent‖ ≤ 1
  measure : E → Measure I
  mass : ∀ f, measure f Set.univ = ENNReal.ofReal (‖f‖ ^ 2)
  integral_real : ∀ (f : E) (h : C(I, ℝ)),
    (∫ x, h x ∂measure f) = re ⟪f, realContinuousCalc positive contraction h f⟫_ℂ

instance (S : CompactSpectrum E) (f : E) : IsFiniteMeasure (S.measure f) :=
  ⟨by rw [S.mass]; exact ENNReal.ofReal_lt_top⟩

/-- Continuous complex calculus associated to the data. -/
@[expose] def CompactSpectrum.continuousCalc (S : CompactSpectrum E) : C(I, ℂ) →⋆ₐ[ℂ] (E →L[ℂ] E) :=
  complexContinuousCalc S.positive S.contraction

theorem CompactSpectrum.continuousCalc_coordinate (S : CompactSpectrum E) :
    S.continuousCalc intervalCoordinate = S.resolvent :=
  complexContinuousCalc_coordinate S.positive S.contraction

/-- The positive functional representing the real diagonal of the resolvent calculus. -/
@[expose] def rieszFunctional {R : E →L[ℂ] E} (hR : R.IsPositive) (hn : ‖R‖ ≤ 1)
    (f : E) : C_c(I, ℝ) →ₚ[ℝ] ℝ where
  toFun g := re ⟪f, realContinuousCalc hR hn g.toContinuousMap f⟫_ℂ
  map_add' g h := by
    change re ⟪f, realContinuousCalc hR hn (g.toContinuousMap + h.toContinuousMap) f⟫_ℂ = _
    rw [map_add, add_apply, inner_add_right, map_add]
  map_smul' c g := by
    change re ⟪f, realContinuousCalc hR hn (c • g.toContinuousMap) f⟫_ℂ = _
    rw [map_smul, smul_apply]
    have he : ⟪f, (c : ℂ) • realContinuousCalc hR hn g.toContinuousMap f⟫_ℂ =
        (c : ℂ) * ⟪f, realContinuousCalc hR hn g.toContinuousMap f⟫_ℂ :=
      inner_smul_right ..
    exact (congrArg (re (K := ℂ)) he).trans (RCLike.re_ofReal_mul ..)
  monotone' g h hgh := by
    let k : C(I, ℝ) := h.toContinuousMap - g.toContinuousMap
    have hk : 0 ≤ k := fun x => sub_nonneg.mpr (hgh x)
    have hp : 0 ≤ realContinuousCalc hR hn k := by
      unfold realContinuousCalc cfcHomSuperset
      refine (cfcHom_nonneg_iff hR.isSelfAdjoint).2 ?_
      exact fun x => hk ⟨x, real_spectrum_subset hR hn x.property⟩
    have he := (ContinuousLinearMap.nonneg_iff_isPositive.mp hp).re_inner_nonneg_right f
    dsimp only [k] at he
    rw [map_sub, sub_apply, inner_sub_right, map_sub] at he
    exact sub_nonneg.mp he

theorem riesz_integral {R : E →L[ℂ] E} (hR : R.IsPositive) (hn : ‖R‖ ≤ 1)
    (f : E) (h : C(I, ℝ)) :
    (∫ x, h x ∂RealRMK.rieszMeasure (rieszFunctional hR hn f)) =
      re ⟪f, realContinuousCalc hR hn h f⟫_ℂ :=
  RealRMK.integral_rieszMeasure (Λ := rieszFunctional hR hn f)
    ⟨h, HasCompactSupport.of_compactSpace _⟩

theorem riesz_mass {R : E →L[ℂ] E} (hR : R.IsPositive) (hn : ‖R‖ ≤ 1)
    (f : E) : RealRMK.rieszMeasure (rieszFunctional hR hn f) Set.univ =
      ENNReal.ofReal (‖f‖ ^ 2) := by
  have ht := riesz_integral hR hn f 1
  simp only [ContinuousMap.one_apply, integral_const, smul_eq_mul, mul_one, map_one,
    one_apply_eq_self, inner_self_eq_norm_sq] at ht
  rw [← ht, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Riesz–Markov data for a positive contraction. -/
@[expose] def CompactSpectrum.ofResolvent {R : E →L[ℂ] E} (hR : R.IsPositive) (hn : ‖R‖ ≤ 1) :
    CompactSpectrum E where
  resolvent := R
  positive := hR
  contraction := hn
  measure f := RealRMK.rieszMeasure (rieszFunctional hR hn f)
  mass := riesz_mass hR hn
  integral_real := riesz_integral hR hn

/-- The diagonal integral hypothesis determines all continuous test integrals on the interval. -/
theorem IsResolventMeasure.integral_interval {R : E →L[ℂ] E} {f : E} {ν : Measure I}
    (hν : IsResolventMeasure R f ν) (hR : R.IsPositive) (hn : ‖R‖ ≤ 1) (h : C(I, ℝ)) :
    (∫ x, h x ∂ν) = re ⟪f, realContinuousCalc hR hn h f⟫_ℂ := by
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq isClosed_Icc h
  subst h
  change (∫ x : I, g x.val ∂ν) = re ⟪f, realContinuousCalc hR hn
    ⟨fun x => g x.val, g.continuous.continuousOn.domRestrict⟩ f⟫_ℂ
  rw [realContinuousCalc_eq_cfc hR hn g g.continuous.continuousOn]
  exact hν.integral_continuous g g.continuous.continuousOn

/-- Regard supplied scalar measures as continuous spectral data. -/
@[expose] def CompactSpectrum.ofMeasures {R : E →L[ℂ] E} (hR : R.IsPositive) (hn : ‖R‖ ≤ 1)
    (ν : E → Measure I) (hν : ∀ f, IsResolventMeasure R f (ν f)) : CompactSpectrum E where
  resolvent := R
  positive := hR
  contraction := hn
  measure := ν
  mass f := (hν f).mass
  integral_real f := (hν f).integral_interval hR hn

theorem CompactSpectrum.unique_measure (S : CompactSpectrum E) (f : E) {ν : Measure I}
    (hν : IsResolventMeasure S.resolvent f ν) : ν = S.measure f := by
  let : IsFiniteMeasure ν := ⟨by rw [hν.mass]; exact ENNReal.ofReal_lt_top⟩
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro h
  exact (hν.integral_interval S.positive S.contraction h.toContinuousMap).trans
    (S.integral_real f h.toContinuousMap).symm

end SigmaModel.Bg.Spectrum
