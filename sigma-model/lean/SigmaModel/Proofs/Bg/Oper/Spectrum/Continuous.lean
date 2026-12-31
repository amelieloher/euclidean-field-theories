module

public import SigmaModel.Statements.Bg.Oper.Spectrum
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Continuous calculus on the unit resolvent interval

The continuous calculus used to construct `SpectrumResolventMeasure`,
`SpectrumResolventPairing`, and `SpectrumCalculus` (L217–L226).
-/

public section

noncomputable section

namespace SigmaModel.Bg.Spectrum

open RCLike

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

local notation "I" => ResolventInterval
local notation "End" => E →L[ℂ] E

theorem real_spectrum_subset {R : End} (hR : R.IsPositive) (hn : ‖R‖ ≤ 1) :
    spectrum ℝ R ⊆ Set.Icc 0 1 := by
  intro x hx
  refine ⟨spectrum_nonneg_of_nonneg (ContinuousLinearMap.nonneg_iff_isPositive.mpr hR) hx, ?_⟩
  have hb := spectrum.subset_closedBall_norm_mul (𝕜 := ℝ) R hx
  rw [Metric.mem_closedBall, dist_zero_right] at hb
  have he : ‖R‖ * ‖(1 : End)‖ ≤ 1 := by
    calc
      _ ≤ ‖R‖ * 1 := mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)
      _ ≤ 1 := by rwa [mul_one]
  exact (Real.le_norm_self x).trans (hb.trans he)

/-- The real continuous functional calculus on the common interval. -/
@[expose] def realContinuousCalc {R : End} (hR : R.IsPositive) (hn : ‖R‖ ≤ 1) :
    C(I, ℝ) →⋆ₐ[ℝ] End :=
  cfcHomSuperset hR.isSelfAdjoint (real_spectrum_subset hR hn)

theorem realContinuousCalc_eq_cfc {R : End} (hR : R.IsPositive) (hn : ‖R‖ ≤ 1)
    (h : ℝ → ℝ) (hh : ContinuousOn h (Set.Icc 0 1)) :
    realContinuousCalc hR hn ⟨fun x => h x.val, hh.domRestrict⟩ = cfc h R := by
  rw [cfc_apply (ha := hR.isSelfAdjoint) (hf := hh.mono (real_spectrum_subset hR hn))]
  rfl

private def spectralRe {R : End} (hR : R.IsPositive) (hn : ‖R‖ ≤ 1) :
    C(spectrum ℂ R, I) :=
  ⟨fun z => ⟨z.val.re, real_spectrum_subset hR hn
      (hR.isSelfAdjoint.spectrumRestricts.apply_mem z.property)⟩,
    (Complex.continuous_re.comp continuous_subtype_val).subtype_mk _⟩

/-- The complex continuous functional calculus on the common interval. -/
def complexContinuousCalc {R : End} (hR : R.IsPositive) (hn : ‖R‖ ≤ 1) :
    C(I, ℂ) →⋆ₐ[ℂ] End :=
  (cfcHom hR.isSelfAdjoint.isStarNormal).comp
    (ContinuousMap.compStarAlgHom' ℂ ℂ (spectralRe hR hn))

/-- The complex-valued coordinate on the interval. -/
@[expose] def intervalCoordinate : C(I, ℂ) :=
  ⟨fun x => (x.val : ℂ), Complex.continuous_ofReal.comp continuous_subtype_val⟩

theorem complexContinuousCalc_coordinate {R : End} (hR : R.IsPositive) (hn : ‖R‖ ≤ 1) :
    complexContinuousCalc hR hn intervalCoordinate = R := by
  refine Eq.trans ?_ (cfcHom_id (R := ℂ) hR.isSelfAdjoint.isStarNormal)
  apply congrArg (cfcHom hR.isSelfAdjoint.isStarNormal)
  ext z
  exact hR.isSelfAdjoint.spectrumRestricts.rightInvOn z.property

theorem complexContinuousCalc_ofReal {R : End} (hR : R.IsPositive) (hn : ‖R‖ ≤ 1)
    (h : C(I, ℝ)) :
    complexContinuousCalc hR hn
      ⟨fun x => (h x : ℂ), Complex.continuous_ofReal.comp h.continuous⟩ =
        realContinuousCalc hR hn h := by
  unfold realContinuousCalc cfcHomSuperset complexContinuousCalc
  rw [cfcHom_real_eq_restrict]
  rfl

end SigmaModel.Bg.Spectrum
