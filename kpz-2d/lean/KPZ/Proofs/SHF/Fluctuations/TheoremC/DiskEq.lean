module

public import KPZ.Statements.SHF.Fluctuations
import KPZ.Proofs.SHF.Fluctuations.DiskMass
import KPZ.Proofs.SHF.Fluctuations.DiskMass.Upper
import KPZ.Proofs.SHF.Fluctuations.TheoremC.DiskGauss
import KPZ.Proofs.SHF.Fluctuations.TheoremC.PartC

/-!
# Theorem C(e): the bounds on the mass of a disk for the equation

Lemma 6.2 (`KPZ.SHF.diskMass`) and the Gaussian left tail (`gauss_left_tail` with
`σ = max(1, C(2,d)) A_v(T)`, `paper-shf/sections/06-fluctuations.tex:166-176`), at strength
`v ≤ 1` and cutoff `refCutoff v`, for `T ≥ T₁(d)`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF.PartEProof

/-- **The bounds for the equation.** -/
theorem disk_eq_bounds (η : Mollifier) : ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 0 < d →
    ∃ T₁ Cd s : ℝ, 0 < T₁ ∧ 0 < Cd ∧ 1 ≤ s ∧ ∃ Cpd : ℝ → ℝ, (∀ p, 0 < Cpd p) ∧
    ∀ v : ℝ, 0 < v → v ≤ 1 →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ T : ℝ, T₁ ≤ T →
      (∀ p : ℝ, 1 ≤ p →
        eLpNorm (fun ω => diskLog (kernelFlow η (refCutoff v) v ξ) T (d * Real.sqrt T) ω -
          velocity η (refCutoff v) v P ξ * T) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (Cpd p * twoEndedGrowthSize η (refCutoff v) v P ξ T)) ∧
      (∀ z : ℝ, 0 ≤ z →
        ENNReal.ofReal (Real.exp (-C * (1 + z) ^ 2) / 2) ≤
          P {ω | velocity η (refCutoff v) v P ξ * T +
            z * twoEndedGrowthSize η (refCutoff v) v P ξ (T - 1 / 2) - 2 * Real.log T -
              C * (1 + z) ^ 2 - Cd ≤
            diskLog (kernelFlow η (refCutoff v) v ξ) T (d * Real.sqrt T) ω}) ∧
      (∀ x : ℝ, 0 ≤ x →
        P {ω | diskLog (kernelFlow η (refCutoff v) v ξ) T (d * Real.sqrt T) ω ≤
          velocity η (refCutoff v) v P ξ * T - x * twoEndedGrowthSize η (refCutoff v) v P ξ T} ≤
          ENNReal.ofReal (100 * Real.exp (-(x / s) ^ 2 / 100))) := by
  obtain ⟨C, hC, Cp, -, h⟩ := diskMass η
  refine ⟨C, hC, fun d hd => ?_⟩
  obtain ⟨T₁, Cd, hCd, Cpd, hCpd, h'⟩ := h d hd
  refine ⟨max T₁ 1, Cd, max 1 (Cpd 2), by positivity, hCd, le_max_left _ _, Cpd, hCpd, ?_⟩
  intro v hv hv1 Ω _ P _ ξ hξ T hT
  have hT0 : 0 < T := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hT)
  have hh := h' v hv hv1 Ω P ξ hξ T ((le_max_left _ _).trans hT)
  dsimp only at hh
  obtain ⟨hlp, hhigh⟩ := hh
  refine ⟨fun p hp => (hlp p hp).1, hhigh, fun x hx => ?_⟩
  have hwn := hξ.toIsWhiteNoise
  have hε : 0 < refCutoff v := Real.exp_pos _
  set γ := velocity η (refCutoff v) v P ξ
  set A := twoEndedGrowthSize η (refCutoff v) v P ξ T with hAdef
  have hA : 1 ≤ A := Transfer.one_le_twoEndedGrowthSize η _ _ P ξ T
  set s := max 1 (Cpd 2) with hs
  have hs1 : 1 ≤ s := le_max_left _ _
  have hq : 0 < d * Real.sqrt T := mul_pos hd (Real.sqrt_pos.2 hT0)
  set D := fun ω => diskLog (kernelFlow η (refCutoff v) v ξ) T (d * Real.sqrt T) ω with hDdef
  have hDm : Measurable D := by
    simp only [hDdef, diskLog]
    exact Real.measurable_log.comp (ENNReal.measurable_toReal.comp
      (DiskMassProof.measurable_disk η hwn hε hv.le hT0 _))
  obtain ⟨g, hg, hcdf⟩ := disk_normalScore η hξ hε hv hT0 hq
  have hσ : 0 < s * A := by positivity
  -- the second moment
  have h2 : ∫⁻ ω, ENNReal.ofReal ((D ω - γ * T) ^ 2) ∂P ≤ ENNReal.ofReal ((s * A) ^ 2) := by
    have hl := (hlp 2 (by norm_num)).1
    have hl' : eLpNorm (fun ω => D ω - γ * T) (ENNReal.ofReal 2) P ≤ ENNReal.ofReal (s * A) :=
      hl.trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_right _ _))
    rw [TheoremCProof.eLpNorm_le_iff ((hDm.sub_const _).aestronglyMeasurable)
      (by norm_num)] at hl'
    rw [ENNReal.ofReal_rpow_of_nonneg hσ.le (by norm_num)] at hl'
    simp only [Real.rpow_two, sq_abs] at hl'
    exact hl'
  have ht := gauss_left_tail hDm hg hcdf hσ h2 (x := x / s) (by positivity)
  have he : x / s * (s * A) = x * A := by field_simp
  rw [he] at ht
  exact ht

end KPZ.SHF.PartEProof
