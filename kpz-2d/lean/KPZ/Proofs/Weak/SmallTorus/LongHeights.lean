module

public import KPZ.Statements.Weak.SmallTorus
public import KPZ.Statements.Sec08.Tails
import KPZ.Proofs.Sec08.Rough.Core
import KPZ.Proofs.Sec08.Rough.Height
import KPZ.Proofs.Sec08.Rough.Moments
import KPZ.Proofs.Sec08.Rough.Ratio
import KPZ.Proofs.Foundations.Measurability
import KPZ.Proofs.Foundations.NoiseLaws.NoiseIndependence
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Common.Independence
import KPZ.Proofs.Weak.SmallTorus.NoiseOneInterval
import KPZ.Proofs.Closed.ConcavityTailsPartHeight

/-!
# Paper 1, Lemma A.6 on tori of side at least one

Copies of `KPZ.Rough.log_ratio_sq` (`lean/KPZ/Proofs/Sec08/Rough/Ratio.lean:63-140`) and
`KPZ.roughBounds_of` (`lean/KPZ/Proofs/Sec08/Rough.lean:37-65`) for tori of side `1 ≤ l` in place
of `8 ≤ l`, in the namespace `KPZ.Rough.SmallTorus`, for paper 1, Lemma A.6 (`l.rough`). The side
enters only through Lemma 8.5, here `KPZ.Weak.NoiseOneInterval.Stmt` (paper 1, Lemma A.5 for
`1 ≤ l`) in place of `KPZ.Removal.partRatio.Stmt`; the other ingredient,
`KPZ.ConcavityTails.partHeight.Stmt` (Lemma 8.2 of the original paper), has no restriction on `l`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Rough.SmallTorus

/-- **Second moment of the log ratio of one removal.** -/
public theorem log_ratio_sq (h1 : KPZ.Weak.NoiseOneInterval.Stmt) (η : Mollifier) (C₀ : ℝ)
    (hC₀ : 1 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d v : ℝ), Window C₀ d v → ∀ l : ℝ≥0∞, 1 ≤ l → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ (I : Set ℝ) (s t : ℝ), s < t → MeasurableSet I → Bornology.IsBounded I → ∀ x y : Plane,
    ∀ a b : ℝ, s ≤ a → a < b → b ≤ t → b - a ≤ 4 →
      ∫⁻ ω, ENNReal.ofReal ((Real.log (mass η d v ξ I s t
            (Kernel.const Ω (Measure.dirac (x, y))) ω).toReal -
          Real.log (mass η d v ξ (I \ middleHalf a b) s t
            (Kernel.const Ω (Measure.dirac (x, y))) ω).toReal) ^ 2) ∂P ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, hmain⟩ := h1 η C₀ hC₀ 1 one_pos
  refine ⟨2 * C + 2, by positivity, ?_⟩
  intro d v hw l hl8 hdl Ω mΩ P _ ξ hξ I s t hst hI hIb x y a b has hab hbt hba
  have hξw := hξ.toIsWhiteNoise
  have hmeasI := det_mass_facts (η := η) hw.d_pos hw.v_pos.le hdl hξw hI hst (x, y)
  have hmh : MeasurableSet (middleHalf a b) := measurableSet_Icc
  have hmeasI' := det_mass_facts (η := η) hw.d_pos hw.v_pos.le hdl hξw (hI.diff hmh) hst (x, y)
  have hle : ∀ S : Set (ℝ × Plane), noiseSigma ξ S ≤ mΩ := fun S =>
    KPZ.Foundations.Regional.noiseSigma_le hξw
  let 𝓗 : {m : MeasurableSpace Ω // m ≤ mΩ} :=
    ⟨noiseSigma ξ ((Set.Icc a b)ᶜ ×ˢ Set.univ), hle _⟩
  have hind : Indep 𝓗.1 (noiseSigma ξ (Set.Icc a b ×ˢ Set.univ)) P := by
    refine KPZ.indep_noiseSigma hξw ?_
    rw [← Set.inter_prod, Set.compl_inter_self]
    simp
  have key := hmain d v hw l hl8 hdl Ω P ξ hξ I s t hst hI hIb (Kernel.const Ω (Measure.dirac (x, y)))
    inferInstance a b has hab hbt hba 𝓗 measurable_const le_rfl hind 1 (Or.inl rfl)
    (by
      filter_upwards [hmeasI.2.2.1] with ω hω
      rw [← mass_eq_pathMass]
      exact ⟨(hmeasI.2.1 ω).ne', hω⟩)
    (by
      filter_upwards [hmeasI'.2.2.1] with ω hω
      rw [← mass_eq_pathMass]
      exact ⟨(hmeasI'.2.1 ω).ne', hω⟩) Set.univ MeasurableSet.univ
  simp only [← mass_eq_pathMass, Measure.restrict_univ, measure_univ, mul_one] at key
  have hpt : ∀ᵐ ω ∂P, ENNReal.ofReal ((Real.log (mass η d v ξ I s t
            (Kernel.const Ω (Measure.dirac (x, y))) ω).toReal -
          Real.log (mass η d v ξ (I \ middleHalf a b) s t
            (Kernel.const Ω (Measure.dirac (x, y))) ω).toReal) ^ 2) ≤
      2 + 2 * ((mass η d v ξ I s t (Kernel.const Ω (Measure.dirac (x, y))) ω /
            mass η d v ξ (I \ middleHalf a b) s t (Kernel.const Ω (Measure.dirac (x, y))) ω) ^
              (2 : ℝ) +
          (mass η d v ξ I s t (Kernel.const Ω (Measure.dirac (x, y))) ω /
            mass η d v ξ (I \ middleHalf a b) s t (Kernel.const Ω (Measure.dirac (x, y))) ω) ^
              (-(1 : ℝ))) := by
    filter_upwards [hmeasI.2.2.1, hmeasI'.2.2.1] with ω hω hω'
    set M := mass η d v ξ I s t (Kernel.const Ω (Measure.dirac (x, y))) ω
    set M' := mass η d v ξ (I \ middleHalf a b) s t
      (Kernel.const Ω (Measure.dirac (x, y))) ω
    have hm : 0 < M.toReal := ENNReal.toReal_pos (hmeasI.2.1 ω).ne' hω
    have hm' : 0 < M'.toReal := ENNReal.toReal_pos (hmeasI'.2.1 ω).ne' hω'
    have hu : 0 < M.toReal / M'.toReal := div_pos hm hm'
    have hdiv : M / M' = ENNReal.ofReal (M.toReal / M'.toReal) := by
      rw [ENNReal.ofReal_div_of_pos hm', ENNReal.ofReal_toReal hω, ENNReal.ofReal_toReal hω']
    rw [hdiv, ENNReal.ofReal_rpow_of_nonneg hu.le (by norm_num),
      ENNReal.ofReal_rpow_of_pos hu, Real.rpow_two, Real.rpow_neg_one,
      ← Real.log_div hm.ne' hm'.ne']
    set u := M.toReal / M'.toReal
    have h2 := sq_log_le hu
    have h3 : u ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg (u - 1)]
    calc ENNReal.ofReal (Real.log u ^ 2) ≤ ENNReal.ofReal (2 + 2 * (u ^ 2 + u⁻¹)) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ = 2 + 2 * (ENNReal.ofReal (u ^ 2) + ENNReal.ofReal u⁻¹) := by
          rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_ofNat]
  calc _ ≤ ∫⁻ ω, (2 + 2 * ((mass η d v ξ I s t (Kernel.const Ω (Measure.dirac (x, y))) ω /
            mass η d v ξ (I \ middleHalf a b) s t (Kernel.const Ω (Measure.dirac (x, y))) ω) ^
              (2 : ℝ) +
          (mass η d v ξ I s t (Kernel.const Ω (Measure.dirac (x, y))) ω /
            mass η d v ξ (I \ middleHalf a b) s t (Kernel.const Ω (Measure.dirac (x, y))) ω) ^
              (-(1 : ℝ)))) ∂P := lintegral_mono_ae hpt
    _ ≤ ENNReal.ofReal (2 * C + 2) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ (by norm_num), ENNReal.ofReal_add (by positivity) (by norm_num),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, add_comm]
        gcongr

/-- **Lemma 8.6** for `1 ≤ l`, from Lemma A.5 for `1 ≤ l` and Lemma 8.2 (the height). -/
public theorem roughBounds_of (h1 : KPZ.Weak.NoiseOneInterval.Stmt)
    (h2 : KPZ.ConcavityTails.partHeight.Stmt) : KPZ.Weak.LongHeights.Stmt := by
  intro η C₀ hC₀
  obtain ⟨C₁, hC₁, hlog⟩ := log_ratio_sq h1 η C₀ hC₀
  obtain ⟨C₂, c₂, hC₂, hc₂, hh2⟩ := h2
  refine ⟨1 + C₁, fun p => (1 + Real.sqrt (2 * C₁)) * max p 1 / c₂ * C₂ ^ (1 / max p 1),
    by positivity, fun p => by positivity, ?_⟩
  intro d v hw l hl8 hdl Ω _ P _ ξ hξ s t hst x y
  have hst' : s < t := by linarith
  have core := Rough.rough_core hw.d_pos hw.v_pos.le hdl hξ hst x y hC₁ fun I a b hI hIb has hab
    hbt hba => hlog d v hw l hl8 hdl Ω P ξ hξ I s t hst' hI hIb x y a b has hab hbt hba
  obtain ⟨hlow, hup, hA⟩ := core
  refine ⟨by linarith, hup, fun p hp => ?_⟩
  obtain ⟨-, hexp, -⟩ := hh2 η d v l hw.d_pos hw.v_pos hdl Ω P ξ hξ s t hst x y
  set F := twoEndedHeight η d v ξ s t x y with hF
  have hApos : 0 < twoEndedGrowthSize η d v P ξ (t - s) := by
    unfold twoEndedGrowthSize; positivity
  have hX : Measurable fun ω => F ω - ∫ ω', F ω' ∂P :=
    (Rough.measurable_height hw.d_pos hw.v_pos.le hdl hξ.toIsWhiteNoise hst x y).sub
      measurable_const
  have hmom := Rough.eLpNorm_le_of_exp_moment hX hApos hc₂ hC₂ hexp hp
  refine hmom.trans (ENNReal.ofReal_le_ofReal ?_)
  beta_reduce
  rw [max_eq_left hp]
  have hs : 0 ≤ Real.sqrt (t - s) := Real.sqrt_nonneg _
  calc twoEndedGrowthSize η d v P ξ (t - s) * p / c₂ * C₂ ^ (1 / p)
      ≤ (1 + Real.sqrt (2 * C₁)) * Real.sqrt (t - s) * p / c₂ * C₂ ^ (1 / p) := by gcongr
    _ = (1 + Real.sqrt (2 * C₁)) * p / c₂ * C₂ ^ (1 / p) * Real.sqrt (t - s) := by ring

end KPZ.Rough.SmallTorus

namespace KPZ.Weak

/-- **Lemma A.6 of paper 1** (`l.rough`) on every torus of side `l ≥ 1`. -/
public theorem longHeights : LongHeights.Stmt :=
  KPZ.Rough.SmallTorus.roughBounds_of noiseOneInterval KPZ.concavityTails_partHeight

end KPZ.Weak
