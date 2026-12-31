module

public import KPZ.Statements.Sec08.Removal
import KPZ.Proofs.Sec08.Rough.Ratio
import KPZ.Proofs.Foundations.Measurability
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Common.Independence

/-!
# Lemma 8.7: the exponential moment of one removal

In the proof of Lemma 8.7: "Under (8.1), Lemma 8.5 gives `E[e^{|log Ξ_j|}] ≤ C`." From
`Removal.partRatio` (with `p = 1`), for the deterministic end point law `δ_{(x,y)}` and the
removal of the middle half of an interval `[a, b]` of length at most four, we bound
`E[exp |log M^I - log M^{I \ J₀}|]` by `1 + C`, using `e^{|log u|} ≤ 1 + u² + u⁻¹`. The
independence needed by `Removal.partRatio` is the independence of the noise on disjoint regions,
and the masses are measurable, positive and almost surely finite by `Foundations.MassMeanOne`
(as in `KPZ.Rough.log_ratio_sq`, whose proof this follows).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.CutBounds

/-- `e^{|log u|} ≤ 1 + u² + u⁻¹` for `u > 0`. -/
theorem exp_abs_log_le {u : ℝ} (hu : 0 < u) : Real.exp |Real.log u| ≤ 1 + (u ^ 2 + u⁻¹) := by
  have hi : 0 ≤ u⁻¹ := (inv_pos.2 hu).le
  rcases le_total 0 (Real.log u) with h | h
  · rw [abs_of_nonneg h, Real.exp_log hu]
    nlinarith [sq_nonneg (u - 1)]
  · rw [abs_of_nonpos h, Real.exp_neg, Real.exp_log hu]
    nlinarith [sq_nonneg u]

/-- **Exponential moment of one removal.** -/
theorem exp_log_ratio (h1 : Removal.partRatio.Stmt) (η : Mollifier) (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d v : ℝ), Window C₀ d v → ∀ l : ℝ≥0∞, 8 ≤ l → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ (I : Set ℝ) (s t : ℝ), s < t → MeasurableSet I → Bornology.IsBounded I → ∀ x y : Plane,
    ∀ a b : ℝ, s ≤ a → a < b → b ≤ t → b - a ≤ 4 →
      ∫⁻ ω, ENNReal.ofReal (Real.exp |Real.log (mass η d v ξ I s t
            (Kernel.const Ω (Measure.dirac (x, y))) ω).toReal -
          Real.log (mass η d v ξ (I \ middleHalf a b) s t
            (Kernel.const Ω (Measure.dirac (x, y))) ω).toReal|) ∂P ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, hmain⟩ := h1 η C₀ hC₀ 1 one_pos
  refine ⟨C + 1, by positivity, ?_⟩
  intro d v hw l hl8 hdl Ω mΩ P _ ξ hξ I s t hst hI hIb x y a b has hab hbt hba
  have hξw := hξ.toIsWhiteNoise
  have hmeasI := Rough.det_mass_facts (η := η) hw.d_pos hw.v_pos.le hdl hξw hI hst (x, y)
  have hmh : MeasurableSet (middleHalf a b) := measurableSet_Icc
  have hmeasI' := Rough.det_mass_facts (η := η) hw.d_pos hw.v_pos.le hdl hξw (hI.diff hmh) hst
    (x, y)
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
  have hpt : ∀ᵐ ω ∂P, ENNReal.ofReal (Real.exp |Real.log (mass η d v ξ I s t
            (Kernel.const Ω (Measure.dirac (x, y))) ω).toReal -
          Real.log (mass η d v ξ (I \ middleHalf a b) s t
            (Kernel.const Ω (Measure.dirac (x, y))) ω).toReal|) ≤
      1 + ((mass η d v ξ I s t (Kernel.const Ω (Measure.dirac (x, y))) ω /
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
    calc ENNReal.ofReal (Real.exp |Real.log u|) ≤ ENNReal.ofReal (1 + (u ^ 2 + u⁻¹)) :=
          ENNReal.ofReal_le_ofReal (exp_abs_log_le hu)
      _ = 1 + (ENNReal.ofReal (u ^ 2) + ENNReal.ofReal u⁻¹) := by
          rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one,
            ENNReal.ofReal_add (by positivity) (by positivity)]
  calc _ ≤ ∫⁻ ω, (1 + ((mass η d v ξ I s t (Kernel.const Ω (Measure.dirac (x, y))) ω /
            mass η d v ξ (I \ middleHalf a b) s t (Kernel.const Ω (Measure.dirac (x, y))) ω) ^
              (2 : ℝ) +
          (mass η d v ξ I s t (Kernel.const Ω (Measure.dirac (x, y))) ω /
            mass η d v ξ (I \ middleHalf a b) s t (Kernel.const Ω (Measure.dirac (x, y))) ω) ^
              (-(1 : ℝ)))) ∂P := lintegral_mono_ae hpt
    _ ≤ ENNReal.ofReal (C + 1) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          ENNReal.ofReal_add hC.le zero_le_one, ENNReal.ofReal_one, add_comm]
        gcongr

end KPZ.CutBounds
