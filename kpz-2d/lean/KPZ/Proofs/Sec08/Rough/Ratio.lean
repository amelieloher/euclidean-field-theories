module

public import KPZ.Statements.Sec08.Removal
import KPZ.Proofs.Foundations.Measurability
import KPZ.Proofs.Foundations.NoiseLaws.NoiseIndependence
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Common.Independence

/-!
# Lemma 8.6: the second moment of the log ratio of one removal

From the proof of Lemma 8.6: by Lemma 8.5, "each [log ratio] has bounded second moment, since
`(log u)² ≤ 2(u + u⁻¹)`."

From `Removal.partRatio` (with `p = 1`) we obtain, for the deterministic end point law
`δ_{(x,y)}`, a bound on `E[(log M^I - log M^{I \ J₀})²]`, for the removal of the middle half `J₀`
of an interval `J = [a, b] ⊆ [s, t]` of length at most four. No new statement is proved here: the
independence hypothesis of `Removal.partRatio` comes from the independence of the noise on
disjoint regions (`Foundations.NoiseIndependence`), and the positivity and finiteness of the masses
from `Foundations.MassMeanOne`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Rough

/-- `x² ≤ 2 (eˣ + e⁻ˣ)`. -/
theorem sq_le_exp_add_exp_neg (x : ℝ) : x ^ 2 ≤ 2 * (Real.exp x + Real.exp (-x)) := by
  rcases le_total 0 x with hx | hx
  · have h1 := Real.quadratic_le_exp_of_nonneg hx
    have h2 := Real.add_one_le_exp (-x)
    nlinarith
  · have h1 := Real.quadratic_le_exp_of_nonneg (neg_nonneg.2 hx)
    have h2 := Real.add_one_le_exp x
    nlinarith

/-- `(log u)² ≤ 2 (u + u⁻¹)` for `u > 0`. -/
theorem sq_log_le {u : ℝ} (hu : 0 < u) : Real.log u ^ 2 ≤ 2 * (u + u⁻¹) := by
  have h := sq_le_exp_add_exp_neg (Real.log u)
  rwa [Real.exp_log hu, Real.exp_neg, Real.exp_log hu] at h

/-- The mass of a deterministic end point law is measurable, positive, and almost surely
finite. -/
theorem det_mass_facts {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P)
    {I : Set ℝ} (hI : MeasurableSet I) {s t : ℝ} (hst : s < t) (z : Plane × Plane) :
    Measurable (mass η d v ξ I s t (Kernel.const Ω (Measure.dirac z))) ∧
      (∀ ω, 0 < mass η d v ξ I s t (Kernel.const Ω (Measure.dirac z)) ω) ∧
      (∀ᵐ ω ∂P, mass η d v ξ I s t (Kernel.const Ω (Measure.dirac z)) ω ≠ ⊤) ∧
      ∫⁻ ω, mass η d v ξ I s t (Kernel.const Ω (Measure.dirac z)) ω ∂P = 1 := by
  have hm := ((KPZ.Foundations.measurability η d v l hd hv hdl Ω P ξ hξ s t hst).2 I hI).2.2
    (Measure.dirac z) inferInstance |>.1
  obtain ⟨hpos, hone⟩ := KPZ.Foundations.massMeanOne η d v l hd hv hdl Ω P ξ hξ I hI s t hst
    (Measure.dirac z) inferInstance
  refine ⟨hm, hpos, ?_, hone⟩
  have := ae_lt_top hm (by rw [hone]; exact ENNReal.one_ne_top)
  filter_upwards [this] with ω h using h.ne

/-- **Second moment of the log ratio of one removal.** -/
theorem log_ratio_sq (h1 : Removal.partRatio.Stmt) (η : Mollifier) (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d v : ℝ), Window C₀ d v → ∀ l : ℝ≥0∞, 8 ≤ l → ENNReal.ofReal d ≤ l →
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

end KPZ.Rough
