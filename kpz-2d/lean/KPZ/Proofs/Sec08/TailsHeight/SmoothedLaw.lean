module

public import KPZ.Proofs.Sec08.TailsHeight.Density
public import Mathlib.Probability.CDF
import KPZ.Proofs.Sec08.TailsHeight.Distribution
import KPZ.Proofs.Sec08.TailsHeight.Deviation
import KPZ.Proofs.Sec08.TailsHeight.Median

/-!
# Median estimates for the law of the smoothed height

The smoothed CDF and survival are positive, and the density from
Step 4 of the proof of Lemma 8.2 is everywhere positive when the unsmoothed CDF is
positive and continuous.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.TailsHeight

private theorem unsmoothed_no_atoms {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Ω → ℝ} (hF : Measurable F)
    (hcont : Continuous fun z => (P {ω | F ω ≤ z}).toReal) (z : ℝ) :
    P {ω | F ω = z} = 0 := by
  let μ := P.map F
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
  have he (u : ℝ) : cdf μ u = (P {ω | F ω ≤ u}).toReal := by
    rw [cdf_eq_real, measureReal_def, Measure.map_apply hF measurableSet_Iic]
    rfl
  have hc : Continuous (cdf μ : ℝ → ℝ) := (funext he).symm ▸ hcont
  change P (F ⁻¹' {z}) = 0
  rw [← Measure.map_apply hF (measurableSet_singleton z)]
  change μ {z} = 0
  rw [← measure_cdf μ, StieltjesFunction.measure_singleton,
    hc.continuousAt.continuousWithinAt.leftLim_eq, sub_self, ENNReal.ofReal_zero]

private theorem density_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Ω → ℝ} (hF : Measurable F)
    (hpos : ∀ z, P {ω | F ω ≤ z} ≠ 0) (z : ℝ) :
    0 < smoothDensity P F z ∧ smoothDensity P F z ≤ 1 := by
  let D := fun ω => if F ω < z then Real.exp (F ω - z) else 0
  have hd₀ (ω : Ω) : 0 ≤ D ω := by unfold D; split <;> positivity
  have hd₁ (ω : Ω) : D ω ≤ 1 := by
    unfold D
    split
    · exact Real.exp_le_one_iff.mpr (sub_nonpos.mpr ‹F ω < z›.le)
    · exact zero_le_one
  have hD : Integrable D P := (integrable_const (1 : ℝ)).mono'
    ((hF.sub_const z).exp.ite (measurableSet_lt hF measurable_const) measurable_const).aestronglyMeasurable
    (ae_of_all _ fun ω => (Real.norm_of_nonneg (hd₀ ω)).trans_le (hd₁ ω))
  unfold smoothDensity
  refine ⟨?_, ?_⟩
  · change 0 < ∫ ω, D ω ∂P
    rw [integral_pos_iff_support_of_nonneg hd₀ hD]
    refine (pos_iff_ne_zero.mpr (hpos (z - 1))).trans_le (measure_mono ?_)
    intro ω hω
    have hh : F ω < z := by change F ω ≤ z - 1 at hω; linarith only [hω]
    simp only [Function.mem_support, D, ite_eq_left hh]
    exact (Real.exp_pos _).ne'
  · change (∫ ω, D ω ∂P) ≤ 1
    calc
      _ ≤ ∫ _ : Ω, (1 : ℝ) ∂P := integral_mono hD (integrable_const _) hd₁
      _ = 1 := by simp

/-- A positive, continuous unsmoothed CDF and the two log-concavity bounds give a
median with a positive exponential decay rate and a uniform density bound. -/
public theorem smoothed_median_data {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {F : Ω → ℝ} (hF : Measurable F)
    (hpos : ∀ z, P {ω | F ω ≤ z} ≠ 0)
    (hcont : Continuous fun z => (P {ω | F ω ≤ z}).toReal)
    (hGc : ConcaveOn ℝ univ fun z => Real.log ((P.prod (expMeasure 1)) {p | F p.1 + p.2 ≤ z}).toReal)
    (hSc : ConcaveOn ℝ univ fun z => Real.log ((P.prod (expMeasure 1)) {p | z ≤ F p.1 + p.2}).toReal) :
    let Q := (P.prod (expMeasure 1)).map (fun p => F p.1 + p.2)
    ∃ m k : ℝ, 0 < k ∧ k ≤ 2 ∧
      (∀ u : ℝ, 0 ≤ u → Q {x | u < |x - m|} ≤ ENNReal.ofReal (Real.exp (-k * u))) ∧
      (∀ a b : ℝ, a ≤ b → Q.real (Icc a b) ≤ k * (b - a)) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let X := fun p : Ω × ℝ => F p.1 + p.2
  let Q := (P.prod (expMeasure 1)).map X
  have hX : Measurable X := (hF.comp measurable_fst).add measurable_snd
  let : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  let : NullSingletonClass Q := ⟨fun z => by
    rw [show Q = _ from rfl, Measure.map_apply hX (measurableSet_singleton z)]
    exact exp_smoothed_no_atom hF z⟩
  have hG (z : ℝ) : cdf Q z = (P.prod (expMeasure 1) {p | F p.1 + p.2 ≤ z}).toReal := by
    rw [cdf_eq_real, measureReal_def, show Q = _ from rfl, Measure.map_apply hX measurableSet_Iic]
    rfl
  have hS (z : ℝ) : Q.real (Ici z) = (P.prod (expMeasure 1) {p | z ≤ F p.1 + p.2}).toReal := by
    rw [measureReal_def, show Q = _ from rfl, Measure.map_apply hX measurableSet_Ici]
    rfl
  have hGp (z : ℝ) : 0 < cdf Q z := by
    rw [hG]
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    have h₀ : 0 < expMeasure 1 (Iic 1) := by
      have hh := cdf_expMeasure_eq (r := 1) one_pos (1 : ℝ)
      rw [cdf_eq_real, measureReal_def] at hh
      rw [ite_eq_left (by norm_num : (0 : ℝ) ≤ 1), one_mul] at hh
      have h := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num : -(1 : ℝ) < 0))
      rw [← hh] at h
      exact pos_iff_ne_zero.mpr fun he => by simp [he] at h
    have hle : {ω | F ω ≤ z - 1} ×ˢ Iic 1 ⊆ {p | F p.1 + p.2 ≤ z} := by
      intro p hp
      change F p.1 ≤ z - 1 ∧ p.2 ≤ 1 at hp
      change F p.1 + p.2 ≤ z
      linarith only [hp.1, hp.2]
    have hl := measure_mono (μ := P.prod (expMeasure 1)) hle
    rw [Measure.prod_prod] at hl
    exact (ENNReal.mul_pos (hpos _) h₀.ne').trans_le hl |>.ne'
  have hSp (z : ℝ) : 0 < Q.real (Ici z) := by
    rw [hS]
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    rw [exp_smoothed_survival P hF]
    have hm : Measurable fun ω => ENNReal.ofReal (min 1 (Real.exp (F ω - z))) :=
      ENNReal.measurable_ofReal.comp (measurable_const.min ((hF.sub_const z).exp))
    have hu : Function.support (fun ω => ENNReal.ofReal (min 1 (Real.exp (F ω - z)))) = univ :=
      eq_univ_of_forall fun _ => (ENNReal.ofReal_pos.mpr (lt_min zero_lt_one (Real.exp_pos _))).ne'
    rw [← pos_iff_ne_zero, lintegral_pos_iff_support hm, hu, measure_univ]
    exact one_pos
  have hd (z : ℝ) : HasDerivAt (cdf Q : ℝ → ℝ) (smoothDensity P F z) z :=
    (funext hG).symm ▸ hasDerivAt_smoothed_cdf hF z (unsmoothed_no_atoms hF hcont z)
  have hgc : ConcaveOn ℝ univ fun z => Real.log (cdf Q z) := by simpa only [hG] using hGc
  have hsc : ConcaveOn ℝ univ fun z => Real.log (Q.real (Ici z)) := by simpa only [hS] using hSc
  obtain ⟨m, _, ht, hbound⟩ := median_estimates Q
    (smoothDensity P F) (fun z => (density_bounds hF hpos z).1) hGp hSp hd hgc hsc
  exact ⟨m, 2 * smoothDensity P F m, by linarith only [(density_bounds hF hpos m).1],
    by linarith only [(density_bounds hF hpos m).2],
    fun u hu => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le).mpr (ht u hu),
    fun _ _ hab => measureReal_Icc_le_of_cdf_deriv Q hbound hd hab⟩

end KPZ.TailsHeight
