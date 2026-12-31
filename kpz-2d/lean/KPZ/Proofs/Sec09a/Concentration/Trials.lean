module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Probabilities of successful trials

The probability estimates for good pairs and simultaneous failure in the proof of Lemma 9.8.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

variable {Ω Z : Type} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]

theorem concentration_trial_probability {G : Set (Z × Ω)} (hG : MeasurableSet G)
    {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ z, q / 2 ≤ P.real {ω | (z, ω) ∈ G}) :
    q / 4 ≤ P.real {ω | q / 4 < μ.real {z | (z, ω) ∈ G}} := by
  let f : Ω → ℝ := fun ω => μ.real {z | (z, ω) ∈ G}
  have hf : Measurable f := (measurable_measure_prodMk_right (μ := μ) hG).ennreal_toReal
  have hf0 : ∀ ω, 0 ≤ f ω := fun _ => measureReal_nonneg
  have hf1 : ∀ ω, f ω ≤ 1 := fun _ => measureReal_le_one
  have hi : Integrable f P := (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    (.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hf0 ω)]; exact hf1 ω)
  have he : q / 2 ≤ ∫ ω, f ω ∂P := by
    have hprod : ENNReal.ofReal (q / 2) ≤ (μ.prod P) G := by
      rw [Measure.prod_apply hG]
      have heach (z : Z) : ENNReal.ofReal (q / 2) ≤ P (Prod.mk z ⁻¹' G) := by
        change _ ≤ P {ω | (z, ω) ∈ G}
        simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)] using
          ENNReal.ofReal_le_ofReal (h z)
      simpa only [lintegral_const, measure_univ, mul_one] using lintegral_mono (μ := μ) heach
    rw [Measure.prod_apply_symm hG] at hprod
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hf0) hi.aestronglyMeasurable]
    have hfin : (∫⁻ y : Ω, μ ((fun x => (x, y)) ⁻¹' G) ∂P) ≠ ⊤ :=
      ne_of_lt (calc
        _ ≤ ∫⁻ ω, (1 : ℝ≥0∞) ∂P := lintegral_mono fun _ => prob_le_one
        _ < ⊤ := by simp)
    have hreal := ENNReal.toReal_mono hfin hprod
    change (ENNReal.ofReal (q / 2)).toReal ≤
      (∫⁻ ω, μ {z | (z, ω) ∈ G} ∂P).toReal at hreal
    simpa only [f, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ q / 2)] using hreal
  let S := {ω | q / 4 < f ω}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hf
  let j : Ω → ℝ := S.indicator 1
  have hj : Integrable j P := (integrable_const (1 : ℝ)).indicator hS
  have hjint : (∫ ω, j ω ∂P) = P.real S := by
    rw [show j = S.indicator (fun _ => (1 : ℝ)) from rfl, integral_indicator hS,
      setIntegral_const, smul_eq_mul, mul_one]
  have hle : (∫ ω, f ω ∂P) ≤ q / 4 + P.real S := by
    have hle' : ∀ ω, f ω ≤ q / 4 + j ω := by
      intro ω
      by_cases hw : ω ∈ S
      · exact (hf1 ω).trans (by
          simp only [j, indicator_of_mem hw, Pi.one_apply]
          linarith only [hq])
      · simp only [j, indicator_of_notMem hw, add_zero]
        exact le_of_not_gt hw
    have hmon := integral_mono hi ((integrable_const (q / 4)).add hj) hle'
    change (∫ ω, f ω ∂P) ≤ (∫ ω, q / 4 + j ω ∂P) at hmon
    simpa only [integral_add (integrable_const (q / 4)) hj, integral_const, probReal_univ,
      one_smul, hjint] using hmon
  exact (by linarith only [he, hle] : q / 4 ≤ P.real S)

theorem concentration_all_fail {ι : Type} [Fintype ι] (m : ι → MeasurableSpace Ω)
    (hle : ∀ i, m i ≤ mΩ) (E : ι → Set Ω) (hm : ∀ i, MeasurableSet[m i] (E i))
    (hind : iIndep m P) {q : ℝ} (hq0 : 0 < q)
    (hE : ∀ i, q / 4 ≤ P.real (E i))
    (hn : 1 / q ^ 2 ≤ (Fintype.card ι : ℝ)) :
    P.real (⋂ i, (E i)ᶜ) ≤ Real.exp (-(1 / (4 * q))) := by
  rw [measureReal_def, hind.meas_iInter fun i => (hm i).compl]
  have hc : ∀ i, P.real (E i)ᶜ ≤ Real.exp (-(q / 4)) := by
    intro i
    rw [measureReal_compl (hle i _ (hm i)), probReal_univ]
    exact (by linarith only [hE i] : 1 - P.real (E i) ≤ 1 - q / 4).trans
      (by linarith only [Real.add_one_le_exp (-(q / 4))])
  simp only [ENNReal.toReal_prod]
  calc
    _ ≤ ∏ _i : ι, Real.exp (-(q / 4)) := Finset.prod_le_prod₀ (fun _ _ => measureReal_nonneg)
      (fun i _ => hc i)
    _ = Real.exp (-(q / 4) * Fintype.card ι) := by
      rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul, mul_comm]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_left hn (show 0 ≤ q / 4 by positivity)
      have hr : q / 4 * (1 / q ^ 2) = 1 / (4 * q) := by field_simp
      rw [hr] at hh
      linarith only [hh]

end KPZ
