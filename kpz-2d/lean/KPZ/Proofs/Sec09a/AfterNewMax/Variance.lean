module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Lemma 9.16: from a jump of size `2h` to the variance

Source: the proof of Lemma 9.16: "The two heights have the same law, so
`2 sd[𝔉_t] ≥ ‖𝔉̃_t - 𝔉_t‖₂ ≥ h√(2c)`". Here Chebyshev's inequality for the two heights is used
in place of the `L²` norm of the difference: if `F' - F ≥ 2h` with probability `≥ c`, one of
`F' - E F ≥ h` and `E F - F ≥ h` has probability `≥ c/2`, and each has probability at most
`Var F/h²`. This gives `Var F ≥ c h²/2`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.AfterNewMax

theorem variance_lower {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Ω → ℝ} {F' : Ω × Ω → ℝ} (hF : MemLp F 2 P) (hFm : Measurable F)
    (hid : IdentDistrib F' F (P.prod P) P) {h c : ℝ} (hh : 0 < h)
    (hc : c ≤ (P.prod P).real {q | 2 * h ≤ F' q - F q.1}) :
    c * h ^ 2 / 2 ≤ variance F P := by
  set m := P[F] with hm
  have hS : MeasurableSet {x : ℝ | h ≤ |x - m|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (measurable_id.sub_const m))
  have hsub : {q : Ω × Ω | 2 * h ≤ F' q - F q.1} ⊆
      F' ⁻¹' {x : ℝ | h ≤ |x - m|} ∪ (F ∘ Prod.fst) ⁻¹' {x : ℝ | h ≤ |x - m|} := by
    intro q hq
    simp only [Set.mem_ofPred_eq] at hq
    by_cases h1 : h ≤ |F' q - m|
    · exact Or.inl h1
    · right
      push Not at h1
      have := (abs_lt.1 h1).2
      show h ≤ |F q.1 - m|
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
  have hcheb := meas_ge_le_variance_div_sq hF hh
  have e1 : (P.prod P) (F' ⁻¹' {x : ℝ | h ≤ |x - m|}) = P {ω | h ≤ |F ω - m|} :=
    hid.measure_mem_eq hS
  have e2 : (P.prod P) ((F ∘ Prod.fst) ⁻¹' {x : ℝ | h ≤ |x - m|}) = P {ω | h ≤ |F ω - m|} := by
    have := Measure.map_apply (μ := P.prod P) measurable_fst (hS.preimage hFm)
    rw [Measure.map_fst_prod] at this
    simp only [measure_univ, one_smul] at this
    exact this.symm
  have hup : (P.prod P) {q | 2 * h ≤ F' q - F q.1} ≤
      ENNReal.ofReal (variance F P / h ^ 2) + ENNReal.ofReal (variance F P / h ^ 2) := by
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [e1, e2]
    exact add_le_add hcheb hcheb
  have hr := ENNReal.toReal_mono (by finiteness) hup
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at hr
  have : c ≤ variance F P / h ^ 2 + variance F P / h ^ 2 := hc.trans hr
  have h2 : 0 < h ^ 2 := by positivity
  rw [← two_mul, ← mul_div_assoc, le_div_iff₀ h2] at this
  linarith

end KPZ.AfterNewMax
