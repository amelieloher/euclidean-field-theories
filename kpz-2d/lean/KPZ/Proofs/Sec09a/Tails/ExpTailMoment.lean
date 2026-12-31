module

public import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lemma 9.2(a): `f(Y + E)` is stochastically smaller than an exponential variable

For a probability measure `ρ`, a measurable `W` and `G(z) = ρ[W ≥ z]` continuous and positive,
`G(W)` is stochastically at least uniform: `ρ[G(W) < s] ≤ s`, and hence
`∫ e^{-λ log G(W)} dρ ≤ 1/(1 - λ)` for `0 < λ < 1` (the proof of Lemma 9.1: "`f(Y + E)` is
exponential of mean one", only the inequality is needed). The second bound is the layer-cake
formula for `e^{λV} = 1 + ∫_0^V λ e^{λ t} dt` with `V = -log G(W)` and `ρ[V > t] ≤ e^{-t}`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Tails

variable {α : Type*} [MeasurableSpace α]

/-- `ρ[G(W) < s] ≤ s`. -/
theorem measure_comp_lt_le (ρ : Measure α) [IsProbabilityMeasure ρ] (W : α → ℝ)
    (G : ℝ → ℝ) (hG : ∀ z, G z = ρ.real {q | z ≤ W q}) (hcont : Continuous G)
    (hpos : ∀ z, 0 < G z) (s : ℝ) : ρ {q | G (W q) < s} ≤ ENNReal.ofReal s := by
  have hanti : Antitone G := fun a b hab => by
    rw [hG, hG]
    exact measureReal_mono (fun q (hq : b ≤ W q) => (show a ≤ W q by linarith))
  by_cases hs1 : 1 ≤ s
  · exact prob_le_one.trans (by simpa using hs1)
  by_cases hs0 : s ≤ 0
  · have : {q | G (W q) < s} = ∅ :=
      Set.eq_empty_of_forall_notMem fun q (hq : G (W q) < s) => by
        have := hpos (W q)
        linarith
    rw [this]; simp
  have hs1' : s < 1 := not_le.1 hs1
  have hs0' : 0 < s := not_le.1 hs0
  set S : Set ℝ := {z | G z < s} with hS
  have hpre : {q | G (W q) < s} = W ⁻¹' S := rfl
  rw [hpre]
  by_cases hSe : S.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.1 hSe]; simp
  have hex : ∃ z0, s ≤ G z0 := by
    by_contra hcon
    have hcon' : ∀ z, G z < s := fun z => not_le.1 (fun h => hcon ⟨z, h⟩)
    have hmono : Monotone (fun n : ℕ => {q | -(n : ℝ) ≤ W q}) := fun a b hab q hq => by
      have : (a : ℝ) ≤ b := by exact_mod_cast hab
      exact (show -(b : ℝ) ≤ W q by have : -(a : ℝ) ≤ W q := hq; linarith)
    have hU : ⋃ n : ℕ, {q | -(n : ℝ) ≤ W q} = univ := by
      ext q
      simp only [mem_iUnion, mem_univ, iff_true]
      obtain ⟨K, hK⟩ := exists_nat_ge (-(W q))
      exact ⟨K, by show -(K : ℝ) ≤ W q; linarith⟩
    have h1 := hmono.measure_iUnion (μ := ρ)
    rw [hU, measure_univ] at h1
    have h2 : ⨆ n : ℕ, ρ {q | -(n : ℝ) ≤ W q} ≤ ENNReal.ofReal s := by
      refine iSup_le fun n => ?_
      rw [← ofReal_measureReal, ← hG]
      exact ENNReal.ofReal_le_ofReal (hcon' _).le
    rw [← h1] at h2
    have := (ENNReal.one_le_ofReal).1 h2
    linarith
  obtain ⟨z0, hz0⟩ := hex
  have hbdd : BddBelow S := ⟨z0, fun z hz => by
    by_contra h
    have h' := hanti (not_le.1 h).le
    have hz' : G z < s := hz
    linarith⟩
  have hmem : sInf S ∈ closure S := csInf_mem_closure hSe hbdd
  have hGa : G (sInf S) ≤ s := by
    have : closure S ⊆ {z | G z ≤ s} :=
      closure_minimal (fun z hz => show G z ≤ s from (hz : G z < s).le) (isClosed_le hcont continuous_const)
    exact this hmem
  have hsub : W ⁻¹' S ⊆ {q | sInf S ≤ W q} := fun q hq => csInf_le hbdd hq
  calc ρ (W ⁻¹' S) ≤ ρ {q | sInf S ≤ W q} := measure_mono hsub
    _ = ENNReal.ofReal (G (sInf S)) := by rw [hG, ofReal_measureReal]
    _ ≤ ENNReal.ofReal s := ENNReal.ofReal_le_ofReal hGa

/-- `∫ e^{-λ log G(W)} dρ ≤ 1/(1-λ)`. -/
theorem lintegral_exp_le (ρ : Measure α) [IsProbabilityMeasure ρ] (W : α → ℝ)
    (G : ℝ → ℝ) (hG : ∀ z, G z = ρ.real {q | z ≤ W q}) (hcont : Continuous G)
    (hpos : ∀ z, 0 < G z) (hW : Measurable W) {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    ∫⁻ q, ENNReal.ofReal (Real.exp (-lam * Real.log (G (W q)))) ∂ρ ≤
      ENNReal.ofReal (1 / (1 - lam)) := by
  set V : α → ℝ := fun q => -Real.log (G (W q)) with hV
  have hGm : Measurable G := hcont.measurable
  have hVm : Measurable V := (Real.measurable_log.comp (hGm.comp hW)).neg
  have hV0 : ∀ q, 0 ≤ V q := fun q => by
    have : G (W q) ≤ 1 := by rw [hG]; exact measureReal_le_one
    have := Real.log_nonpos (hpos _).le this
    simp only [hV]; linarith
  have hexp : ∀ q, Real.exp (-lam * Real.log (G (W q))) = Real.exp (lam * V q) := fun q => by
    simp only [hV]; ring_nf
  simp_rw [hexp]
  -- layer cake with `g t = λ e^{λ t}`
  set g : ℝ → ℝ := fun t => lam * Real.exp (lam * t) with hg
  have hgc : Continuous g := by fun_prop
  have hint : ∀ v : ℝ, ∫ t in (0 : ℝ)..v, g t = Real.exp (lam * v) - 1 := by
    intro v
    have hd : ∀ t ∈ uIcc (0 : ℝ) v, HasDerivAt (fun t => Real.exp (lam * t)) (g t) t := by
      intro t _
      have := ((hasDerivAt_id t).const_mul lam).exp
      simpa [hg, mul_comm] using this
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hgc.intervalIntegrable _ _)]
    simp
  have hcake := lintegral_comp_eq_lintegral_meas_lt_mul ρ (f := V)
    (ae_of_all _ fun q => hV0 q) hVm.aemeasurable (g := g)
    (fun t _ => hgc.intervalIntegrable _ _)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ => by positivity)
  simp_rw [hint] at hcake
  -- tail bound `ρ[V > t] ≤ e^{-t}`
  have htail : ∀ t : ℝ, ρ {q | t < V q} ≤ ENNReal.ofReal (Real.exp (-t)) := fun t => by
    have : {q | t < V q} = {q | G (W q) < Real.exp (-t)} := by
      ext q
      show t < -Real.log (G (W q)) ↔ G (W q) < Real.exp (-t)
      rw [← Real.log_lt_iff_lt_exp (hpos _)]
      constructor <;> intro h <;> linarith
    rw [this]
    exact measure_comp_lt_le ρ W G hG hcont hpos _
  have hrhs : ∫⁻ t in Ioi (0 : ℝ), ρ {q | t < V q} * ENNReal.ofReal (g t) ≤
      ENNReal.ofReal (lam / (1 - lam)) := by
    have hexpi : IntegrableOn (fun t : ℝ => lam * Real.exp (-(1 - lam) * t)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (a := -(1 - lam)) (by linarith) 0).const_mul lam
    calc _ ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (lam * Real.exp (-(1 - lam) * t)) := by
          refine lintegral_mono fun t => ?_
          calc ρ {q | t < V q} * ENNReal.ofReal (g t)
              ≤ ENNReal.ofReal (Real.exp (-t)) * ENNReal.ofReal (g t) := by
                gcongr; exact htail t
            _ = ENNReal.ofReal (lam * Real.exp (-(1 - lam) * t)) := by
                rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
                congr 1
                simp only [hg]
                rw [show -(1 - lam) * t = -t + lam * t by ring, Real.exp_add]
                ring
      _ = ENNReal.ofReal (∫ t in Ioi (0 : ℝ), lam * Real.exp (-(1 - lam) * t)) := by
          rw [ofReal_integral_eq_lintegral_ofReal hexpi
            (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ => by positivity)]
      _ = ENNReal.ofReal (lam / (1 - lam)) := by
          rw [integral_const_mul, integral_exp_mul_Ioi (by linarith)]
          congr 1
          have : (1 - lam) ≠ 0 := by linarith
          simp only [mul_zero, Real.exp_zero]
          field_simp
  calc ∫⁻ q, ENNReal.ofReal (Real.exp (lam * V q)) ∂ρ
      ≤ ∫⁻ q, (ENNReal.ofReal (Real.exp (lam * V q) - 1) + 1) ∂ρ := by
        refine lintegral_mono fun q => ?_
        calc ENNReal.ofReal (Real.exp (lam * V q))
            = ENNReal.ofReal ((Real.exp (lam * V q) - 1) + 1) := by rw [sub_add_cancel]
          _ ≤ ENNReal.ofReal (Real.exp (lam * V q) - 1) + ENNReal.ofReal 1 :=
            ENNReal.ofReal_add_le
          _ = _ := by rw [ENNReal.ofReal_one]
    _ = ∫⁻ q, ENNReal.ofReal (Real.exp (lam * V q) - 1) ∂ρ + 1 := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal (lam / (1 - lam)) + 1 := by
        gcongr
        rw [hcake]
        exact hrhs
    _ = ENNReal.ofReal (1 / (1 - lam)) := by
        have : (1 : ℝ) / (1 - lam) = lam / (1 - lam) + 1 := by
          have : (1 - lam) ≠ 0 := by linarith
          field_simp; ring
        rw [this, ENNReal.ofReal_add (by apply div_nonneg <;> linarith) zero_le_one,
          ENNReal.ofReal_one]

end KPZ.Tails
