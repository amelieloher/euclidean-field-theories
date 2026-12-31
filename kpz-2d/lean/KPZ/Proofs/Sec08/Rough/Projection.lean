module

public import Mathlib.Probability.CondVar
public import Mathlib.Probability.Moments.Variance

/-!
# Lemma 8.6: two facts on σ-algebras and conditional expectations

Source: the proof of Lemma 8.6 ("Given the noise on all but one interval, the
conditional variance of `𝔉` equals that of the log ratio"): the conditional variance is a minimum
over measurable functions, and a function measurable for a σ-algebra up to null events of another
is a.e. equal to a function measurable for the latter.

* `exists_measurable_ae_eq_of_events`: if every event of `m₁` agrees almost surely with an event
  of `m₂`, every `m₁`-measurable real function is a.e. equal to an `m₂`-measurable one;
* `integral_sq_sub_condExp_le`: `E[(X - E[X | m])²] ≤ E[(X - g)²]` for `g` measurable for `m`.
-/

public section

open MeasureTheory ProbabilityTheory

namespace KPZ.Rough

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- A nonnegative function measurable for `m₁`, all of whose events agree a.e. with events of
`m₂`, is a.e. equal to an `m₂`-measurable function. -/
private theorem exists_measurable_ae_eq_nonneg {m₁ m₂ : MeasurableSpace Ω} {f : Ω → ℝ}
    (hf : Measurable[m₁] f) (h0 : ∀ ω, 0 ≤ f ω)
    (H : ∀ A, MeasurableSet[m₁] A → ∃ A', MeasurableSet[m₂] A' ∧ A =ᵐ[P] A') :
    ∃ f' : Ω → ℝ, Measurable[m₂] f' ∧ f =ᵐ[P] f' := by
  choose A' hA' hAA' using fun q : ℚ => H {ω | (q : ℝ) < f ω} (hf measurableSet_Ioi)
  refine ⟨fun ω => ⨆ q : ℚ, (A' q).indicator (fun _ => max (q : ℝ) 0) ω, ?_, ?_⟩
  · refine Measurable.iSup fun q => ?_
    exact (measurable_const.indicator (hA' q))
  · have hN : ∀ᵐ ω ∂P, ∀ q : ℚ, ((q : ℝ) < f ω ↔ ω ∈ A' q) := by
      rw [ae_all_iff]
      intro q
      filter_upwards [hAA' q] with ω hω
      exact iff_of_eq hω
    filter_upwards [hN] with ω hω
    have hterm : ∀ q : ℚ, (A' q).indicator (fun _ => max (q : ℝ) 0) ω ≤ f ω := by
      intro q
      by_cases hq : ω ∈ A' q
      · rw [Set.indicator_of_mem hq]
        exact max_le ((hω q).2 hq).le (h0 ω)
      · rw [Set.indicator_of_notMem hq]
        exact h0 ω
    have hbdd : BddAbove (Set.range fun q : ℚ => (A' q).indicator (fun _ => max (q : ℝ) 0) ω) :=
      ⟨f ω, by rintro _ ⟨q, rfl⟩; exact hterm q⟩
    refine le_antisymm ?_ (ciSup_le hterm)
    refine le_of_forall_rat_lt_imp_le fun q hq => ?_
    by_cases hq0 : (q : ℝ) < 0
    · refine hq0.le.trans (le_ciSup_of_le hbdd 0 ?_)
      exact Set.indicator_nonneg (fun _ _ => le_max_right _ _) _
    · have hmem : ω ∈ A' q := (hω q).1 hq
      refine le_ciSup_of_le hbdd q ?_
      rw [Set.indicator_of_mem hmem]
      exact le_max_left _ _

/-- A function measurable for `m₁`, all of whose events agree a.e. with events of `m₂`, is a.e.
equal to an `m₂`-measurable function. -/
theorem exists_measurable_ae_eq_of_events {m₁ m₂ : MeasurableSpace Ω} {f : Ω → ℝ}
    (hf : Measurable[m₁] f)
    (H : ∀ A, MeasurableSet[m₁] A → ∃ A', MeasurableSet[m₂] A' ∧ A =ᵐ[P] A') :
    ∃ f' : Ω → ℝ, Measurable[m₂] f' ∧ f =ᵐ[P] f' := by
  obtain ⟨a, ha, haa⟩ := exists_measurable_ae_eq_nonneg (P := P) (hf.max measurable_const)
    (fun ω => le_max_right _ _) H
  obtain ⟨b, hb, hbb⟩ := exists_measurable_ae_eq_nonneg (P := P)
    ((hf.neg).max measurable_const) (fun ω => le_max_right _ _) H
  refine ⟨fun ω => a ω - b ω, ha.sub hb, ?_⟩
  filter_upwards [haa, hbb] with ω h1 h2
  simp only [← h1, ← h2]
  rcases le_total 0 (f ω) with h | h
  · simp [max_eq_left h, max_eq_right (neg_nonpos.2 h)]
  · simp [max_eq_right h, max_eq_left (neg_nonneg.2 h)]

/-- `E[(X - E[X | m])²] ≤ E[(X - g)²]` for `g` measurable for `m` (and square integrable). -/
theorem integral_sq_sub_condExp_le [IsProbabilityMeasure P] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {X g : Ω → ℝ} (hX : MemLp X 2 P) (hg : MemLp g 2 P)
    (hgm : AEStronglyMeasurable[m] g P) :
    ∫ ω, (X ω - (P[X | m]) ω) ^ 2 ∂P ≤ ∫ ω, (X ω - g ω) ^ 2 ∂P := by
  have hZ : MemLp (fun ω => X ω - g ω) 2 P := hX.sub hg
  have hXZ : X = (fun ω => X ω - g ω) + g := by funext ω; simp
  have h1 : P[X | m] =ᵐ[P] P[fun ω => X ω - g ω | m] + g := by
    conv_lhs => rw [hXZ]
    exact (condExp_add (hZ.integrable one_le_two) (hg.integrable one_le_two) m).trans
      ((Filter.EventuallyEq.rfl).add (condExp_of_aestronglyMeasurable' hm hgm (hg.integrable one_le_two)))
  have h2 : ∫ ω, (X ω - (P[X | m]) ω) ^ 2 ∂P =
      ∫ ω, ((fun ω => X ω - g ω) ω - (P[fun ω => X ω - g ω | m]) ω) ^ 2 ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [h1] with ω hω
    simp only [hω, Pi.add_apply]
    ring
  rw [h2]
  set Z : Ω → ℝ := fun ω => X ω - g ω
  have h3 : ∫ ω, (Z ω - (P[Z | m]) ω) ^ 2 ∂P = ∫ ω, (Var[Z; P | m]) ω ∂P := by
    rw [condVar, integral_condExp hm]
    rfl
  have h4 := integral_condVar_add_variance_condExp hm hZ
  have h5 : variance Z P ≤ ∫ ω, Z ω ^ 2 ∂P := variance_le_expectation_sq hZ.aestronglyMeasurable
  have h6 : 0 ≤ variance (P[Z | m]) P := variance_nonneg _ _
  calc ∫ ω, (Z ω - (P[Z | m]) ω) ^ 2 ∂P = ∫ ω, (Var[Z; P | m]) ω ∂P := h3
    _ ≤ variance Z P := by linarith
    _ ≤ _ := h5

/-- A measurable function with `∫⁻ ofReal (L²) ≤ ofReal C` is square integrable with
`∫ L² ≤ C`. -/
theorem memLp_two_of_lintegral_le {L : Ω → ℝ} (hL : Measurable L) {C : ℝ} (hC : 0 ≤ C)
    (h : ∫⁻ ω, ENNReal.ofReal (L ω ^ 2) ∂P ≤ ENNReal.ofReal C) :
    MemLp L 2 P ∧ ∫ ω, L ω ^ 2 ∂P ≤ C := by
  have hm : AEStronglyMeasurable (fun ω => L ω ^ 2) P := (hL.pow_const 2).aestronglyMeasurable
  have hint : Integrable (fun ω => L ω ^ 2) P :=
    ⟨hm, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => sq_nonneg (L ω))).2
      (lt_of_le_of_lt h ENNReal.ofReal_lt_top)⟩
  refine ⟨(memLp_two_iff_integrable_sq hL.aestronglyMeasurable).2 hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => sq_nonneg (L ω)) hm]
  exact ENNReal.toReal_le_of_le_ofReal hC h

end KPZ.Rough
