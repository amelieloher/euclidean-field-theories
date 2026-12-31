import YMFlowBridge.Defs.Sampler

/-!
# Proof of T6.0b

`quantile m u` depends only on the Boolean pattern `j ↦ [u < partialMass m (j+1)]`, which is jointly
measurable in the parameter and `u`; a function on the finite pattern space is measurable.
-/

namespace Bridge.QuantileMeas

open MeasureTheory

/-- The Boolean pattern of the comparisons. -/
noncomputable def pat {ι : Type} [Fintype ι] (m : ι → ℝ) (u : ℝ) : Fin (Fintype.card ι) → Bool :=
  fun j => decide (u < partialMass m (j + 1))

theorem quantile_congr_pat {ι : Type} [Fintype ι] [Nonempty ι] {m m' : ι → ℝ} {u u' : ℝ}
    (h : pat m u = pat m' u') : quantile m u = quantile m' u' := by
  have h' : ∀ j : Fin (Fintype.card ι), u < partialMass m (j + 1) ↔ u' < partialMass m' (j + 1) := by
    intro j
    have := congrFun h j
    simpa [pat] using this
  unfold quantile
  simp only [h']

theorem partialMass_meas {X : Type} [MeasurableSpace X] {ι : Type} [Fintype ι] (m : X → ι → ℝ)
    (hm : ∀ i, Measurable fun x => m x i) (k : ℕ) : Measurable fun x => partialMass (m x) k := by
  classical
  unfold partialMass
  refine Finset.measurable_sum _ fun j _ => ?_
  split_ifs
  · exact hm _
  · exact measurable_const

theorem pat_meas {X : Type} [MeasurableSpace X] {ι : Type} [Fintype ι] (m : X → ι → ℝ)
    (hm : ∀ i, Measurable fun x => m x i) :
    Measurable fun p : X × unitInterval => pat (m p.1) (p.2 : ℝ) := by
  refine measurable_pi_iff.2 fun j => ?_
  have h1 : Measurable fun p : X × unitInterval => (p.2 : ℝ) :=
    (measurable_subtype_coe).comp measurable_snd
  have h2 : Measurable fun p : X × unitInterval => partialMass (m p.1) (j + 1) :=
    (partialMass_meas m hm _).comp measurable_fst
  refine measurable_to_bool ?_
  convert measurableSet_lt h1 h2 using 1
  ext p
  simp [pat]

theorem proof : QuantileMeas.Stmt := by
  intro X _ ι _ _ _ _ m hm
  classical
  let Φ : (Fin (Fintype.card ι) → Bool) → ι := fun b =>
    if h : ∃ q : (ι → ℝ) × ℝ, pat q.1 q.2 = b then quantile h.choose.1 h.choose.2
    else Classical.arbitrary ι
  have hΦ : ∀ (m : ι → ℝ) (u : ℝ), quantile m u = Φ (pat m u) := by
    intro m u
    have h : ∃ q : (ι → ℝ) × ℝ, pat q.1 q.2 = pat m u := ⟨(m, u), rfl⟩
    simp only [Φ, dif_pos h]
    exact quantile_congr_pat h.choose_spec.symm
  have hmeas : Measurable Φ := measurable_of_finite Φ
  have : (fun p : X × unitInterval => quantile (m p.1) (p.2 : ℝ)) =
      Φ ∘ fun p : X × unitInterval => pat (m p.1) (p.2 : ℝ) := funext fun p => hΦ _ _
  rw [this]
  exact hmeas.comp (pat_meas m hm)

end Bridge.QuantileMeas
