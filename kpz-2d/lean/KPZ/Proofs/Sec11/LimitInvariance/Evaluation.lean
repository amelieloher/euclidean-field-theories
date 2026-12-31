module

public import KPZ.Statements.Sec11.Limit
public import KPZ.Statements.Sec11.LimitInstances
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Topology.Metrizable.ContinuousMap

/-! Finite scalar evaluations determine the joint law of two continuous fields. -/

public noncomputable section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace

namespace KPZ.LimitInvariance

private instance : Nonempty OrderedTimes := ⟨⟨(0, 1), zero_lt_one⟩⟩

private instance : PolishSpace LimitHeight where

private def fieldRead (z : Landscape × LimitHeight) : Sum ℕ ℕ → ℝ :=
  Sum.elim (fun n => z.1 (denseSeq _ n)) (fun n => z.2 (denseSeq _ n))

private theorem fieldRead_embedding : MeasurableEmbedding fieldRead := by
  have hc : Continuous fieldRead := continuous_pi fun
    | .inl n => (continuous_eval_const (denseSeq _ n)).comp continuous_fst
    | .inr n => (continuous_eval_const (denseSeq _ n)).comp continuous_snd
  apply hc.measurableEmbedding
  intro z w h
  apply Prod.ext
  · apply ContinuousMap.ext
    apply congrFun (z.1.continuous.ext_on (denseRange_denseSeq _) w.1.continuous ?_)
    rintro _ ⟨n, rfl⟩
    exact congrFun h (.inl n)
  · apply ContinuousMap.ext
    apply congrFun (z.2.continuous.ext_on (denseRange_denseSeq _) w.2.continuous ?_)
    rintro _ ⟨n, rfl⟩
    exact congrFun h (.inr n)

/-- Equality of joint evaluation laws implies equality of the continuous-field laws. -/
theorem fieldLaw_eq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → Landscape × LimitHeight}
    (hX : Measurable X) (hY : Measurable Y)
    (h : ∀ (k m : ℕ) (p : Fin k → OrderedTimes × (Plane × Plane))
      (q : Fin m → ℝ × Plane),
      P.map (fun ω => ((fun i => (X ω).1 (p i)), fun j => (X ω).2 (q j))) =
      P.map (fun ω => ((fun i => (Y ω).1 (p i)), fun j => (Y ω).2 (q j)))) :
    P.map X = P.map Y := by
  classical
  have he := fieldRead_embedding.measurable
  apply fieldRead_embedding.map_injective
  rw [Measure.map_map he hX, Measure.map_map he hY]
  apply (map_eq_iff_forall_finset_map_restrict_eq
    (he.comp hX).aemeasurable (he.comp hY).aemeasurable).2
  intro I
  let l (i : Fin I.card) := ((I.equivFin.symm i : I) : Sum ℕ ℕ).elim id (fun _ => 0)
  let r (i : Fin I.card) := ((I.equivFin.symm i : I) : Sum ℕ ℕ).elim (fun _ => 0) id
  let read (v : (Fin I.card → ℝ) × (Fin I.card → ℝ)) (i : I) : ℝ :=
    i.val.elim (fun _ => v.1 (I.equivFin i)) (fun _ => v.2 (I.equivFin i))
  have hr : Measurable read := by
    apply measurable_pi_iff.2
    intro i
    unfold read
    cases i.val
    · exact (measurable_pi_apply _).comp measurable_fst
    · exact (measurable_pi_apply _).comp measurable_snd
  let ev (z : Landscape × LimitHeight) :=
    ((fun i => z.1 (denseSeq _ (l i))), fun j => z.2 (denseSeq _ (r j)))
  have hev : Measurable ev :=
    (measurable_pi_iff.2 fun _ => (ContinuousMap.measurable_eval _).comp measurable_fst).prodMk
      (measurable_pi_iff.2 fun _ => (ContinuousMap.measurable_eval _).comp measurable_snd)
  have hc (z : Landscape × LimitHeight) : read (ev z) = I.restrict (fieldRead z) := by
    funext i
    unfold read ev l r fieldRead Finset.restrict
    simp only [Equiv.symm_apply_apply]
    cases i.val <;> rfl
  have hh := congrArg (Measure.map read)
    (h I.card I.card (fun i => denseSeq _ (l i)) (fun j => denseSeq _ (r j)))
  change (P.map (ev ∘ X)).map read = (P.map (ev ∘ Y)).map read at hh
  rw [Measure.map_map hr (hev.comp hX), Measure.map_map hr (hev.comp hY)] at hh
  simpa only [Function.comp_def, hc] using hh

/-- Eventual equality of the prelimit laws gives equality of the limit laws. -/
theorem map_eq_of_distribution {A : Type} [TopologicalSpace A] [MeasurableSpace A]
    [BorelSpace A] [PseudoMetrizableSpace A]
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' : ℕ → Type} [∀ n, MeasurableSpace (Ω' n)]
    {Q : ∀ n, Measure (Ω' n)} [∀ n, IsProbabilityMeasure (Q n)]
    {X' Y' : ∀ n, Ω' n → A} {X Y : Ω → A}
    (hX : TendstoInDistribution X' atTop X Q P)
    (hY : TendstoInDistribution Y' atTop Y Q P)
    (h : ∀ᶠ n in atTop, (Q n).map (X' n) = (Q n).map (Y' n)) :
    P.map X = P.map Y := by
  have he : (fun n => (⟨(Q n).map (X' n), by
      have := hX.forall_aemeasurable n
      infer_instance⟩ : ProbabilityMeasure A)) =ᶠ[atTop]
      (fun n => ⟨(Q n).map (Y' n), by
        have := hY.forall_aemeasurable n
        infer_instance⟩) :=
    h.mono fun _ hn => Subtype.ext hn
  exact congrArg (fun μ : ProbabilityMeasure A => (μ : Measure A))
    (tendsto_nhds_unique (hX.tendsto.congr' he) hY.tendsto)

/-- A fixed finite list is inside the domain of the prelimit kernels eventually. -/
theorem eventually_guard {k : ℕ} (st : Fin k → OrderedTimes) {T : ℕ → ℝ}
    (hT : Tendsto T atTop atTop) :
    ∀ᶠ n in atTop, 0 < T n ∧ ∀ i, 2 ≤ T n * ((st i).1.2 - (st i).1.1) := by
  refine (hT.eventually (eventually_gt_atTop 0)).and (eventually_all.2 fun i => ?_)
  have hd : 0 < (st i).1.2 - (st i).1.1 := sub_pos.2 (st i).2
  exact (hT.eventually (eventually_ge_atTop (2 / ((st i).1.2 - (st i).1.1)))).mono
    fun n hn => (div_le_iff₀ hd).1 hn

end KPZ.LimitInvariance
