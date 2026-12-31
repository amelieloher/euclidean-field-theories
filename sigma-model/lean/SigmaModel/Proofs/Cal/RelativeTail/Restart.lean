module

public import SigmaModel.Statements.Cal.Scalar
public import Mathlib.Probability.Kernel.Composition.Lemmas

/-!
# Events of the microscopic spins and the first field in a restarted run, P2:L4825–4834

A reverse run from any supported law at any level passes through the closed support at level
zero. So a bound for the initial reverse kernel, uniform on that support, bounds the probability
that the microscopic spin differs from the first field. That the reverse steps preserve the
closed supports is a hypothesis here (it is part of `CalReverseStepSupport`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalScalarRelativeTail

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Rules}
  {E : Reference D true}

/-- The observation reverse kernel, written on the level types. -/
private def stepKernel (E : Reference D true) (i : Fin s.J) :
    Kernel (Level s true i.succ) (Level s true i.castSucc) := E.reverse.steps i

private theorem measurable_prefix (i : Fin (s.J+1)) :
    Measurable (Run.prefix (s := s) (ref := true) i) :=
  measurable_fst.fst.prodMk (measurable_pi_iff.mpr fun k =>
    (measurable_pi_apply k.val).comp measurable_fst.snd)

/-- The fields up to level `i` of a run restarted one level above `i` are those of a run
restarted at `i` from the law after one reverse step. -/
private theorem restart_succ (hL : E.LawEquations r.t) (i : Fin s.J)
    (ν : Measure (Level s true i.succ))
    (hν : Cal.Supported ν (levelSupport D r.t true i.succ)) :
    (E.restart i.succ ν).map (Run.prefix i.castSucc) =
      (E.restart i.castSucc (stepKernel E i ∘ₘ ν)).map (Run.prefix i.castSucc) := by
  have hm := measurable_prefix (s := s) i.castSucc
  rw [Reference.restart, Reference.restart, Measure.map_comp _ _ hm,
    Measure.map_comp _ _ hm, Measure.comp_assoc]
  apply Measure.comp_congr
  filter_upwards [(ae_iff.mpr hν.2 :
    ∀ᵐ V ∂ν, V ∈ levelSupport D r.t true i.succ)] with V hV
  rw [Kernel.map_apply _ hm, Kernel.comp_apply]
  exact hL.2.2.2.2.2.1 i V hV

/-- One reverse step keeps a supported law supported. -/
private theorem step_supported (hM : E.Markov) (i : Fin s.J)
    (hstep : ∀ V ∈ levelSupport D r.t true i.succ,
      (E.reverse.steps i : Kernel (Level s true i.succ) (Level s true i.castSucc)) V
        (levelSupport D r.t true i.castSucc)ᶜ = 0)
    (ν : Measure (Level s true i.succ))
    (hν : Cal.Supported ν (levelSupport D r.t true i.succ)) :
    Cal.Supported (stepKernel E i ∘ₘ ν) (levelSupport D r.t true i.castSucc) := by
  have := hν.1
  have : IsMarkovKernel (stepKernel E i) := hM.2.2.2.1 i
  refine ⟨inferInstance, ae_iff.mp ?_⟩
  refine Measure.ae_comp_of_ae_ae isClosed_closure.measurableSet ?_
  exact (ae_iff.mpr hν.2).mono fun V hV => ae_iff.mpr (hstep V hV)

/-- A bound for the initial reverse kernel on the closed support bounds the probability that
the microscopic spin differs from the first field, in every supported restart. -/
theorem restart_moved_le (hE : E.Valid r)
    (hstep : ∀ (i : Fin s.J), ∀ V ∈ levelSupport D r.t true i.succ,
      (E.reverse.steps i : Kernel (Level s true i.succ) (Level s true i.castSucc)) V
        (levelSupport D r.t true i.castSucc)ᶜ = 0)
    (x : s.LevelSite true 0) (δ : ℝ≥0∞)
    (hδ : ∀ V ∈ levelSupport D r.t true 0, E.reverse.initial V {q | q x ≠ V x} ≤ δ)
    (w : Fin (s.J+1)) :
    ∀ ν : Measure (Level s true w), Cal.Supported ν (levelSupport D r.t true w) →
      E.restart w ν {z | z.q x ≠ z.v 0 x} ≤ δ := by
  have hM := hE.2.2.2.1
  have hL := hE.2.2.2.2.2.1
  have hq : Measurable (Run.q (s := s) (ref := true)) := measurable_fst.fst
  have hv : Measurable (Run.v (s := s) (ref := true) 0) :=
    (measurable_pi_apply 0).comp measurable_fst.snd
  have hS : MeasurableSet {z : Run s true | z.q x ≠ z.v 0 x} :=
    (measurableSet_eq_fun ((measurable_pi_apply x).comp hq)
      ((measurable_pi_apply x).comp hv)).compl
  induction w using Fin.induction with
  | zero =>
    intro ν hν
    have := hν.1
    rw [Reference.restart, Measure.bind_apply hS (Kernel.aemeasurable _)]
    refine (lintegral_mono_ae (g := fun _ => δ) ?_).trans (by simp)
    filter_upwards [(ae_iff.mpr hν.2 : ∀ᵐ V ∂ν, V ∈ levelSupport D r.t true 0)] with V hV
    have hfix : ∀ᵐ z ∂E.givenV 0 V, z.v 0 = V :=
      (hL.2.2.2.1 0 V hV).mono fun z hz => hz.1
    have hev : E.givenV 0 V {z | z.q x ≠ z.v 0 x} =
        E.givenV 0 V (Run.q ⁻¹' {q | q x ≠ V x}) := by
      refine measure_congr ?_
      filter_upwards [hfix] with z hz
      change (z.q x ≠ z.v 0 x) = (z.q x ≠ V x)
      rw [hz]
    have hset : MeasurableSet {q : Level s true 0 | q x ≠ V x} :=
      (measurableSet_eq_fun (measurable_pi_apply x) measurable_const).compl
    rw [hev, ← Measure.map_apply hq hset, hL.2.2.2.2.1 V hV]
    exact hδ V hV
  | succ i ih =>
    intro ν hν
    have hm := measurable_prefix (s := s) i.castSucc
    let S : Set (Prefix s true i.castSucc) :=
      {p | p.1 x ≠ p.2 ⟨0, Fin.zero_le _⟩ x}
    have hS' : MeasurableSet S :=
      (measurableSet_eq_fun ((measurable_pi_apply x).comp measurable_fst)
        ((measurable_pi_apply x).comp
          ((measurable_pi_apply _).comp measurable_snd))).compl
    have he : {z : Run s true | z.q x ≠ z.v 0 x} = Run.prefix i.castSucc ⁻¹' S := rfl
    rw [he, ← Measure.map_apply hm hS', restart_succ hL i ν hν, Measure.map_apply hm hS', ← he]
    exact ih _ (step_supported hM i (hstep i) ν hν)

end SigmaModel.CalScalarRelativeTail
