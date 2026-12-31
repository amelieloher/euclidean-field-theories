module

public import SigmaModel.Defs.Cal.Transitions
public import SigmaModel.Proofs.Cal.RestrictedCoupling.AppendLaw

/-!
# The fields of the reference experiment as random variables
Used for `CalEntropyTransfer` and `CalEntropyChordTransfer`, P2:L4728: measurability of the input
and result of every transition, the Markov property of its kernel, and the measurable filling of a
window.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalEntropyTransfer

open Compact Stiff Cal CalRestrictedCoupling

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Cal.Rules}
  {E : Reference D true}

/-- The vertex output is measurable in the draws. -/
theorem measurable_vertexOutput (hE : E.Valid r) (i : Fin (s.J+1)) :
    Measurable (output (R := s.sideAt true i) (K := s.mesh) E.samplers) := by
  obtain ⟨-, -, ⟨cK, -, hS⟩, -⟩ := hE
  exact measurable_samplerOutput hs.2.2.2.1 hS

theorem measurable_level (i : Fin (s.J+1)) :
    Measurable (Run.v (s := s) (ref := true) i) :=
  (measurable_pi_apply i).comp measurable_fst.snd

theorem measurable_appendOutput (hE : E.Valid r) (i : Fin (s.J+1)) :
    Measurable (Run.M (s := s) (ref := true) E.samplers i) :=
  (measurable_vertexOutput hE i).comp ((measurable_pi_apply i).comp measurable_snd.snd)

theorem measurable_endOutput (hE : E.Valid r) :
    Measurable (fun z : Run s true =>
      output (R := s.sideAt true (Fin.last s.J)) (K := s.mesh) E.samplers z.ω) :=
  (measurable_vertexOutput hE (Fin.last s.J)).comp measurable_snd.fst

theorem measurable_transitionInput (hE : E.Valid r) (tr : Transition s) :
    Measurable (tr.input E) := by
  cases tr with
  | backward i => exact measurable_level _
  | forward i => exact measurable_level _
  | append i undo =>
    cases undo with
    | false => exact measurable_level _
    | true => exact measurable_appendOutput hE i
  | terminal undo =>
    cases undo with
    | false => exact measurable_level _
    | true => exact measurable_endOutput hE

theorem measurable_transitionResult (hE : E.Valid r) (tr : Transition s) :
    Measurable (tr.result E) := by
  cases tr with
  | backward i => exact measurable_level _
  | forward i => exact measurable_level _
  | append i undo =>
    cases undo with
    | false => exact measurable_appendOutput hE i
    | true => exact measurable_level _
  | terminal undo =>
    cases undo with
    | false => exact measurable_endOutput hE
    | true => exact measurable_level _

theorem isMarkov_transitionKernel (hE : E.Valid r) (tr : Transition s) :
    IsMarkovKernel (tr.kernel E) := by
  have hM : E.Markov := hE.2.2.2.1
  obtain ⟨-, -, hterm, hsteps, happ, hobs, hgiven, -⟩ := hM
  have key : ∀ {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
      (κ : Kernel α β), IsMarkovKernel κ → ∀ f : β → γ, Measurable f →
      IsMarkovKernel (κ.map f) := fun κ h f hf => Kernel.IsMarkovKernel.map κ hf
  cases tr with
  | backward i => exact hsteps i
  | forward i => exact key _ (hgiven i.castSucc) _ (measurable_level i.succ)
  | append i undo =>
    cases undo with
    | false => exact key _ (hobs i) _ (measurable_vertexOutput hE i)
    | true => exact happ i
  | terminal undo =>
    cases undo with
    | false => exact key _ (hobs _) _ (measurable_vertexOutput hE (Fin.last s.J))
    | true => exact hterm

/-- The spin sphere is not empty. -/
theorem nonempty_spin (hs : s.Valid) : Nonempty (Sph s.n) := by
  have : Nontrivial (Amb s.n) := by
    have : 0 < s.n := by
      have := hs.1
      omega
    have : Nonempty (Fin s.n) := ⟨⟨0, this⟩⟩
    infer_instance
  exact (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype

/-- A configuration on a window extends measurably to the whole grid. -/
theorem exists_fill {I α : Type*} [DecidableEq I] [MeasurableSpace α] [Nonempty α]
    (B : Finset I) :
    ∃ ext : (B → α) → (I → α), Measurable ext ∧ ∀ u, restrictField B (ext u) = u := by
  classical
  refine ⟨fun u x => if h : x ∈ B then u ⟨x, h⟩ else Classical.arbitrary α, ?_, fun u => ?_⟩
  · refine measurable_pi_iff.mpr fun x => ?_
    by_cases h : x ∈ B
    · simp only [h, dite_true]
      exact measurable_pi_apply (⟨x, h⟩ : B)
    · simp only [h, dite_false]
      exact measurable_const
  · funext x
    simp [restrictField, x.2]

theorem measurable_restrictField {I α : Type*} [MeasurableSpace α] (B : Finset I) :
    Measurable (restrictField B : (I → α) → (B → α)) :=
  measurable_pi_iff.mpr fun x => measurable_pi_apply x.val

end SigmaModel.CalEntropyTransfer
