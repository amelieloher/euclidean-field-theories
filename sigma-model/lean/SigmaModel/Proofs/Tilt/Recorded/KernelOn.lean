module

public import Mathlib.Probability.Kernel.Basic

/-!
# A Markov kernel from a family which is measurable on a set (P2:L5554–5563)

A general lemma used for the record kernels of `TiltRecordedReference`: probability measures given
on a set `C`, measurably there, agree on every measurable `T ⊆ C` with a Markov kernel.
-/

public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel.TiltRecordedReference

theorem exists_kernel_on {A W : Type*} [MeasurableSpace A] [MeasurableSpace W] [Nonempty W]
    {T C : Set A} (hT : MeasurableSet T) (hsub : T ⊆ C) (L : A → Measure W)
    (hL : ∀ B : Set W, MeasurableSet B → Measurable fun a : C => L a B)
    (hp : ∀ a ∈ C, IsProbabilityMeasure (L a)) :
    ∃ K : Kernel A W, IsMarkovKernel K ∧ ∀ a ∈ T, K a = L a := by
  classical
  let z0 : W := Classical.arbitrary _
  have hmeas : Measurable fun a => if a ∈ T then L a else Measure.dirac z0 := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have h1 : Measurable fun a : T => L a.val B := (hL B hB).comp (measurable_inclusion hsub)
    have h2 : Measurable fun _ : (Tᶜ : Set A) => (Measure.dirac z0) B := measurable_const
    have e : (fun a => (if a ∈ T then L a else Measure.dirac z0) B) =
        fun a => if _ : a ∈ T then L a B else (Measure.dirac z0) B := by
      funext a
      split_ifs <;> rfl
    rw [e]
    exact Measurable.dite (s := T) h1 h2 hT
  refine ⟨⟨_, hmeas⟩, ⟨fun a => ?_⟩, fun a ha => ite_eq_left ha⟩
  change IsProbabilityMeasure (if a ∈ T then L a else Measure.dirac z0)
  split_ifs with ha
  · exact hp a (hsub ha)
  · infer_instance

end SigmaModel.TiltRecordedReference
