module

public import Mathlib.Probability.Kernel.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Finite independent products of Markov kernels, for the block couplings at L3830–L3842. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.ResampleCoupled

variable {I : Type*} [Fintype I] {E : Type*} [MeasurableSpace E]
  {V : I → Type*} [∀ i, MeasurableSpace (V i)]

/-- The evaluation of a finite product of probability kernels is measurable. -/
theorem measurable_pi_kernel (K : ∀ i, Kernel E (V i)) [∀ i, IsMarkovKernel (K i)] :
    Measurable (fun x => Measure.pi (fun i => K i x)) := by
  classical
  apply Measure.measurable_of_measurable_coe
  intro s hs
  refine MeasurableSpace.induction_on_inter
    (C := fun s _ => Measurable fun x => Measure.pi (fun i => K i x) s)
    generateFrom_pi.symm isPiSystem_pi ?_ ?_ ?_ ?_ s hs
  · simp
  · rintro t ⟨r, hr, rfl⟩
    simp only [Set.mem_pi, Set.mem_univ, forall_const, Set.mem_ofPred_eq] at hr
    simp only [Measure.pi_pi]
    exact Finset.measurable_prod _ fun i _ => (K i).measurable_coe (hr i)
  · intro t ht hm
    have he (x : E) : Measure.pi (fun i => K i x) tᶜ =
        1 - Measure.pi (fun i => K i x) t := by rw [measure_compl ht (by simp), measure_univ]
    simp_rw [he]
    exact measurable_const.sub hm
  · intro f hf hfm hm
    simp_rw [measure_iUnion hf hfm]
    exact Measurable.tsum hm

/-- The independent product kernel on a finite family of coordinates. -/
@[expose] noncomputable def piKernel (K : ∀ i, Kernel E (V i)) [∀ i, IsMarkovKernel (K i)] :
    Kernel E (∀ i, V i) :=
  ⟨_, measurable_pi_kernel K⟩

@[simp] theorem piKernel_apply (K : ∀ i, Kernel E (V i)) [∀ i, IsMarkovKernel (K i)] (x : E) :
    piKernel K x = Measure.pi (fun i => K i x) := rfl

instance (K : ∀ i, Kernel E (V i)) [∀ i, IsMarkovKernel (K i)] :
    IsMarkovKernel (piKernel K) := ⟨fun x => by rw [piKernel_apply]; infer_instance⟩

/-- The coordinate projections of the product kernel have the prescribed laws. -/
theorem piKernel_eval (K : ∀ i, Kernel E (V i)) [∀ i, IsMarkovKernel (K i)] (x : E) (i : I) :
    (piKernel K x).map (fun v => v i) = K i x := by
  classical
  rw [piKernel_apply, Measure.pi_map_eval]
  simp

end SigmaModel.ResampleCoupled
