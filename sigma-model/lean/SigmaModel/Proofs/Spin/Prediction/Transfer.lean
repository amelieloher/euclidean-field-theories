module

public import SigmaModel.Proofs.Spin.Prediction.Coordinates
public import SigmaModel.Proofs.Spin.Prediction.Defect
public import SigmaModel.Proofs.Tools.History.Norms

/-!
# From the scalar transfer to a conditional tensor error
L3317 and L3537–L3539. Transfer each coordinate and use the actual
two-level history law to change the order of input and output.
-/

public section

namespace SigmaModel.SpinPredictionBounds

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem joint_swap {X : TorusChain} {g : ℕ → StepGrid} {b : ℕ → ℝ}
    {β : ℝ} {A : ℕ → ℝ} {n i : ℕ}
    (hn : 3 ≤ n) (hcomp : X.IsCompatible g (i+1))
    (hr : ∀ k < i+1, (g k).IsRegular A ∧ 0 < b k) :
    MeasurePreserving Prod.swap
      ((X.locMarginal (n := n) g b β (i+1)) ⊗ₘ LocHistoryProof.bayesKernel X g b β i)
      (X.spinJoint g b β i) := by
  have h := Tools.history_adjacent_measurePreserving (β := β) hn hcomp hr
    (⟨i,by omega⟩ : Fin (i+1))
  refine ⟨measurable_swap,?_⟩
  rw [← h.map_eq, Measure.map_map measurable_swap h.measurable]
  rfl

theorem transfer_tensor {X : TorusChain} {g : ℕ → StepGrid} {b : ℕ → ℝ}
    {β : ℝ} {A : ℕ → ℝ} {n l i : ℕ}
    (hn : 3 ≤ n) (hcomp : X.IsCompatible g (i+1))
    (hr : ∀ k < i+1, (g k).IsRegular A ∧ 0 < b k)
    (p : ℝ≥0) (hp : 1 ≤ p) (f : Config (X.Grp i) n → Tensor n l)
    (hf : StronglyMeasurable f) (hb : ∃ C : ℝ, ∀ v, ‖f v‖ ≤ C)
    (Q : Config (X.Grp (i+1)) n → Tensor n l)
    (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ I : Fin l → Fin n, StronglyMeasurable (fun V => Q V I) ∧
      ∃ err : Config (X.Grp i) n × Config (X.Grp (i+1)) n → ℝ,
        SpinLpLe (X.spinJoint g b β i) p err C ∧
        ∀ V, ∃ u : Config (X.Grp i) n → X.Grp i → Amb n,
          SpinWeakDivergence (X.locBelow g b β i V) u
            (fun v => f v I - Q V I - err (v,V))) :
    StronglyMeasurable Q ∧ SpinLpLe (X.locMarginal g b β (i+1)) p
      (fun V => ∫ v, f v-Q V ∂X.locBelow g b β i V)
      ((Fintype.card (Fin l → Fin n) : ℝ)*C) := by
  let B := LocHistoryProof.bayesKernel (n := n) X g b β i
  let μ := X.locMarginal (n := n) g b β (i+1)
  let : IsMarkovKernel B := LocHistoryProof.bayes_markov X g b β BlockKernel.proof A
    (by omega) hr i (by omega)
  let : IsProbabilityMeasure μ :=
    (LocHistoryMarginals.proof n hn g A b β (i+1) X hcomp hr).2 ⟨i+1,by omega⟩ |>.2.2.1
  have hQm : Measurable (fun V => fun I : Fin l → Fin n => Q V I) :=
    Measurable.of_eval fun I => (h I).1.measurable
  have hQ : StronglyMeasurable Q :=
    ((PiLp.continuous_toLp 2 _).measurable.comp hQm).stronglyMeasurable
  refine ⟨hQ,?_⟩
  have heq (V : Config (X.Grp (i+1)) n) : B V = X.locBelow g b β i V :=
    LocHistoryProof.bayes_eq_below X g b β BlockKernel.proof A (by omega) hr i (by omega) V
  have ht := conditional_tensor_error μ B p hp f hf hb Q hQ C hC (fun I => by
    obtain ⟨_,err,herr,hw⟩ := h I
    refine ⟨err ∘ Prod.swap,⟨herr.1.comp_measurable measurable_swap,?_⟩,?_⟩
    · rw [eLpNorm_comp_measurePreserving herr.1.aestronglyMeasurable
        (joint_swap (β := β) hn hcomp hr)]
      exact herr.2
    · intro V
      rw [heq]
      exact hw V)
  simpa only [heq] using ht

end SigmaModel.SpinPredictionBounds
