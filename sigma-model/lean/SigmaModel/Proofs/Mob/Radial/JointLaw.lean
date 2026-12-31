module

public import SigmaModel.Proofs.Spin.Grouped.History

/-!
# Adjacent-level laws
The disintegration for the average energy estimate L5222–L5235 and
its reading under a longer history.
-/

public section

namespace SigmaModel.MobRadialBounds

open MeasureTheory ProbabilityTheory SpinPredictionBounds
open scoped ENNReal

theorem spinJoint_probability {n i : ℕ} {X : TorusChain} {g : ℕ → StepGrid}
    {b : ℕ → ℝ} {β : ℝ} {A : ℕ → ℝ}
    (hn : 3 ≤ n) (hcomp : X.IsCompatible g (i+1))
    (hr : ∀ k < i+1, (g k).IsRegular A ∧ 0 < b k) :
    IsProbabilityMeasure (X.spinJoint (n := n) g b β i) := by
  let : IsProbabilityMeasure (X.locMarginal (n := n) g b β (i+1)) :=
    (LocHistoryMarginals.proof n hn g A b β (i+1) X hcomp hr).2 ⟨i+1,by omega⟩ |>.2.2.1
  let : IsMarkovKernel (LocHistoryProof.bayesKernel (n := n) X g b β i) :=
    LocHistoryProof.bayes_markov X g b β BlockKernel.proof A (by omega) hr i (by omega)
  rw [← (joint_swap (β := β) hn hcomp hr (n := n)).map_eq]
  exact (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance

theorem spinJoint_fubini {n i : ℕ} {X : TorusChain} {g : ℕ → StepGrid}
    {b : ℕ → ℝ} {β : ℝ} {A : ℕ → ℝ}
    (hn : 3 ≤ n) (hcomp : X.IsCompatible g (i+1))
    (hr : ∀ k < i+1, (g k).IsRegular A ∧ 0 < b k)
    (f : Config (X.Grp i) n × Config (X.Grp (i+1)) n → ℝ)
    (hf : Integrable f (X.spinJoint g b β i)) :
    (∫ q, f q ∂X.spinJoint g b β i) =
      ∫ v, (∫ q, f (q,v) ∂X.locBelow g b β i v)
        ∂(X.spinJoint g b β i).map Prod.snd := by
  let ν := X.locMarginal (n := n) g b β (i+1)
  let B := LocHistoryProof.bayesKernel (n := n) X g b β i
  let : IsProbabilityMeasure ν :=
    (LocHistoryMarginals.proof n hn g A b β (i+1) X hcomp hr).2 ⟨i+1,by omega⟩ |>.2.2.1
  let : IsMarkovKernel B :=
    LocHistoryProof.bayes_markov X g b β BlockKernel.proof A (by omega) hr i (by omega)
  have hB (v : Config (X.Grp (i+1)) n) : B v = X.locBelow g b β i v :=
    LocHistoryProof.bayes_eq_below X g b β BlockKernel.proof A (by omega) hr i (by omega) v
  have hswap : (ν ⊗ₘ B).map Prod.swap = X.spinJoint g b β i :=
    (joint_swap (β := β) hn hcomp hr (n := n)).map_eq
  have hν : (X.spinJoint (n := n) g b β i).map Prod.snd = ν := by
    rw [← hswap, Measure.map_map measurable_snd measurable_swap]
    change (ν ⊗ₘ B).map Prod.fst = ν
    exact Measure.fst_compProd ν B
  rw [← hswap] at hf
  rw [hν, ← hswap, integral_map measurable_swap.aemeasurable hf.aestronglyMeasurable]
  have hf' := (integrable_map_measure hf.aestronglyMeasurable measurable_swap.aemeasurable).mp hf
  change (∫ q, (f ∘ Prod.swap) q ∂ν ⊗ₘ B) = _
  rw [Measure.integral_compProd hf']
  simp_rw [hB]
  rfl

end SigmaModel.MobRadialBounds
