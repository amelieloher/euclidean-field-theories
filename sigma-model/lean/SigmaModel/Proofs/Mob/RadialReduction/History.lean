module

public import SigmaModel.Proofs.Spin.ErrorFields.JointBudget

/-!
# Reading adjacent levels of the observation history
L5222–L5235. The weak-divergence estimate uses the input-output joint law;
it is the same law at every longer compatible history.
-/

public section

namespace SigmaModel.MobRadialReduction

open MeasureTheory ProbabilityTheory

/-- The averaged weak-divergence Fubini hypothesis for the actual joint law. -/
theorem spin_joint_fubini {n i : ℕ} {X : TorusChain} {g : ℕ → StepGrid}
    {b : ℕ → ℝ} {β : ℝ} {Ag : ℕ → ℝ} (hn : 3 ≤ n)
    (hX : X.IsCompatible g (i+1))
    (hr : ∀ k < i+1, (g k).IsRegular Ag ∧ 0 < b k) :
    let μ := X.spinJoint (n := n) g b β i
    ∀ h : Config (X.Grp i) n × Config (X.Grp (i+1)) n → ℝ, Integrable h μ →
      (∫ q, h q ∂μ) =
        ∫ V, (∫ q, h (q,V) ∂X.locBelow g b β i V) ∂μ.map Prod.snd := by
  intro μ h hh
  let ν := X.locMarginal (n := n) g b β (i+1)
  let B := LocHistoryProof.bayesKernel (n := n) X g b β i
  let : IsProbabilityMeasure ν :=
    (LocHistoryMarginals.proof n hn g Ag b β (i+1) X hX hr).2 ⟨i+1,by omega⟩ |>.2.2.1
  let : IsMarkovKernel B :=
    LocHistoryProof.bayes_markov X g b β BlockKernel.proof Ag (by omega) hr i (by omega)
  have hswap := SpinPredictionBounds.joint_swap (β := β) hn hX hr
  have hsnd := (SpinErrorFieldsBounds.joint_marginals (β := β) hn hX hr).2
  change Integrable h (X.spinJoint g b β i) at hh
  rw [← hswap.map_eq] at hh
  rw [hsnd.map_eq]
  change (∫ q, h q ∂X.spinJoint g b β i) = _
  rw [← hswap.map_eq, integral_map measurable_swap.aemeasurable hh.aestronglyMeasurable]
  have hh' : Integrable (h ∘ Prod.swap) (ν ⊗ₘ B) :=
    (integrable_map_measure hh.aestronglyMeasurable measurable_swap.aemeasurable).mp hh
  change (∫ q, (h ∘ Prod.swap) q ∂ν ⊗ₘ B) = _
  rw [Measure.integral_compProd hh']
  simp only [Function.comp_apply,Prod.swap_prod_mk]
  have hbelow (V : Config (X.Grp (i+1)) n) : B V = X.locBelow g b β i V :=
    LocHistoryProof.bayes_eq_below X g b β BlockKernel.proof Ag (by omega) hr i (by omega) V
  simp_rw [hbelow]
  rfl

/-- The joint law of two levels is unchanged when the history is extended. -/
theorem history_joint_preserving {n i k : ℕ} {X : TorusChain} {g : ℕ → StepGrid}
    {b : ℕ → ℝ} {β : ℝ} {Ag : ℕ → ℝ} (hn : 3 ≤ n) (hik : i < k)
    (hX : X.IsCompatible g k) (hr : ∀ u < k, (g u).IsRegular Ag ∧ 0 < b u) :
    MeasurePreserving (fun q : X.LocHistory k n => (q ⟨i,by omega⟩,q ⟨i+1,by omega⟩))
      (X.locHistoryLaw g b β k) (X.spinJoint g b β i) := by
  have h := Tools.history_adjacent_measurePreserving (β := β) hn hX hr
    (⟨i,hik⟩ : Fin k)
  have hX' : X.IsCompatible g (i+1) := fun j hj => hX j (by omega)
  have hswap := SpinPredictionBounds.joint_swap (β := β) hn hX'
    (fun j hj => hr j (by omega))
  exact hswap.comp h

end SigmaModel.MobRadialReduction
