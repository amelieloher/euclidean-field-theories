module

public import SigmaModel.Proofs.Prob.Sampler.Sampling

/-!
# A bounded measurable function of the sites of a window, from a compact support
General lemma for `CalPosteriorCovariance`, P2:L4701: a function on configurations is evaluated on
a measurable completion, inside a closed set, of the values on a window.
-/

public section

namespace SigmaModel

/-- Given a closed set `S` of configurations with values in a compact metric space, a window `W`
and a bounded measurable function `H`, there is a bounded measurable function which reads only the
window and whose value at a point of `S` is the value of `H` at a point of `S` with the same
window. -/
theorem exists_window_completion {ι X : Type*} [Fintype ι] [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (S : Set (ι → X)) (hS : IsClosed S) (W : Set ι)
    (H : (ι → X) → ℝ) (hH : Measurable H) (B : ℝ) (hB : ∀ q, |H q| ≤ B) :
    ∃ H' : (ι → X) → ℝ, Measurable H' ∧ (∀ q, |H' q| ≤ B) ∧
      (∀ q q', Set.EqOn q q' W → H' q = H' q') ∧
      ∀ q ∈ S, ∃ q' ∈ S, Set.EqOn q q' W ∧ H' q = H q' := by
  classical
  let π : (ι → X) → (W → X) := fun q w => q w
  have hπ : Continuous π := continuous_pi fun w => continuous_apply _
  let D : Set ((W → X) × (ι → X)) := {p | p.2 ∈ S ∧ π p.2 = p.1}
  have hD : IsClosed D :=
    (hS.preimage continuous_snd).inter (isClosed_eq (hπ.comp continuous_snd) continuous_fst)
  obtain ⟨f, hf, hfD⟩ := ProbCompactCompletion.proof (W → X) (ι → X) D hD
  have hT : MeasurableSet (Prod.fst '' D) :=
    (hD.isCompact.image continuous_fst).isClosed.measurableSet
  let g : (W → X) → ℝ := fun a => if h : a ∈ Prod.fst '' D then H (f ⟨a, h⟩) else 0
  have hg : Measurable g :=
    Measurable.dite (f := fun a : (Prod.fst '' D) => H (f a)) (g := fun _ => (0 : ℝ))
      (hH.comp hf) measurable_const hT
  refine ⟨fun q => g (π q), hg.comp hπ.measurable, fun q => ?_, fun q q' h => ?_, fun q hq => ?_⟩
  · dsimp only [g]
    split_ifs
    · exact hB _
    · simpa using (abs_nonneg _).trans (hB q)
  · exact congrArg g (funext fun w => h w.2)
  · have hmem : π q ∈ Prod.fst '' D := ⟨(π q, q), ⟨hq, rfl⟩, rfl⟩
    refine ⟨f ⟨π q, hmem⟩, (hfD ⟨π q, hmem⟩).1, fun w hw => ?_, dite_eq_left hmem⟩
    exact (congrFun (hfD ⟨π q, hmem⟩).2 ⟨w, hw⟩).symm

end SigmaModel
