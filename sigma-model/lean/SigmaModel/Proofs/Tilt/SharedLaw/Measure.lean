module

public import SigmaModel.Proofs.Tilt.SharedLaw.Candidates
public import SigmaModel.Proofs.Tilt.SharedLaw.Density

/-!
# Integrating candidate words for TiltSharedLaw (P2:L1823–1830, L5670)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Hist SigmaModel.Tilt
  SigmaModel.HistoryRunLaw
open scoped ENNReal

namespace SigmaModel.TiltSharedLaw

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [Fintype J] [LinearOrder J]
  {n R : ℕ} [NeZero R] (d : StepData X Y (Site R R) J n)

def shapeMeasure (s : Shape J d.budget) :
    Measure ((s.1 → ℝ) × Marks d.rules s) :=
  (Measure.pi fun _ : s.1 => priorityReference).prod
    (Measure.pi (markReference (rules := d.rules) s))

/-- Extend a test on valid full words by zero. -/
def fullTest (H : d.Word → ℝ≥0∞) : d.Word → ℝ≥0∞ := (fullWords d).indicator H

omit [Fintype X] [Fintype Y] [NeZero R] in
theorem measurable_fullTest {H : d.Word → ℝ≥0∞} (hH : Measurable H) :
    Measurable (fullTest d H) :=
  hH.indicator measurableSet_fullWords

omit [Fintype X] [Fintype Y] [NeZero R] in
theorem lintegral_wordDraw (hn : ∀ j, (d.rules j).Normalized) (r : State X Y n)
    {H : d.Word → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ g, H g ∂wordDraw d r =
      ∑ s : Shape J d.budget, ∫⁻ q,
        ENNReal.ofReal (d.forwardDensity ∅ r ⟨s,q⟩) * fullTest d H ⟨s,q⟩
        ∂shapeMeasure d s := by
  classical
  have hf : Measurable fun g : d.Word => ENNReal.ofReal (d.forwardDensity ∅ r g) := by
    intro E hE
    refine MovesMixture.measurableSet_sigma_iff.mpr fun s => ?_
    exact ((measurable_forwardDensity_shape hn ∅ s).comp measurable_prodMk_right) hE
  change (∫⁻ g, H g ∂(wordReference.restrict (fullWords d)).withDensity _) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hf hH, ← lintegral_indicator measurableSet_fullWords]
  rw [wordReference, lintegral_sum_measure, tsum_fintype]
  refine Finset.sum_congr rfl fun s _ =>
    ((MovesMixture.measurableEmbedding_sigmaMk s).lintegral_map _).trans ?_
  apply lintegral_congr
  intro q
  by_cases h : (⟨s,q⟩ : d.Word) ∈ fullWords d <;> simp [fullTest, h, Pi.mul_apply]

variable {Ω : J → Type} [∀ j, MeasurableSpace (Ω j)]
  (ν : ∀ j, Measure (Ω j)) (out : ∀ j, State X Y n × Ω j → Unit ⊕ (d.rules j).Mark)
  (differ : ∀ j, Set ((State X Y n × State X Y n) × Ω j)) (K : ℝ)

omit [Fintype X] [Fintype Y] [NeZero R] in
private theorem lintegral_candidate_at_priority (hn : ∀ j, (d.rules j).Normalized)
    (hs : ∀ j, IsSampler (d.rules j) (ν j) (out j) (differ j) K)
    (r : State X Y n) (s : Shape J d.budget) (p : s.1 → ℝ)
    {H : d.Word → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ w : (j : J) → Fin (d.budget+1) → Ω j,
      fullTest d H ⟨s,(p,replay d out (fun i => (s.2.2 i).1) r (readSchedule _ w))⟩
        ∂Measure.pi (fun j => Measure.pi fun _ : Fin (d.budget+1) => ν j) =
      ∫⁻ u : Marks d.rules s, ENNReal.ofReal (d.forwardDensity ∅ r ⟨s,(p,u)⟩) *
        fullTest d H ⟨s,(p,u)⟩ ∂Measure.pi (markReference (rules := d.rules) s) := by
  classical
  let : ∀ j, IsProbabilityMeasure (ν j) := fun j => (hs j).prob
  let t := s.2.2
  let U := replay d out (fun i => (t i).1) r
  let G (u : Marks d.rules s) := fullTest d H (⟨s,(p,u)⟩ : d.Word)
  have hU : Measurable U :=
    (measurable_replay d out hn (fun j => (hs j).measurable) _).comp measurable_prodMk_left
  have hG : Measurable G :=
    (measurable_fullTest d hH).comp
      ((MovesMixture.measurableEmbedding_sigmaMk s).measurable.comp measurable_prodMk_left)
  have hc : Measurable (fun w => G (U w)) := hG.comp hU
  have hseed := measurePreserving_readSchedule (N := d.budget) (fun i => (t i).1)
    (Nat.le_of_lt_succ s.2.1.isLt) ν
  have hflag (u : Marks d.rules s) :
      (if ∀ i, (u i).isRight = (t i).2 then G u else 0) = G u := by
    by_cases hb : ∀ i, (u i).isRight = (t i).2
    · exact ite_eq_left hb
    · refine (ite_eq_right hb).trans (Set.indicator_of_notMem (fun hv => hb (fun i => ?_)) H).symm
      have hi := (hv.1.2.1 i).2.1
      change (u i).getRight?.isSome = (t i).2 at hi
      exact (show (u i).isRight = (u i).getRight?.isSome by cases u i <;> rfl).trans hi
  calc
    _ = ∫⁻ w, G (U w) ∂Measure.pi (fun i => ν (t i).1) := hseed.lintegral_comp hc
    _ = ∫⁻ w, (if ∀ i, (U w i).isRight = (t i).2 then G (U w) else 0)
        ∂Measure.pi (fun i => ν (t i).1) := lintegral_congr fun w => (hflag (U w)).symm
    _ = ∫⁻ u, runDens ∅ (fun _ => 0) r (scheduledAttempts d (fun i => (t i).1) u) *
        G u ∂Measure.pi (markReference (rules := d.rules) s) :=
      lintegral_replay_shape d ν out differ K hs hn t r (fun _ => 0) hG
    _ = _ := lintegral_congr fun u => congrArg (· * G u)
      (ofReal_forwardDensity hn ∅ r (⟨s,(p,u)⟩ : d.Word)).symm

omit [Fintype X] [Fintype Y] [NeZero R] in
theorem lintegral_candidate (hn : ∀ j, (d.rules j).Normalized)
    (hs : ∀ j, IsSampler (d.rules j) (ν j) (out j) (differ j) K)
    (r : State X Y n) (s : Shape J d.budget) {H : d.Word → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ ω, fullTest d H (candidate d out s (r,ω)) ∂seedLaw ν d.budget =
      ∫⁻ q, ENNReal.ofReal (d.forwardDensity ∅ r ⟨s,q⟩) * fullTest d H ⟨s,q⟩
        ∂shapeMeasure d s := by
  let : ∀ j, IsProbabilityMeasure (ν j) := fun j => (hs j).prob
  let : ∀ i, IsProbabilityMeasure (markReference (rules := d.rules) s i) := fun i =>
    isProbability_markRef hn (s.2.2 i).1 (s.2.2 i).2
  let G (q : (s.1 → ℝ) × Marks d.rules s) :=
    ENNReal.ofReal (d.forwardDensity ∅ r ⟨s,q⟩) * fullTest d H ⟨s,q⟩
  have hG : Measurable G :=
    ((measurable_forwardDensity_shape hn ∅ s).comp measurable_prodMk_right).mul
      ((measurable_fullTest d hH).comp (MovesMixture.measurableEmbedding_sigmaMk s).measurable)
  have hcan : Measurable (fun ω => fullTest d H (candidate d out s (r,ω))) :=
    (measurable_fullTest d hH).comp ((measurable_candidate d out hn
      (fun j => (hs j).measurable) s).comp measurable_prodMk_left)
  let h (p : s.1 → ℝ) := ∫⁻ u, G (p,u) ∂Measure.pi (markReference (rules := d.rules) s)
  have hh : Measurable h := hG.lintegral_prod_right'
  have hP := measurePreserving_pi_subfamily (fun _ : J => priorityReference)
    (e := (Subtype.val : s.1 → J)) Subtype.val_injective
  calc
    _ = ∫⁻ p : J → ℝ, ∫⁻ w, fullTest d H (candidate d out s (r,(p,w)))
          ∂Measure.pi (fun j => Measure.pi fun _ : Fin (d.budget+1) => ν j)
          ∂Measure.pi (fun _ : J => priorityReference) := lintegral_prod _ hcan.aemeasurable
    _ = ∫⁻ p : J → ℝ, h (fun j : s.1 => p j) ∂Measure.pi (fun _ : J => priorityReference) :=
      lintegral_congr fun p => by
        simpa only [candidate, h, G] using
          lintegral_candidate_at_priority d ν out differ K hn hs r s (fun j => p j) hH
    _ = ∫⁻ p, h p ∂Measure.pi (fun _ : s.1 => priorityReference) := hP.lintegral_comp hh
    _ = _ := (lintegral_prod G hG.aemeasurable).symm

end

end SigmaModel.TiltSharedLaw

