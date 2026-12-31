module

public import SigmaModel.Statements.Tilt.Shared
public import SigmaModel.Proofs.Tilt.SharedLaw.Selection
public import SigmaModel.Proofs.Tilt.SharedLaw.Measure

/-!
# TiltSharedLaw (P2:L1781–1833, L5668–5675)
The shared run has the full word law for every input in the support.
-/

public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Hist SigmaModel.Tilt
  SigmaModel.HistoryRunLaw
open scoped ENNReal

namespace SigmaModel.TiltSharedLaw

variable {X Y J : Type} [Fintype X] [Fintype Y] [Fintype J] [LinearOrder J]
  {n R : ℕ} [NeZero R] (d : StepData X Y (Site R R) J n)
  {Ω : J → Type} [∀ j, MeasurableSpace (Ω j)]
  (ν : ∀ j, Measure (Ω j)) (out : ∀ j, State X Y n × Ω j → Unit ⊕ (d.rules j).Mark)
  (differ : ∀ j, Set ((State X Y n × State X Y n) × Ω j)) (K : ℝ)
  (hs : ∀ j, IsSampler (d.rules j) (ν j) (out j) (differ j) K)

omit [Fintype X] [Fintype Y] [LinearOrder J] [NeZero R] in
private theorem ae_seed_priorities [∀ j, IsProbabilityMeasure (ν j)] :
    ∀ᵐ ω ∂seedLaw ν d.budget, ∀ j, ω.1 j ∈ Set.Icc (0 : ℝ) 1 := by
  unfold seedLaw
  refine (Measure.quasiMeasurePreserving_fst (μ := Measure.pi fun _ : J => priorityReference)
    (ν := Measure.pi fun j => Measure.pi fun _ : Fin (d.budget+1) => ν j)).ae
      (p := fun p => ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) ?_
  exact ae_all_iff.mpr fun j => (Measure.quasiMeasurePreserving_eval _ j).ae
    (ae_restrict_mem measurableSet_Icc)

include hs in
private theorem ae_full_candidate {C c₀ cPath : ℝ} {P : ℕ} (hd : RuleProperties d C P c₀ cPath)
    {r : State X Y n} (hr : r ∈ d.inputSupport) :
    ∀ᵐ ω ∂seedLaw ν d.budget, ∃ s, candidate d out s (r,ω) ∈ fullWords d := by
  let : ∀ j, IsProbabilityMeasure (ν j) := fun j => (hs j).prob
  filter_upwards [ae_seed_priorities d ν] with ω hω
  exact exists_full_candidate d out hd (fun j => (hs j).support) (r,ω) hr hω

omit [Fintype X] [Fintype Y] [NeZero R] [∀ j, MeasurableSpace (Ω j)] in
private theorem sum_candidate_test {r : State X Y n} {ω : Seeds J Ω d.budget}
    {s : Shape J d.budget} (hs : candidate d out s (r,ω) ∈ fullWords d)
    (H : d.Word → ℝ≥0∞) :
    ∑ t : Shape J d.budget, fullTest d H (candidate d out t (r,ω)) =
      H (selectWord d out (r,ω)) := by
  classical
  rw [Finset.sum_eq_single s]
  · rw [selectWord_eq d out hs]
    exact Set.indicator_of_mem hs H
  · intro t _ ht
    exact Set.indicator_of_notMem (fun hv => ht (full_candidate_unique d out hv hs)) H
  · exact fun h => (h (Finset.mem_univ s)).elim

include hs in
private theorem selectWord_map {C c₀ cPath : ℝ} {P : ℕ} (hd : RuleProperties d C P c₀ cPath)
    {r : State X Y n} (hr : r ∈ d.inputSupport) :
    (seedLaw ν d.budget).map (fun ω => selectWord d out (r,ω)) = wordDraw d r := by
  have hW : Measurable (fun ω => selectWord d out (r,ω)) :=
    (measurable_selectWord d out hd.normalized (fun j => (hs j).measurable)).comp
      measurable_prodMk_left
  refine Measure.ext fun E hE => ?_
  let H : d.Word → ℝ≥0∞ := E.indicator 1
  have hH : Measurable H := measurable_const.indicator hE
  rw [← lintegral_indicator_one hE, ← lintegral_indicator_one (μ := wordDraw d r) hE,
    lintegral_map hH hW, lintegral_wordDraw d hd.normalized r hH]
  have hterm : ∀ s : Shape J d.budget,
      Measurable (fun ω => fullTest d H (candidate d out s (r,ω))) := fun s =>
    (measurable_fullTest d hH).comp ((measurable_candidate d out hd.normalized
      (fun j => (hs j).measurable) s).comp measurable_prodMk_left)
  simp_rw [← lintegral_candidate d ν out differ K hd.normalized hs r _ hH]
  rw [← lintegral_finsetSum _ fun s _ => hterm s]
  apply lintegral_congr_ae
  filter_upwards [ae_full_candidate d ν out differ K hs hd hr] with ω ⟨s, hs'⟩
  exact (sum_candidate_test d out hs' H).symm

end SigmaModel.TiltSharedLaw

namespace SigmaModel

open TiltSharedLaw in
theorem TiltSharedLaw.proof : TiltSharedLaw.Stmt := by
  intro n _ C P c₀ cPath _ _ _ R _ _ X Y J _ _ _ _ _ _ d hd _ Ω _ ν out differ K hs
  refine ⟨selectWord d out, measurable_selectWord d out hd.normalized
    (fun j => (hs j).measurable), fun r hr => ⟨?_, selectWord_map d ν out differ K hs hd hr⟩⟩
  filter_upwards [ae_full_candidate d ν out differ K hs hd hr] with ω ⟨s, hs'⟩
  rw [selectWord_eq d out hs']
  exact ⟨hs'.1, hs'.2, candidate_attempts d out s (r,ω) hs'⟩

end SigmaModel

