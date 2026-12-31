module

public import SigmaModel.Proofs.Prob.Rejection.Rejection
public import SigmaModel.Proofs.Prob.Rejection.Acceptance

/-!
# First accepted mark for `CalSimulator`, P2:L4633–4635 and P2:L5670–5674

The first accepted positive-density proposal is measurable in the parameter and the stream.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.CalSimulator

noncomputable section

variable {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]

abbrev ProposalStream (X : Type*) := ℕ → X × unitInterval

def FirstAccept (t : A × X → ℝ) (a : A) (w : ProposalStream X) (k : ℕ) : Prop :=
  (∀ i < k, t (a, (w i).1) < (w i).2.val) ∧ (w k).2.val ≤ t (a, (w k).1)

theorem measurableSet_firstAccept {t : A × X → ℝ} (ht : Measurable t) (k : ℕ) :
    MeasurableSet {z : A × ProposalStream X | FirstAccept t z.1 z.2 k} := by
  have hm (i : ℕ) : Measurable fun z : A × ProposalStream X => z.2 i :=
    (measurable_pi_apply i).comp measurable_snd
  have hq (i : ℕ) : Measurable fun z : A × ProposalStream X => t (z.1, (z.2 i).1) :=
    ht.comp (measurable_fst.prodMk (measurable_fst.comp (hm i)))
  have hu (i : ℕ) : Measurable fun z : A × ProposalStream X => (z.2 i).2.val :=
    measurable_subtype_coe.comp (measurable_snd.comp (hm i))
  refine (MeasurableSet.inter ?_ (measurableSet_le (hu k) (hq k)))
  have he : {z : A × ProposalStream X | ∀ i < k, t (z.1, (z.2 i).1) < (z.2 i).2.val} =
      ⋂ i, ⋂ (_ : i < k), {z : A × ProposalStream X | t (z.1, (z.2 i).1) < (z.2 i).2.val} := by
    ext z
    simp
  change MeasurableSet {z : A × ProposalStream X | ∀ i < k, t (z.1, (z.2 i).1) < (z.2 i).2.val}
  rw [he]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ : i < k =>
    measurableSet_lt (hq i) (hu i)

omit [MeasurableSpace A] [MeasurableSpace X] in
theorem firstAccept_unique {t : A × X → ℝ} {a : A} {w : ProposalStream X} {i j : ℕ}
    (hi : FirstAccept t a w i) (hj : FirstAccept t a w j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim ((not_lt_of_ge hi.2) (hj.1 i h))
  · exact h
  · exact False.elim ((not_lt_of_ge hj.2) (hi.1 j h))

open Classical in
def firstMark (t : A × X → ℝ) (a : A) (w : ProposalStream X) : Unit ⊕ X :=
  if h : ∃ k, FirstAccept t a w k ∧ 0 < t (a, (w k).1) then
    Sum.inr (w h.choose).1
  else Sum.inl ()

omit [MeasurableSpace A] [MeasurableSpace X] in
theorem firstMark_inr_iff (t : A × X → ℝ) (a : A) (w : ProposalStream X) (x : X) :
    firstMark t a w = Sum.inr x ↔
      ∃ k, FirstAccept t a w k ∧ 0 < t (a, (w k).1) ∧ (w k).1 = x := by
  classical
  unfold firstMark
  split_ifs with h
  · constructor
    · intro he
      exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2, Sum.inr.inj he⟩
    · rintro ⟨k, hk, _, rfl⟩
      rw [firstAccept_unique h.choose_spec.1 hk]
  · exact iff_of_false (by simp) fun ⟨k, hk, hp, _⟩ => h ⟨k, hk, hp⟩

theorem measurable_firstMark {t : A × X → ℝ} (ht : Measurable t) :
    Measurable fun z : A × ProposalStream X => firstMark t z.1 z.2 := by
  classical
  let D (k : ℕ) := {z : A × ProposalStream X | FirstAccept t z.1 z.2 k ∧
    0 < t (z.1, (z.2 k).1)}
  have hD (k : ℕ) : MeasurableSet (D k) :=
    (measurableSet_firstAccept ht k).inter (measurableSet_lt measurable_const
      (ht.comp (measurable_fst.prodMk
        (measurable_fst.comp ((measurable_pi_apply k).comp measurable_snd)))))
  intro B hB
  have he : (fun z : A × ProposalStream X => firstMark t z.1 z.2) ⁻¹' B =
      (⋃ k, D k ∩ {z | Sum.inr (z.2 k).1 ∈ B}) ∪
        ((⋃ k, D k)ᶜ ∩ { _z | Sum.inl () ∈ B}) := by
    ext z
    by_cases hz : ∃ k, z ∈ D k
    · obtain ⟨k, hk⟩ := hz
      have heq := (firstMark_inr_iff t z.1 z.2 (z.2 k).1).mpr ⟨k, hk.1, hk.2, rfl⟩
      have hn : z ∉ (⋃ k, D k)ᶜ := fun h => h (mem_iUnion.2 ⟨k, hk⟩)
      simp only [mem_preimage, heq, mem_union, mem_iUnion, mem_inter_iff, mem_ofPred_eq,
        hn, false_and, or_false]
      exact ⟨fun h => ⟨k, hk, h⟩, fun ⟨i, hi, hm⟩ =>
        firstAccept_unique hi.1 hk.1 ▸ hm⟩
    · have heq : firstMark t z.1 z.2 = Sum.inl () := by
        unfold firstMark
        exact dite_eq_right hz
      simp [heq, show ∀ k, z ∉ D k from not_exists.mp hz]
  rw [he]
  exact (MeasurableSet.iUnion fun k => (hD k).inter
    ((measurable_inr.comp (measurable_fst.comp
      ((measurable_pi_apply k).comp measurable_snd))) hB)).union
    ((MeasurableSet.iUnion hD).compl.inter (MeasurableSet.const _))

theorem firstMark_inr_law (ν : Measure X) [IsProbabilityMeasure ν]
    (f : X → ℝ) (C : ℝ) (hC : 1 ≤ C) (hf : Measurable f)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ C) (hi : (∫ x, f x ∂ν) = 1)
    (B : Set X) (hB : MeasurableSet B) :
    probProposalLaw ν {w | firstMark (fun z : Unit × X => f z.2 / C) () w ∈ Sum.inr '' B} =
      ν.withDensity (fun x => ENNReal.ofReal (f x)) B := by
  classical
  have hCp : 0 < C := zero_lt_one.trans_le hC
  let D := B ∩ {x | 0 < f x}
  have hD : MeasurableSet D := hB.inter (measurableSet_lt measurable_const hf)
  let E (k : ℕ) : Set (ProposalStream X) :=
    {w | ∀ i < k, f (w i).1 / C < (w i).2.val} ∩
    {w | (w k).2.val ≤ f (w k).1 / C ∧ (w k).1 ∈ D}
  have he : {w | firstMark (fun z : Unit × X => f z.2 / C) () w ∈ Sum.inr '' B} =
      ⋃ k, E k := by
    ext w
    simp only [mem_ofPred_eq, mem_image, mem_iUnion, E, mem_inter_iff, D]
    constructor
    · rintro ⟨x, hx, heq⟩
      obtain ⟨k, hk, hp, rfl⟩ := (firstMark_inr_iff _ _ _ _).mp heq.symm
      exact ⟨k, hk.1, hk.2, hx, (div_pos_iff_of_pos_right hCp).mp hp⟩
    · rintro ⟨k, hk, hu, hx, hp⟩
      exact ⟨_, hx, ((firstMark_inr_iff _ _ _ _).mpr
        ⟨k, ⟨hk, hu⟩, div_pos hp hCp, rfl⟩).symm⟩
  have hE (k : ℕ) : MeasurableSet (E k) := by
    have h : MeasurableSet {w : ProposalStream X |
        FirstAccept (fun z : Unit × X => f z.2 / C) () w k} :=
      measurable_prodMk_left (measurableSet_firstAccept ((hf.comp measurable_snd).div_const C) k)
    refine (h.inter ((measurable_fst.comp (measurable_pi_apply k)) hD)).congr ?_
    ext w
    exact and_assoc
  have hd : Pairwise fun i j => Disjoint (E i) (E j) := by
    intro i j hij
    refine disjoint_left.mpr fun w hi hj => hij ?_
    exact firstAccept_unique (t := fun z : Unit × X => f z.2 / C)
      (a := ()) ⟨hi.1, hi.2.1⟩ ⟨hj.1, hj.2.1⟩
  rw [he, measure_iUnion hd hE]
  refine ((ProbRejection.proof X ν f C hC hf hb hi).2.2 D hD).trans ?_
  rw [withDensity_apply _ hD, withDensity_apply _ hB]
  rw [← lintegral_indicator hD, ← lintegral_indicator hB]
  refine lintegral_congr fun x => ?_
  rw [indicator_apply, indicator_apply]
  by_cases hx : x ∈ B
  · by_cases hp : 0 < f x
    · simp [D, hx, hp]
    · simp [D, hx, hp, ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hp)]
  · simp [D, hx]

end
end SigmaModel.CalSimulator
