module

public import SigmaModel.Proofs.Del.PairedReverse.Density

/-!
# Assembly of p.del.reverse
Assembly of p.del.reverse from `DelReverseDensity`, `DelReverseBias` and the two Hist
statements. P2:L3742-3846.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad SigmaModel.Del
open MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

namespace SigmaModel.DelPairedReverse

theorem measurableSet_avoid {g : Grid} [LinearOrder g.TestLabel]
    (p : StepData g.X g.Y g.Y g.TestLabel 3) (F : Finset g.Y) :
    MeasurableSet {γ : p.Collection | ∀ a ∈ memberList γ, Disjoint a.sites F} := by
  have h : {γ : p.Collection | ∀ a ∈ memberList γ, Disjoint a.sites F} =
      ⋂ j, (fun γ : p.Collection => γ j) ⁻¹'
        {u | ∀ a, u = Sum.inr a → Disjoint a.sites F} := by
    ext γ
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,Set.mem_preimage]
    constructor
    · intro h j a ha
      refine h a ?_
      unfold memberList members
      refine List.mem_filterMap.2 ⟨j,?_,by simp [ha]⟩
      simp [ha]
    · intro h a ha
      obtain ⟨j,hj⟩ := mem_memberList ha
      exact h j a hj
  rw [h]
  refine MeasurableSet.iInter fun j => (measurable_pi_apply j) ?_
  rw [measurableSet_sum_iff]
  refine ⟨?_,?_⟩
  · convert MeasurableSet.univ using 1
    ext u; simp
  · have key : ∀ s : Hist.Shape g.TestLabel p.budget, MeasurableSet
        ((fun m : (s.1 → ℝ) × Marks p.rules s => (⟨s,m⟩ : p.Word)) ⁻¹'
          (Sum.inr ⁻¹' {u : Unit ⊕ p.Word | ∀ a, u = Sum.inr a → Disjoint a.sites F})) := by
      intro s
      by_cases hs : Disjoint (s.1.biUnion fun j => (p.rules j).patch) F
      · convert MeasurableSet.univ using 1
        ext m
        simp only [Set.mem_preimage,Set.mem_ofPred_eq,Set.mem_univ,iff_true]
        intro a ha
        cases ha
        exact hs
      · convert MeasurableSet.empty using 1
        ext m
        simp only [Set.mem_preimage,Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false]
        intro h
        exact hs (h _ rfl)
    exact MeasurableSpace.measurableSet_iInf.2 key

theorem measurable_cut {g : Grid} [LinearOrder g.TestLabel]
    (p : StepData g.X g.Y g.Y g.TestLabel 3) (F : Finset g.Y) (χ : PassProfile (1/2) 1)
    (v : ℝ) : Measurable (fun z : Config g.X 3 × (Config g.X 3 × p.Collection) =>
      DelJointCut p F z.1 χ v z.2) := by
  unfold DelJointCut
  refine Measurable.ite ((measurable_snd.comp measurable_snd) (measurableSet_avoid p F)) ?_
    measurable_const
  refine Finset.measurable_prod _ fun x _ => ?_
  have hχ : Measurable χ.f := χ.smooth.continuous.measurable
  refine hχ.comp (Measurable.div_const ?_ _)
  exact ((measurable_pi_apply x).comp (measurable_fst.comp measurable_snd)).dist
    ((measurable_pi_apply x).comp measurable_fst)

theorem cut_bounds {g : Grid} [LinearOrder g.TestLabel]
    (p : StepData g.X g.Y g.Y g.TestLabel 3) (F : Finset g.Y) (S : Config g.X 3)
    (χ : PassProfile (1/2) 1) (v : ℝ) (z : Config g.X 3 × p.Collection) :
    0 ≤ DelJointCut p F S χ v z ∧ DelJointCut p F S χ v z ≤ 1 := by
  unfold DelJointCut
  split
  · exact ⟨Finset.prod_nonneg fun x _ => (χ.bounds _).1,
      Finset.prod_le_one₀ (fun x _ => (χ.bounds _).1) fun x _ => (χ.bounds _).2⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem cut_avoid {g : Grid} [LinearOrder g.TestLabel]
    {p : StepData g.X g.Y g.Y g.TestLabel 3} {F : Finset g.Y} {S : Config g.X 3}
    {χ : PassProfile (1/2) 1} {v : ℝ} {z : Config g.X 3 × p.Collection}
    (h : 0 < DelJointCut p F S χ v z) : ∀ a ∈ memberList z.2, Disjoint a.sites F := by
  by_contra h0
  unfold DelJointCut at h
  rw [ite_eq_right h0] at h
  exact lt_irrefl _ h

theorem centres_smooth {g : Grid} {τ : ℝ} {j : ℕ} {S : Config g.Y 3 → Config g.X 3}
    (hτ : 0 < τ) (h : g.LocalCentres τ j S) :
    ContDiffOn ℝ ∞ (normalizedExtension (fun V x => (S V x : Amb 3)))
      (ambientChart (chart τ)) := by
  have hsub : ambientChart (chart τ : Set (Config g.Y 3)) ⊆ ambientChart (chart (4*τ)) := by
    rintro v ⟨hv,h⟩
    exact ⟨hv,fun e => (h e).trans (by linarith)⟩
  have he : normalizedExtension (fun V x => (S V x : Amb 3)) =
      fun v x => normalizedExtension (fun V => (S V x : Amb 3)) v := by
    funext v x
    unfold normalizedExtension
    split <;> rfl
  rw [he,contDiffOn_pi]
  exact fun x => (h.2.2 x).mono hsub

theorem cut_profile : Nonempty (PassProfile (1/2) 1) := by
  refine ⟨⟨fun t => Real.smoothTransition (2-2*t), ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact Real.smoothTransition.contDiff.comp (by fun_prop)
  · intro s t h
    exact Real.smoothTransition.monotone (by linarith)
  · intro t ht
    exact Real.smoothTransition.one_of_one_le (by linarith)
  · intro t ht
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  · exact fun t => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

end SigmaModel.DelPairedReverse
