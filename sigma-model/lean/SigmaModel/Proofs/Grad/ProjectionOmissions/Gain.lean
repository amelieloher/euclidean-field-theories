module

public import SigmaModel.Defs.Hist.Observation
public import SigmaModel.Statements.Hist.Omissions
public import SigmaModel.Statements.Compact.Tests
public import SigmaModel.Proofs.Compact.Laws.WeightSupport
public import SigmaModel.Proofs.Hist.Omission.Site
public import SigmaModel.Proofs.Hist.ForcedLast.Proof
public import SigmaModel.Proofs.Hist.JointLaw.Main
public import SigmaModel.Proofs.Compact.Transfer.Reserved

/-!
# The gain of the restored fine law under an omission (P2:L3583–3589)

The restored fine spins of the omitted joint law of an observation step gain `exp (-c b)` over the
incoming law, with `c` chosen before the grid, the step and the bump function. The argument is the
one of `historyObservationOmissionAssembly`, whose constants are chosen after the bump function.
-/

public section

open MeasureTheory Set SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.GradProjectionOmissions

private theorem card_union_le_any {α : Type*} (i : DecidableEq α) (s t : Finset α) :
    (@Union.union _ (@Finset.instUnion α i) s t).card ≤ s.card + t.card :=
  Finset.card_union_le s t

/-- **The omission gain** of an observation step (P2:L3583). -/
theorem exists_restored_gain (n : ℕ) (hn : 3 ≤ n) (t : Tests) (ht : t.Valid)
    (hres : ∀ u ≥ t.ε, 0 < t.B t.δ u) (C : ℝ) (P : ℕ) (c₀ cPath : ℝ) (hC : 1 ≤ C)
    (hc₀ : 0 < c₀) (hcPath : 0 < cPath) :
    ∃ co bo : ℝ, 0 < co ∧ 1 ≤ bo ∧
    ∀ (g : Grid) [LinearOrder g.TestLabel], 3 ≤ g.coarse →
    ∀ h : StepData g.X g.Y g.Y g.TestLabel n, bo ≤ h.b →
      RuleProperties h C P c₀ cPath → RuleSmooth h C P → h.output ⊆ h.running →
      (∀ e : Bond g.coarse, ∀ r ∈ h.running,
        (h.rules (Sum.inr (Sum.inl (Sum.inl e)))).pass r =
          Real.exp (-h.b * t.ζ * t.B t.δ (chord r.2 e) / 4)) →
    ∀ D : Finset g.Y, D.Nonempty →
      h.restoredFine (h.omittedJoint (observationCutoffLabels g D) {r | r.2 ∈ badOutput t D}) ≤
        ENNReal.ofReal (Real.exp (-co * h.b)) • h.input.map Prod.fst := by
  obtain ⟨K, cr, hK, hcr, hbonds⟩ := CompactReservedBonds.proof t ht hres
  obtain ⟨co, bo, hco, hbo, hom⟩ :=
    HistorySiteOmission.proof_of HistoryForcedLast.proof HistoryJointLaw.proof n hn C P c₀
      cPath cr (K+1) hC hc₀ hcPath hcr (by linarith)
  refine ⟨co, bo, hco, hbo, ?_⟩
  intro g _ hcoarse h hb hp hs hrun hpass D hD
  have hb0 : 0 < h.b := zero_lt_one.trans_le (hbo.trans hb)
  by_cases hE : ∃ q : Config g.Y n, q ∈ badOutput t D
  swap
  · have hempty : {r : State g.X g.Y n | r.2 ∈ badOutput t D} = ∅ :=
      eq_empty_of_forall_notMem fun r hr => hE ⟨r.2, hr⟩
    have h0 : h.omittedJoint (observationCutoffLabels g D) ∅ = 0 := by
      unfold StepData.omittedJoint
      simp
    rw [hempty, h0, StepData.restoredFine, Measure.map_zero]
    exact Measure.zero_le _
  obtain ⟨q₀, hq₀⟩ := hE
  have hset : MeasurableSet {r : State g.X g.Y n | r.2 ∈ badOutput t D} := by
    have he : {r : State g.X g.Y n | r.2 ∈ badOutput t D} =
        ⋂ x ∈ D, {r : State g.X g.Y n | t.χ r.2 x < 1} := by
      ext r
      simp [badOutput]
    rw [he]
    exact Finset.measurableSet_biInter _ fun x _ => measurableSet_lt
      ((CompactLaws.continuous_χ t x).measurable.comp measurable_snd) measurable_const
  have hc1 : (observationCutoffLabels g D).card ≤ D.card := Finset.card_image_le
  have hc2 : ((observationReservedLabels g t D).card : ℝ) ≤ K * D.card :=
    le_trans (by exact_mod_cast Finset.card_image_le) (hbonds n g.coarse hn hcoarse q₀ D hq₀).1
  have hgain := (hom g.coarse hcoarse g.X g.Y g.TestLabel h hb hp hs D.card
    (observationCutoffLabels g D) (observationReservedLabels g t D)
    (by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨_, _, he⟩ := Finset.mem_image.mp hx'
      cases he)
    (by
      refine le_trans (Nat.cast_le.mpr (card_union_le_any _ _ _)) ?_
      rw [Nat.cast_add]
      have h2 : ((observationCutoffLabels g D).card : ℝ) ≤ D.card := by exact_mod_cast hc1
      linarith)
    _ hset (fun h0 => absurd h0 (Finset.card_ne_zero.mpr hD))
    (fun r hr => by
      refine le_trans ?_ ((hbonds n g.coarse hn hcoarse r.2 D hr.1).2 h.b hb0)
      unfold observationReservedLabels reservedBonds
      refine le_of_eq ((Finset.prod_image fun a _ b _ he => by cases he; rfl).trans
        (Finset.prod_congr rfl fun e _ => ?_))
      exact hpass e r (hrun hr.2))).2.1
  refine hgain.trans (Measure.le_iff'.mpr fun A => ?_)
  rw [Measure.smul_apply, Measure.smul_apply]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) _
  have hm : (1 : ℝ) ≤ D.card := by exact_mod_cast hD.card_pos
  have h1 : co * h.b ≤ co * h.b * D.card := le_mul_of_one_le_right (mul_nonneg hco.le hb0.le) hm
  linarith

end SigmaModel.GradProjectionOmissions
