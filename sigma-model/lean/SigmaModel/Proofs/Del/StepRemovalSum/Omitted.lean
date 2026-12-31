module

public import SigmaModel.Defs.Hist.Observation
public import SigmaModel.Proofs.Compact.Laws.WeightSupport
public import SigmaModel.Proofs.Hist.Omission.Closed.HistorySiteOmission
public import SigmaModel.Proofs.Compact.Transfer.Reserved

/-!
# `DelStepRemovalSum`: the omitted joint laws are bounded by the runs (P2:L3723)

p.cpt.omit (P2:L1894–1914) for an observation step: a functional of the omitted joint law is
bounded by its bound over the runs with imposed successes, uniformly in the omission set. The gain
`exp (-c b |D|)` of the reserved bonds pays for the choice of the imposed indices. It needs the
reserved penalties positive from the chord `ε` on; the threshold for `b` depends on the tests.
-/

public section

open MeasureTheory Set SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.DelStepRemovalSum

private theorem card_union_le_any {α : Type*} (i : DecidableEq α) (s t : Finset α) :
    (@Union.union _ (@Finset.instUnion α i) s t).card ≤ s.card + t.card :=
  Finset.card_union_le s t

/-- A bound for a functional over all runs with imposed successes bounds its integral against
every omitted joint law of an observation step (P2:L1894–1914). -/
theorem exists_omitted_le (n : ℕ) (hn : 3 ≤ n) (t : Tests) (ht : t.Valid)
    (hres : ∀ u ≥ t.ε, 0 < t.B t.δ u) (C : ℝ) (P : ℕ) (c₀ cPath : ℝ) (hC : 1 ≤ C)
    (hc₀ : 0 < c₀) (hcPath : 0 < cPath) :
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧
    ∀ (g : Grid) [LinearOrder g.TestLabel], 3 ≤ g.coarse →
    ∀ h : StepData g.X g.Y g.Y g.TestLabel n, b₀ ≤ h.b →
      RuleProperties h C P c₀ cPath → RuleSmooth h C P → h.output ⊆ h.running →
      (∀ e : Bond g.coarse, ∀ r ∈ h.running,
        (h.rules (Sum.inr (Sum.inl (Sum.inl e)))).pass r =
          Real.exp (-h.b * t.ζ * t.B t.δ (chord r.2 e) / 4)) →
    ∀ (D : Finset g.Y) (G : State g.X g.Y n × h.Collection → ℝ≥0∞), Measurable G →
    ∀ A : ℝ≥0∞, (∀ F, ∫⁻ z, G (z.2.finish z.1) ∂h.runLaw F ≤ A) →
      ∫⁻ z, G z ∂h.omittedJoint (observationCutoffLabels g D) {r | r.2 ∈ badOutput t D} ≤ A := by
  obtain ⟨K, cr, hK, hcr, hbonds⟩ := CompactReservedBonds.proof t ht hres
  obtain ⟨co, bo, hco, hbo, hom⟩ :=
    HistorySiteOmission.proof n hn C P c₀ cPath cr (K+1) hC hc₀ hcPath hcr (by linarith)
  refine ⟨bo, hbo, ?_⟩
  intro g _ hcoarse h hb hp hs hrun hpass D G hG A hA
  have hb0 : 0 < h.b := zero_lt_one.trans_le (hbo.trans hb)
  by_cases hE : ∃ q : Config g.Y n, q ∈ badOutput t D
  swap
  · have hempty : {r : State g.X g.Y n | r.2 ∈ badOutput t D} = ∅ :=
      eq_empty_of_forall_notMem fun r hr => hE ⟨r.2, hr⟩
    have h0 : h.omittedJoint (observationCutoffLabels g D) ∅ = 0 := by
      unfold StepData.omittedJoint
      simp
    rw [hempty, h0, lintegral_zero_measure]
    exact zero_le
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
    _ hset
    (fun h0 => by
      rw [Finset.card_eq_zero] at h0
      subst h0
      ext r
      simp [badOutput])
    (fun r hr => by
      refine le_trans ?_ ((hbonds n g.coarse hn hcoarse r.2 D hr.1).2 h.b hb0)
      unfold observationReservedLabels reservedBonds
      refine le_of_eq ((Finset.prod_image fun a _ b _ he => by cases he; rfl).trans
        (Finset.prod_congr rfl fun e _ => ?_))
      exact hpass e r (hrun hr.2))).1 G hG
  refine hgain.trans ((mul_le_of_le_one_left zero_le ?_).trans (iSup_le hA))
  refine ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 ?_)
  have h1 : 0 ≤ co * h.b * D.card :=
    mul_nonneg (mul_nonneg hco.le hb0.le) (Nat.cast_nonneg _)
  linarith

end SigmaModel.DelStepRemovalSum
