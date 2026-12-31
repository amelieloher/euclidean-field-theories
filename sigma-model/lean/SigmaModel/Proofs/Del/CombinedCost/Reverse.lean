module

public import SigmaModel.Defs.Hist.Omissions
public import SigmaModel.Statements.Hist.Kernels
public import SigmaModel.Statements.Compact.Tests
public import SigmaModel.Proofs.Compact.Laws.WeightSupport
public import SigmaModel.Proofs.Hist.Omission.Closed.HistorySiteOmission
public import SigmaModel.Proofs.Hist.ObservationKernel.Tools
public import SigmaModel.Proofs.Compact.Transfer.Reserved

/-!
# The input marginal of the omitted reverse laws (x.del.combined, P2:L3735)

Two facts about one observation step. The restored fine spins of an omitted reverse law are
dominated by the incoming compact law (`p.cpt.omit`, P2:L1894–1914), and a nonnegative average over
the reverse draw is integrated through the joint law. The argument for the domination is that of
`historyObservationOmissionAssembly`; here the strength threshold is chosen before the bump
function and the grid, after the tests.
-/

public section

open MeasureTheory Set SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.DelCombinedCost

private theorem card_union_le_any {α : Type*} (i : DecidableEq α) (s t : Finset α) :
    (@Union.union _ (@Finset.instUnion α i) s t).card ≤ s.card + t.card :=
  Finset.card_union_le s t

/-- **The input marginal** of the omitted reverse laws of an observation step, P2:L1894–1914.
The threshold depends on the tests through the rate of the reserved bonds. -/
theorem exists_restored_le (t : Tests) (ht : t.Valid) (hres : ∀ s ≥ t.ε, 0 < t.B t.δ s)
    (C : ℝ) (P : ℕ) (c₀ cPath : ℝ) (hC : 1 ≤ C) (hc₀ : 0 < c₀) (hcPath : 0 < cPath) :
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧
    ∀ (g : Grid) [LinearOrder g.TestLabel], 3 ≤ g.coarse →
    ∀ h : StepData g.X g.Y g.Y g.TestLabel 3, b₀ ≤ h.b →
      RuleProperties h C P c₀ cPath → RuleSmooth h C P → h.output ⊆ h.running →
      (∀ e : Bond g.coarse, ∀ r ∈ h.running,
        (h.rules (Sum.inr (Sum.inl (Sum.inl e)))).pass r =
          Real.exp (-h.b * t.ζ * t.B t.δ (chord r.2 e) / 4)) →
    ∀ D : Finset g.Y,
      h.restoredFine (h.omittedJoint (observationCutoffLabels g D) {r | r.2 ∈ badOutput t D}) ≤
        h.input.map Prod.fst := by
  obtain ⟨K, cr, hK, hcr, hbonds⟩ := CompactReservedBonds.proof t ht hres
  obtain ⟨co, bo, hco, hbo, hom⟩ :=
    HistorySiteOmission.proof 3 le_rfl C P c₀ cPath cr (K+1) hC hc₀ hcPath hcr (by linarith)
  refine ⟨bo, hbo, ?_⟩
  intro g _ hcoarse h hb hp hs hrun hpass D
  have hb0 : 0 < h.b := zero_lt_one.trans_le (hbo.trans hb)
  by_cases hE : ∃ q : Config g.Y 3, q ∈ badOutput t D
  swap
  · have hempty : {r : State g.X g.Y 3 | r.2 ∈ badOutput t D} = ∅ :=
      eq_empty_of_forall_notMem fun r hr => hE ⟨r.2, hr⟩
    have h0 : h.omittedJoint (observationCutoffLabels g D) ∅ = 0 := by
      unfold StepData.omittedJoint
      simp
    rw [hempty, h0, StepData.restoredFine, Measure.map_zero]
    exact Measure.zero_le _
  obtain ⟨q₀, hq₀⟩ := hE
  have hset : MeasurableSet {r : State g.X g.Y 3 | r.2 ∈ badOutput t D} := by
    have he : {r : State g.X g.Y 3 | r.2 ∈ badOutput t D} =
        ⋂ x ∈ D, {r : State g.X g.Y 3 | t.χ r.2 x < 1} := by
      ext r
      simp [badOutput]
    rw [he]
    exact Finset.measurableSet_biInter _ fun x _ => measurableSet_lt
      ((CompactLaws.continuous_χ t x).measurable.comp measurable_snd) measurable_const
  have hc1 : (observationCutoffLabels g D).card ≤ D.card := Finset.card_image_le
  have hc2 : ((observationReservedLabels g t D).card : ℝ) ≤ K * D.card :=
    le_trans (by exact_mod_cast Finset.card_image_le)
      (hbonds 3 g.coarse le_rfl hcoarse q₀ D hq₀).1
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
      refine le_trans ?_ ((hbonds 3 g.coarse le_rfl hcoarse r.2 D hr.1).2 h.b hb0)
      unfold observationReservedLabels reservedBonds
      refine le_of_eq ((Finset.prod_image fun a _ b _ he => by cases he; rfl).trans
        (Finset.prod_congr rfl fun e _ => ?_))
      exact hpass e r (hrun hr.2))).2.1
  refine hgain.trans (Measure.le_iff'.mpr fun A => ?_)
  rw [Measure.smul_apply, smul_eq_mul]
  refine mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 ?_))
  have h1 : 0 ≤ co * h.b * D.card :=
    mul_nonneg (mul_nonneg hco.le hb0.le) (Nat.cast_nonneg _)
  linarith

/-- An omitted law is carried by the chart. -/
theorem ae_omittedLaw_chart {R n : ℕ} [NeZero R] (t : Tests) (b : ℝ)
    (U : Config (Site R R) n → ℝ) (D : Finset (Site R R)) :
    ∀ᵐ q ∂omittedLaw t b U D, q ∈ chart t.τ := by
  have hm : MeasurableSet (chart t.τ : Set (Config (Site R R) n)) :=
    (CompactLaws.isOpen_chart _).measurableSet
  rw [ae_iff]
  change omittedLaw t b U D (chart t.τ)ᶜ = 0
  rw [omittedLaw, withDensity_apply _ hm.compl]
  refine setLIntegral_eq_zero hm.compl fun q hq => ?_
  have h0 : omittedWeight t b U D q = 0 := by
    unfold omittedWeight
    exact ite_eq_right fun h => hq h.1
  simp [h0]

section Average

variable {g : Grid} {n : ℕ} [LinearOrder g.TestLabel]
  (h : StepData g.X g.Y g.Y g.TestLabel n) (φ : ℝ → ℝ) (t : Tests)
  (U : Config g.X n → ℝ) (S : Config g.Y n → Config g.X n)

/-- **The reverse average through the joint law.** A nonnegative test of the endpoint and the
history, of finite integral under the joint law, has an integrable reverse average over the coarse
law, with integral at most that integral. -/
theorem integrable_reverse_average
    (hw : Measurable (Function.uncurry (h.weights ∅).weight))
    [SFinite (h.weights ∅).reference]
    (ν : Measure (Config g.Y n)) (hν : ∀ᵐ V ∂ν, V ∈ chart t.τ)
    (hmeas : ∀ A, MeasurableSet A → Measurable fun V : (chart t.τ : Set (Config g.Y n)) =>
      g.reverseJoint φ t h.b U S (h.weights ∅) V A)
    (G : State g.X g.Y n × h.Collection → ℝ) (hG : Measurable G) (hG0 : ∀ z, 0 ≤ G z)
    {M : ℝ} (hM : 0 ≤ M)
    (hfin : ∫⁻ z, ENNReal.ofReal (G z)
      ∂ν.bind (g.reverseJoint φ t h.b U S (h.weights ∅)) ≤ ENNReal.ofReal M) :
    Integrable (fun V => ∫ q, ∫ γ, G ((q, V), γ) ∂h.π ∅ (q, V)
        ∂g.conditionalFine φ t h.b U S (h.Z ∅) V) ν ∧
      ∫ V, ∫ q, ∫ γ, G ((q, V), γ) ∂h.π ∅ (q, V)
        ∂g.conditionalFine φ t h.b U S (h.Z ∅) V ∂ν ≤ M := by
  set κ := g.reverseJoint φ t h.b U S (h.weights ∅) with hκ
  set π := g.conditionalFine φ t h.b U S (h.Z ∅) with hπ
  have haem : AEMeasurable κ ν := by
    have h1 : AEMeasurable κ (ν.restrict (chart t.τ)) :=
      aemeasurable_restrict_of_measurable_subtype
        (CompactLaws.isOpen_chart _).measurableSet
        (Measure.measurable_of_measurable_coe _ hmeas)
    rwa [Measure.restrict_eq_self_of_ae_mem hν] at h1
  have hm : Measurable fun z => ENNReal.ofReal (G z) := hG.ennreal_ofReal
  have hj : Measurable (h.weights ∅).joint :=
    HistoryObservationKernel.measurable_joint (h.weights ∅) hw
  set I : Config g.Y n → Config g.X n → ℝ≥0∞ := fun V q =>
    ∫⁻ γ, ENNReal.ofReal (G ((q, V), γ)) ∂h.π ∅ (q, V) with hI
  have hIm (V : Config g.Y n) : Measurable (I V) := by
    have h1 : Measurable fun q : Config g.X n =>
        ∫⁻ z, ENNReal.ofReal (G z) ∂(h.weights ∅).joint (q, V) :=
      (Measure.measurable_lintegral hm).comp (hj.comp measurable_prodMk_right)
    have h2 : I V = fun q => ∫⁻ z, ENNReal.ofReal (G z) ∂(h.weights ∅).joint (q, V) := by
      funext q
      exact (lintegral_map hm measurable_prodMk_left).symm
    rw [h2]
    exact h1
  set Λ : Config g.Y n → ℝ≥0∞ := fun V => ∫⁻ z, ENNReal.ofReal (G z) ∂κ V with hΛ
  have hΛI (V : Config g.Y n) : Λ V = ∫⁻ q, I V q ∂π V := by
    have hk : Measurable fun q : Config g.X n => (h.weights ∅).joint (q, V) :=
      hj.comp measurable_prodMk_right
    rw [hΛ]
    dsimp only
    rw [hκ, Grid.reverseJoint, Measure.lintegral_bind hk.aemeasurable hm.aemeasurable]
    exact lintegral_congr fun q => lintegral_map hm measurable_prodMk_left
  have hΛm : AEMeasurable Λ ν := (Measure.measurable_lintegral hm).comp_aemeasurable haem
  have htot : ∫⁻ V, Λ V ∂ν ≤ ENNReal.ofReal M := by
    rwa [hΛ, ← Measure.lintegral_bind haem hm.aemeasurable]
  have htop : ∫⁻ V, Λ V ∂ν ≠ ∞ := (htot.trans_lt ENNReal.ofReal_lt_top).ne
  have hfinΛ : ∀ᵐ V ∂ν, Λ V < ∞ := ae_lt_top' hΛm htop
  have hA : (fun V => ∫ q, ∫ γ, G ((q, V), γ) ∂h.π ∅ (q, V) ∂π V) =ᵐ[ν]
      fun V => (Λ V).toReal := by
    filter_upwards [hfinΛ] with V hV
    rw [hΛI] at hV ⊢
    have hin (q : Config g.X n) : ∫ γ, G ((q, V), γ) ∂h.π ∅ (q, V) = (I V q).toReal :=
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun γ => hG0 _)
        (hG.comp measurable_prodMk_left).aestronglyMeasurable
    simp only [hin]
    exact integral_toReal (hIm V).aemeasurable (ae_lt_top (hIm V) hV.ne)
  refine ⟨(integrable_toReal_of_lintegral_ne_top hΛm htop).congr hA.symm, ?_⟩
  rw [integral_congr_ae hA, integral_toReal hΛm hfinΛ]
  exact ENNReal.toReal_le_of_le_ofReal hM htot

end Average

end SigmaModel.DelCombinedCost
