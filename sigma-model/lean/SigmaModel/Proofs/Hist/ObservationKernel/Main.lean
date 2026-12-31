module

public import SigmaModel.Statements.Hist.Kernels
public import SigmaModel.Statements.Hist.Law
public import SigmaModel.Proofs.Hist.ObservationKernel.Input
public import SigmaModel.Proofs.Hist.ObservationKernel.Identity
public import SigmaModel.Proofs.Compact.Laws.LawGuards
public import SigmaModel.Proofs.Compact.Laws.EnergyLog

/-!
# HistoryObservationKernel (P2:L1809–1815, L1866–1878)

The observation output and its retained reverse law are the compact laws of the incoming and of
the next energy.  The open inputs are
`HistoryNormalisation` (finite history partition at least one, P2:L1789–1798),
`HistoryJointLaw` (the marked runs push forward to the joint density, P2:L1804–1864) and
`HistoryRegularIntegral` (smooth positive regular factor, P2:L1876–1878).

The input marginal is obtained since the noise normalization does not depend on the fine spins.
The omitted coarse law followed by the reverse draw is the omitted joint density up to the ratio
of the incoming and outgoing normalizers; at the empty omission both sides are probabilities,
so the ratio is one.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel

namespace HistoryObservationKernel

/-- The retained law has mass one since recovering its input gives the input law.  Should the
recovery map fail to be measurable, its push-forward would be an atom, which the input has not. -/
private theorem measure_univ_of_map_undo {n : ℕ} {g : Grid} [LinearOrder g.TestLabel]
    (d : StepData g.X g.Y g.Y g.TestLabel n) (hn : 1 < n) (hinput : IsProbabilityMeasure d.input)
    (h : d.jointLaw.map (fun z => Collection.undo z.2 z.1) = d.input) :
    d.jointLaw Set.univ = 1 := by
  by_cases hm : AEMeasurable (fun z => Collection.undo z.2 z.1) d.jointLaw
  · rw [← measure_univ (μ := d.input), ← h, Measure.map_apply_of_aemeasurable hm
      MeasurableSet.univ, Set.preimage_univ]
  exfalso
  have h0 : d.jointLaw ≠ 0 := fun h0 => by
    rw [h0, Measure.map_zero] at h
    exact IsProbabilityMeasure.ne_zero d.input h.symm
  rw [Measure.map_of_not_aemeasurable_of_ne_zero hm h0] at h
  obtain ⟨p, hd⟩ : ∃ p : State g.X g.Y n, d.input = Measure.dirac p := ⟨_, h.symm⟩
  have hac : d.input ≪ d.area :=
    Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  have hp : d.input {p} = 0 := hac (productUnif_prod_singleton hn p)
  rw [hd, Measure.dirac_apply_of_mem (Set.mem_singleton p)] at hp
  exact one_ne_zero hp

end HistoryObservationKernel

open HistoryObservationKernel

/-- p.cpt.history/kernel for an observation step (P2:L1809–1815, L1866–1878): the input
marginals, the next energy, the retained reverse law and its marked omissions. -/
theorem HistoryObservationKernel.proof_of (hNorm : HistoryNormalisation.Stmt)
    (hJoint : HistoryJointLaw.Stmt) (hReg : HistoryRegularIntegral.Stmt) :
    HistoryObservationKernel.Stmt := by
  intro n hn φ hφ t C Q c₀ cPath hC hc₀ hcPath g hg _ hgf hgc d hprop hsm U S θ a hθ1 hθ2 hstep
    hSsm
  dsimp only
  obtain ⟨-, -, -, hchart, -, houtput, henergy, hmean, hcutx, hcuty, hrun, hmargin, hpass⟩ :=
    hstep
  have ht : t.Valid := hgc.1
  have hτ : 0 < t.τ := ht.2.2.2.2.1
  have hfine : 3 ≤ g.fine := by
    obtain ⟨h3, hL, hle, -⟩ := hg
    exact h3.trans ((Nat.le_mul_of_pos_left _ (by omega)).trans hle)
  have hb1 : 1 ≤ d.b := hprop.positive.2.1
  have hb : 0 < d.b := zero_lt_one.trans_le hb1
  have hbθ : 0 < d.b * θ := mul_pos hb (by linarith)
  have hmean0 (q : Config g.X n) (hq : q ∈ chart t.τ) (Y : g.Y) : g.mean φ q Y ≠ 0 := by
    intro h
    have := hmean q hq Y
    rw [h, norm_zero] at this
    norm_num at this
  -- the noise normalizer
  obtain ⟨_, _, _, _, hnl⟩ := CompactNoiseLaw.proof n hn t ht
  obtain ⟨Zn, -, -, hZn, -, hgrid⟩ := hnl d.b hb1
  set c := Zn ^ Fintype.card g.Y with hcdef
  have hc : 0 < c := pow_pos hZn _
  have hnoise : ∀ q ∈ chart t.τ, Integrable (g.noiseWeight φ t d.b q) (productUnif g.Y n) ∧
      ∫ V, g.noiseWeight φ t d.b q V ∂productUnif g.Y n = c := fun q hq => by
    have h := (hgrid g φ q (hmean0 q hq)).2.1
    exact ⟨Integrable.of_integral_ne_zero (h ▸ hc.ne'), h⟩
  -- the incoming energy and the centres
  have hUs := smooth_incoming hn hfine φ t ht d U hchart henergy hprop.energy.2 hmean
  have hUc : ContinuousOn U (chart t.τ) :=
    continuousOn_of_normalizedExtension hUs.continuousOn
  have hSc : ContinuousOn S (chart t.τ) := by
    have h := continuousOn_of_normalizedExtension
      (U := fun V x => (S V x : Amb n)) hSsm.continuousOn
    exact continuousOn_pi.mpr fun x =>
      Topology.IsInducing.subtypeVal.continuousOn_iff.mpr (continuousOn_pi.mp h x)
  obtain ⟨hwm, hwi, hZf, -⟩ :=
    CompactLawGuards.proof n g.fine hn hfine t ht hgf.2.1 hgf.2.2 d.b U hb hUc
  have hin := hprop.normalizer.1
  have hinput := input_facts d φ t U hchart henergy hcutx hcuty c hnoise (by omega) hwm hwi hZf
    hc hin
  have homit := omitted_input d φ t U hchart henergy hcutx hcuty c hnoise (by omega) hZf hc hin
    hUc
  -- the regular factor and the history partition
  obtain ⟨hIs, hIV⟩ := hReg n hn φ hφ t ht C Q c₀ cPath hC hc₀ hcPath g hg d hprop hsm hchart
    U S t.τ (t.τ / 4) hτ (by positivity) (by linarith) hUs hSsm hmargin
  obtain ⟨hfin, -, hwmeas, -, -, hat⟩ := hNorm n hn C Q c₀ cPath hC hc₀ hcPath g.coarse hg.1
    g.X g.Y g.TestLabel d hprop hsm ∅ MeasurableSet.empty
  have hch (q : Config g.X n) (hq : q ∈ chart t.τ) (V : Config g.Y n) : (q, V) ∈ d.chart := by
    rw [hchart]
    exact hq
  have hZ1 : ∀ r ∈ d.chart, 1 ≤ d.Z ∅ r := fun r hr => (hat r hr).2.1
  have hlaw (V : Config g.Y n) : ∀ q ∈ chart t.τ,
      IsProbabilityMeasure ((d.weights ∅).law (q, V)) := fun q hq => (hat _ (hch q hq V)).2.2.1
  have hrevsnd (V : Config g.Y n) (hV : V ∈ chart t.τ) (B : Set (Config g.Y n))
      (hB : MeasurableSet B) :
      g.reverseJoint φ t d.b U S (d.weights ∅) V {z | z.1.2 ∈ B} = B.indicator 1 V :=
    reverseJoint_snd φ t d.b U S (d.weights ∅) hwmeas V (hIV V hV).1 (hIV V hV).2.2 (hlaw V) hB
  have hrevprob (V : Config g.Y n) (hV : V ∈ chart t.τ) :
      IsProbabilityMeasure (g.reverseJoint φ t d.b U S (d.weights ∅) V) := by
    have h := hrevsnd V hV Set.univ MeasurableSet.univ
    simp only [Set.mem_univ, Set.ofPred_true, Set.indicator_univ, Pi.one_apply] at h
    exact ⟨h⟩
  -- the next energy
  set W := g.nextEnergy φ t d.b (d.b * θ) U S (d.Z ∅) with hWdef
  have hW : ∀ V ∈ chart t.τ,
      Real.exp (-(d.b * θ) * W V) = g.regularFactor φ t d.b U S (d.Z ∅) V := fun V hV => by
    have h : -(d.b * θ) * W V = Real.log (g.regularFactor φ t d.b U S (d.Z ∅) V) := by
      rw [hWdef, Grid.nextEnergy]
      field_simp
    rw [h, Real.exp_log (hIV V hV).2.1]
  have hWs : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (normalizedExtension W) (ambientChart (chart t.τ)) :=
    (CompactEnergyLog.proof n g.coarse hn hg.1 t.τ (d.b * θ) hτ hbθ
      (g.regularFactor φ t d.b U S (d.Z ∅)) (fun V hV => (hIV V hV).2.1) hIs).2
  have hWc : ContinuousOn W (chart t.τ) :=
    continuousOn_of_normalizedExtension hWs.continuousOn
  obtain ⟨-, -, hZc, hμprob, hμae, hom0, homD⟩ :=
    CompactLawGuards.proof n g.coarse hn hg.1 t ht hgc.2.1 hgc.2.2 (d.b * θ) W hbθ hWc
  -- measurability of the reverse law
  have hmeas : ∀ A : Set (State g.X g.Y n × d.Collection), MeasurableSet A →
      Measurable (fun V : (chart t.τ : Set (Config g.Y n)) =>
        g.reverseJoint φ t d.b U S (d.weights ∅) V A) := fun A hA =>
    measurable_reverseJoint φ t d.b U S (d.weights ∅) hwmeas ht hUc hSc hmean0
      (continuousOn_of_normalizedExtension hIs.continuousOn) (fun V hV => (hIV V hV).1) hA
  have hcY : MeasurableSet (chart t.τ : Set (Config g.Y n)) :=
    (CompactLaws.isOpen_chart t.τ).measurableSet
  have haem (δ : Config g.Y n → ℝ≥0∞) (hδ : ∀ V, V ∉ chart t.τ → δ V = 0) :
      AEMeasurable (g.reverseJoint φ t d.b U S (d.weights ∅))
        ((productUnif g.Y n).withDensity δ) := by
    have h : AEMeasurable (g.reverseJoint φ t d.b U S (d.weights ∅))
        (((productUnif g.Y n).withDensity δ).restrict (chart t.τ)) :=
      aemeasurable_restrict_of_measurable_subtype hcY
        (Measure.measurable_of_measurable_coe _ hmeas)
    rwa [restrict_withDensity hcY, ← withDensity_indicator hcY,
      Set.indicator_eq_self.mpr (Function.support_subset_iff'.mpr hδ)] at h
  have haemD (D : Finset g.Y) : AEMeasurable (g.reverseJoint φ t d.b U S (d.weights ∅))
      (omittedLaw t (d.b * θ) W D) :=
    haem _ fun V hV => by
      rw [show omittedWeight t (d.b * θ) W D V = 0 by
        rw [omittedWeight, ite_eq_right (mt And.left hV)], zero_div, ENNReal.ofReal_zero]
  -- the omitted coarse laws followed by the reverse draw
  have hN : 0 < ∫ r, d.inWeight r ∂d.area := hprop.normalizer.2
  have hbind := bind_omitted d φ t U S θ a ht hgc.2.1 hchart houtput henergy hrun
    hprop.domains.2.2.2.2.2 hpass W hwmeas (fun j => (hprop.normalized j).2.2.1)
    hprop.energy.1 hprop.domains.2.2.1 hZ1 (fun V hV => (hIV V hV).2.1)
    (fun V hV => (hIV V hV).1) hW (fun D => (homD D).1) hZc hN
  have hjl : d.omittedJoint (observationCutoffLabels g ∅) {r | r.2 ∈ badOutput t ∅} =
      d.jointLaw := by
    have h1 : observationCutoffLabels g ∅ = ∅ := Finset.image_empty _
    have h2 : {r : State g.X g.Y n | r.2 ∈ badOutput t ∅} = Set.univ :=
      Set.eq_univ_of_forall fun r y hy => absurd hy (Finset.notMem_empty y)
    rw [h1, h2]
    unfold StepData.omittedJoint StepData.jointLaw
    congr 1
    funext z
    simp only [Set.inter_univ, Finset.sdiff_empty]
    congr
    exact Set.inter_univ _
  have hjoint1 : d.jointLaw Set.univ = 1 := by
    have h := (hJoint n hn C Q c₀ cPath hC hc₀ hcPath g.coarse hg.1 g.X g.Y g.TestLabel d hprop
      hsm).2.2.1
    have : NeZero g.fine := g.fine_pos
    exact measure_univ_of_map_undo d (by omega) hinput.1 h
  have haeV : ∀ᵐ V ∂compactLaw t (d.b * θ) W, V ∈ chart t.τ := hμae.mono fun V hV => hV.1
  have haeμ : AEMeasurable (g.reverseJoint φ t d.b U S (d.weights ∅))
      (compactLaw t (d.b * θ) W) := hom0 ▸ haemD ∅
  have hmass : (compactLaw t (d.b * θ) W).bind (g.reverseJoint φ t d.b U S (d.weights ∅))
      Set.univ = 1 := by
    rw [Measure.bind_apply MeasurableSet.univ haeμ,
      lintegral_congr_ae (g := fun _ => 1)
        (haeV.mono fun V hV => (hrevprob V hV).measure_univ),
      lintegral_one, measure_univ]
  have hone : ENNReal.ofReal ((∫ r, d.inWeight r ∂d.area) / compactZ t (d.b * θ) W) = 1 := by
    have h := congrArg (fun μ : Measure (State g.X g.Y n × d.Collection) => μ Set.univ)
      (hbind ∅ (haemD ∅))
    simp only [hom0, hjl, Measure.smul_apply, smul_eq_mul, hjoint1, mul_one, hmass] at h
    exact h.symm
  have hlawD (D : Finset g.Y) :
      (omittedLaw t (d.b * θ) W D).bind (g.reverseJoint φ t d.b U S (d.weights ∅)) =
        d.omittedJoint (observationCutoffLabels g D) {r | r.2 ∈ badOutput t D} := by
    rw [hbind D (haemD D), hone, one_smul]
  have hj : d.jointLaw =
      (compactLaw t (d.b * θ) W).bind (g.reverseJoint φ t d.b U S (d.weights ∅)) := by
    rw [← hjl, ← hlawD ∅, hom0]
  refine ⟨hinput.2, homit, fun V hV => ⟨(hIV V hV).2.1, (hIV V hV).2.2, hrevprob V hV, ?_⟩,
    hWs, hmeas, ?_, hj, hlawD⟩
  · rw [← hW V hV]
    congr 1
    ring
  · ext B hB
    have hs : MeasurableSet {z : State g.X g.Y n × d.Collection | z.1.2 ∈ B} :=
      hB.preimage (measurable_snd.comp measurable_fst)
    rw [Measure.map_apply (f := fun z : State g.X g.Y n × d.Collection => z.1.2)
        (measurable_snd.comp measurable_fst) hB, hj,
      show (fun z : State g.X g.Y n × d.Collection => z.1.2) ⁻¹' B = {z | z.1.2 ∈ B} from rfl,
      Measure.bind_apply hs haeμ,
      lintegral_congr_ae (g := B.indicator 1) (haeV.mono fun V hV => hrevsnd V hV B hB),
      lintegral_indicator_one hB]

end SigmaModel
