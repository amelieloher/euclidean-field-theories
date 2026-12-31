module

public import SigmaModel.Defs.Hist.Observation
import SigmaModel.Proofs.Hist.EndKernels.Closed.HistoryTerminalKernel
import SigmaModel.Proofs.Hist.JointLaw.Main
import SigmaModel.Proofs.Hist.JetInsertion.Measurable

/-!
# The reconstruction of the terminal step (for `GapThreePair`, P2:L6190–6192)

Proposition p.cpt.omit without omissions, in the form used for the two marginals: restoring the
terminal law `μ_end` by the histories of its own states gives the compact law, that is,
`(μ_end Π_J)|_X = μ_J^c`. The restored mean of a measurable function is measurable.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.GapThreePair

open Compact Hist

variable {R n : ℕ} [NeZero R] [LinearOrder (Bond R)]

/-- Integration of a measurable function against the history law of a spin field is
measurable in the field. -/
private theorem measurable_lintegral_law
    (d : StepData (Site R R) Empty (Site R R) (Bond R) n)
    [IsFiniteMeasure (d.weights ∅).reference]
    (hw : Measurable (Function.uncurry (d.weights ∅).weight))
    {G : State (Site R R) Empty n × d.Collection → ℝ≥0∞} (hG : Measurable G) :
    Measurable fun q : Config (Site R R) n =>
      ∫⁻ γ, G (spinState q, γ) ∂d.π ∅ (spinState q) := by
  have hZ : Measurable (d.weights ∅).Z := hw.stronglyMeasurable.integral_prod_right'.measurable
  have hk : Measurable fun z : State (Site R R) Empty n × d.Collection =>
      ENNReal.ofReal ((d.weights ∅).weight z.1 z.2 / (d.weights ∅).Z z.1) :=
    (hw.div (hZ.comp measurable_fst)).ennreal_ofReal
  have hspin : Measurable fun z : Config (Site R R) n × d.Collection => (spinState z.1, z.2) :=
    (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  have e : (fun q : Config (Site R R) n => ∫⁻ γ, G (spinState q, γ) ∂d.π ∅ (spinState q)) =
      fun q => ∫⁻ γ, ENNReal.ofReal ((d.weights ∅).weight (spinState q) γ /
        (d.weights ∅).Z (spinState q)) * G (spinState q, γ) ∂(d.weights ∅).reference := by
    funext q
    exact lintegral_withDensity_eq_lintegral_mul _ (hk.comp measurable_prodMk_left)
      (hG.comp measurable_prodMk_left)
  rw [e]
  exact ((hk.comp hspin).mul (hG.comp hspin)).lintegral_prod_right'

/-- The terminal law lives on the output domain, its restored means are measurable, and
restoring it gives the compact law. -/
theorem terminal_reconstruction (hn : 3 ≤ n) (hR : 3 ≤ R) {t : Tests}
    (hg : CutoffGuards (R := R) (n := n) t)
    {d : StepData (Site R R) Empty (Site R R) (Bond R) n} {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}
    (hC : 1 ≤ C) (hc₀ : 0 < c₀) (hcp : 0 < cPath) (hp : RuleProperties d C P c₀ cPath)
    (hs : RuleSmooth d C P) {U : Config (Site R R) n → ℝ} {a₂ : ℝ} {cut : PassProfile 1 2}
    (hstep : TerminalStep d t U a₂ cut) {μ : Measure (Config (Site R R) n)}
    (hμ : μ = terminalLaw t d.b U (fun q => d.Z ∅ (spinState q))
      (fun e q => terminalPass t.mesh 8 a₂ cut q e) ∅) :
    (∀ᵐ q ∂μ, spinState q ∈ d.output) ∧
    (∀ G : Config (Site R R) n → ℝ≥0∞, Measurable G →
      Measurable fun q => ∫⁻ γ, G (Collection.undo γ (spinState q)).1 ∂d.π ∅ (spinState q)) ∧
    ∀ G : Config (Site R R) n → ℝ≥0∞, Measurable G →
      ∫⁻ q, ∫⁻ γ, G (Collection.undo γ (spinState q)).1 ∂d.π ∅ (spinState q) ∂μ =
        ∫⁻ q, G q ∂compactLaw t d.b U := by
  have hk := HistoryTerminalKernel.proof n hn t C P c₀ cPath hC hc₀ hcp R hR hg d hp hs U a₂ cut
    hstep
  have hj := HistoryJointLaw.proof n hn C P c₀ cPath hC hc₀ hcp R hR (Site R R) Empty (Bond R)
    d hp hs
  obtain ⟨hfin, -, hw, -, -, -⟩ := HistoryNormalisation.proof n hn C P c₀ cPath hC hc₀ hcp R hR
    (Site R R) Empty (Bond R) d hp hs ∅ MeasurableSet.empty
  have := hfin
  have hspin : Measurable (spinState : Config (Site R R) n → State (Site R R) Empty n) :=
    measurable_id.prodMk measurable_const
  have hundo : Measurable fun z : State (Site R R) Empty n × d.Collection =>
      Collection.undo z.2 z.1 := HistoryJetInsertion.measurable_collection_undo hp
  have hstate (z : State (Site R R) Empty n) : spinState z.1 = z :=
    Prod.ext rfl (Subsingleton.elim _ _)
  -- the joint law of the step is the history law over the terminal law
  have homit : d.omittedJoint ∅ Set.univ = d.jointLaw := by
    classical
    unfold StepData.omittedJoint StepData.jointLaw
    simp only [Finset.sdiff_empty]
    congr 1
    funext z
    exact congrArg ENNReal.ofReal (if_congr (by rw [Set.inter_univ]) rfl rfl)
  have hbind : d.jointLaw = μ.bind fun q => (d.weights ∅).joint (spinState q) := by
    rw [hμ, ← homit]
    exact (hk.2.2.2 ∅).symm
  have hfirst : d.jointLaw.map (fun z => z.1.1) = μ := by
    rw [hμ]
    exact hk.2.2.1
  -- the history laws as a measurable family
  have hjoint : Measurable fun q : Config (Site R R) n => (d.weights ∅).joint (spinState q) := by
    refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
    have h := measurable_lintegral_law d hw (G := S.indicator 1) (measurable_one.indicator hS)
    have e : (fun q : Config (Site R R) n => (d.weights ∅).joint (spinState q) S) =
        fun q => ∫⁻ γ, S.indicator 1 (spinState q, γ) ∂d.π ∅ (spinState q) := by
      funext q
      change (d.π ∅ (spinState q)).map (fun γ => (spinState q, γ)) S = _
      rw [← lintegral_indicator_one hS,
        lintegral_map (measurable_one.indicator hS) measurable_prodMk_left]
    rwa [e]
  refine ⟨?_, fun G hG => ?_, fun G hG => ?_⟩
  · have hset : MeasurableSet {q : Config (Site R R) n | spinState q ∈ d.output} :=
      hspin hp.domains.2.2.1
    rw [← hfirst]
    refine (ae_map_iff (measurable_fst.comp measurable_fst).aemeasurable hset).2 ?_
    exact hj.2.1.mono fun z hz => by simpa only [Function.comp_apply, hstate] using hz.1
  · exact measurable_lintegral_law d hw (G := fun z => G (Collection.undo z.2 z.1).1)
      (hG.comp (measurable_fst.comp hundo))
  · have hF : Measurable fun z : State (Site R R) Empty n × d.Collection =>
        G (Collection.undo z.2 z.1).1 := hG.comp (measurable_fst.comp hundo)
    have hcompact : compactLaw t d.b U =
        (d.jointLaw.map fun z => Collection.undo z.2 z.1).map Prod.fst := by
      rw [hj.2.2.1]
      exact hk.1.symm
    rw [hcompact, lintegral_map hG measurable_fst,
      lintegral_map (show Measurable fun r : State (Site R R) Empty n => G r.1 from
        hG.comp measurable_fst) hundo, hbind,
      Measure.lintegral_bind hjoint.aemeasurable hF.aemeasurable]
    refine lintegral_congr fun q => ?_
    change _ = ∫⁻ z, G (Collection.undo z.2 z.1).1
      ∂(d.π ∅ (spinState q)).map (fun γ => (spinState q, γ))
    rw [lintegral_map hF measurable_prodMk_left]

end SigmaModel.GapThreePair
