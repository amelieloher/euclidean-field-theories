module

public import SigmaModel.Proofs.Cal.RestrictedCoupling.Noise
public import SigmaModel.Proofs.Hist.ObservationKernel.Closed.HistoryObservationKernel
public import SigmaModel.Proofs.Hist.JointLaw.Main
public import SigmaModel.Proofs.Hist.Normalisation.Proof
public import SigmaModel.Proofs.Hist.Omission.Measurable
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# The joint law of the fine and coarse fields of an observation step
For `CalRestrictedCoupling`, P2:L4780–4793: the retained reverse law of the histories
(P2:L1809–1815) gives the joint law of the incoming fine field and the outgoing coarse field as the
coarse law followed by the reverse step.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

namespace SigmaModel.CalRestrictedCoupling

open Compact Hist

theorem ae_mem_fieldSupport {R n : ℕ} [NeZero R] (t : Tests) (b : ℝ)
    (U : Config (Site R R) n → ℝ) : ∀ᵐ q ∂compactLaw t b U, q ∈ fieldSupport t b U := by
  have hm : MeasurableSet (fieldSupport t b U) := isClosed_closure.measurableSet
  rw [ae_iff]
  change compactLaw t b U (fieldSupport t b U)ᶜ = 0
  unfold compactLaw
  rw [withDensity_apply _ hm.compl]
  refine (setLIntegral_congr_fun hm.compl fun q hq => ?_).trans lintegral_zero
  have h0 : 0 ≤ compactWeight t b U q := by
    unfold compactWeight
    split_ifs
    · exact mul_nonneg (Real.exp_pos _).le
        (Finset.prod_nonneg fun x _ => (t.cut.bounds _).1)
    · exact le_rfl
  have h1 : compactWeight t b U q = 0 :=
    le_antisymm (le_of_not_gt fun h => hq (subset_closure h)) h0
  rw [h1, zero_div, ENNReal.ofReal_zero]

theorem compactLaw_congr_weight {R n : ℕ} [NeZero R] (t : Tests) (b : ℝ)
    {U W : Config (Site R R) n → ℝ} (h : ∀ q ∈ chart t.τ, U q = W q) :
    compactLaw t b U = compactLaw t b W := by
  have e : compactWeight t b U = compactWeight t b W := by
    funext q
    unfold compactWeight
    split_ifs with hq
    · rw [h q hq]
    · rfl
  unfold compactLaw compactZ
  rw [e]

/-- A map which is measurable on an open chart extends to a measurable map off it. -/
theorem aemeasurable_of_measurable_on {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {O : Set α} (hO : MeasurableSet O) {f : α → β}
    (hf : Measurable fun a : O => f a) (hae : ∀ᵐ a ∂μ, a ∈ O) : AEMeasurable f μ := by
  have h : AEMeasurable f (μ.restrict O) := aemeasurable_restrict_of_measurable_subtype hO hf
  rwa [Measure.restrict_eq_self_of_ae_mem hae] at h

variable {n P j : ℕ} {C c₀ cPath θ b' : ℝ} {φ : ℝ → ℝ} {t : Tests} {g : Grid}
  [LinearOrder g.TestLabel] {d : StepData g.X g.Y g.Y g.TestLabel n}
  {U : Config g.X n → ℝ} {W : Config g.Y n → ℝ} {S : Config g.Y n → Config g.X n}
  {a : Allocation g}

/-- The coarse field and the undone fine field of an observation step have the law of the coarse
level followed by the reverse step, and the fine field has the incoming law. -/
theorem observation_jointLaw (hn : 3 ≤ n) (hφ : IsBump φ) (hg : g.Legal)
    (hd : RuleProperties d C P c₀ cPath) (hsm : RuleSmooth d C P)
    (hf : CutoffGuards (R := g.fine) (n := n) t) (hc : CutoffGuards (R := g.coarse) (n := n) t)
    (hθ : 1/2 ≤ θ) (hθ' : θ ≤ 2) (hs : ObservationStep g d φ t U S θ a)
    (hS : g.LocalCentres t.τ j S) (hb : d.b * θ = b')
    (hW : ∀ V ∈ chart t.τ, W V = g.nextEnergy φ t d.b b' U S (d.Z ∅) V)
    (K : Kernel (Config g.Y n) (Config g.X n)) [IsSFiniteKernel K]
    (hK : ∀ᵐ V ∂compactLaw t b' W,
      K V = (g.reverseJoint φ t d.b U S (d.weights ∅) V).map
        (fun z => (d.weights ∅).undo z.1 z.2)) :
    d.jointLaw.map (fun z => (z.1.2, (d.weights ∅).undo z.1 z.2)) = compactLaw t b' W ⊗ₘ K ∧
      d.jointLaw.map (fun z => (d.weights ∅).undo z.1 z.2) = compactLaw t d.b U := by
  have hτ : 0 < t.τ := hc.1.2.2.2.2.1
  have hsmooth : ContDiffOn ℝ ∞ (normalizedExtension (fun V x => (S V x : Amb n)))
      (ambientChart (chart t.τ)) := by
    have hsub : (ambientChart (chart t.τ) : Set (g.Y → Amb n)) ⊆
        ambientChart (chart (4 * t.τ)) := by
      rintro v ⟨hv, hq⟩
      exact ⟨hv, fun e => (hq e).trans (by linarith)⟩
    rw [contDiffOn_pi]
    intro x
    refine ((hS.2.2 x).mono hsub).congr fun v hv => ?_
    have hv' : ∀ x, v x ≠ 0 := hv.choose
    simp [normalizedExtension, hv']
  obtain ⟨hin, -, hreg, -, hmeas, hcoarse, hjoint, -⟩ := HistoryObservationKernel.proof n hn φ hφ
    t C P c₀ cPath hd.positive.1 hd.positive.2.2.1 hd.positive.2.2.2 g hg hf hc d hd hsm U S θ a
    hθ hθ' hs hsmooth
  have hnormal := HistoryNormalisation.proof n hn C P c₀ cPath hd.positive.1 hd.positive.2.2.1
    hd.positive.2.2.2 g.coarse hg.1 g.X g.Y g.TestLabel d hd hsm ∅ MeasurableSet.empty
  have hfin := hnormal.1
  have hw := hnormal.2.2.1
  have hundo : Measurable (fun z : State g.X g.Y n × d.Collection =>
      (d.weights ∅).undo z.1 z.2) := hnormal.2.2.2.1
  have hμ : compactLaw t b' W =
      compactLaw t (d.b * θ) (g.nextEnergy φ t d.b (d.b * θ) U S (d.Z ∅)) := by
    rw [hb]
    exact compactLaw_congr_weight t b' hW
  rw [← hμ] at hcoarse hjoint
  set μ := compactLaw t b' W with hμdef
  set rev := g.reverseJoint φ t d.b U S (d.weights ∅) with hrev
  have hmem : ∀ᵐ V ∂μ, V ∈ chart t.τ :=
    (ae_mem_fieldSupport t b' W).mono fun V hV => fieldSupport_subset_chart hc hV
  have hchart : MeasurableSet (chart t.τ : Set (Config g.Y n)) :=
    (CompactLaws.isOpen_chart t.τ).measurableSet
  have hrevm : AEMeasurable rev μ :=
    aemeasurable_of_measurable_on hchart (Measure.measurable_of_measurable_coe _ hmeas) hmem
  have hsnd : ∀ V ∈ chart t.τ, ∀ᵐ z ∂rev V, z.1.2 = V := by
    intro V hV
    have hi : IntegrableOn
        (fun q => g.regularIntegrand φ t d.b U S (d.weights ∅).Z q V) (chart t.τ)
        (productUnif g.X n) := by
      by_contra hc'
      have h0 : g.regularFactor φ t d.b U S (d.Z ∅) V = 0 := integral_undef hc'
      exact (hreg V hV).1.ne' h0
    have hlaw : ∀ q ∈ chart t.τ, IsProbabilityMeasure ((d.weights ∅).law (q, V)) := by
      intro q hq
      have hc' : (q, V) ∈ d.chart := by
        rw [hs.2.2.2.1]; exact hq
      exact (hnormal.2.2.2.2.2 _ hc').2.2.1
    have h1 := HistoryObservationKernel.reverseJoint_snd φ t d.b U S (d.weights ∅) hw V hi
      (hreg V hV).2.1 hlaw (B := {V}) (measurableSet_singleton V)
    rw [Set.indicator_of_mem (Set.mem_singleton V)] at h1
    have : IsProbabilityMeasure (rev V) := (hreg V hV).2.2.1
    exact (mem_ae_iff_prob_eq_one
      ((measurableSet_singleton V).preimage (measurable_snd.comp measurable_fst))).mpr h1
  have hpair : Measurable (fun z : State g.X g.Y n × d.Collection =>
      (z.1.2, (d.weights ∅).undo z.1 z.2)) := measurable_fst.snd.prodMk hundo
  refine ⟨?_, ?_⟩
  · refine Measure.ext_of_lintegral _ fun f hf' => ?_
    have hfz : Measurable (fun z : State g.X g.Y n × d.Collection =>
        f (z.1.2, (d.weights ∅).undo z.1 z.2)) := hf'.comp hpair
    have : SFinite μ := by
      have := isProbabilityMeasure_sphUnif (show 0 < n by omega)
      have : IsProbabilityMeasure (productUnif g.Y n) := by unfold productUnif; infer_instance
      have : SFinite (productUnif (Site g.coarse g.coarse) n) := by
        change SFinite (productUnif g.Y n)
        infer_instance
      rw [hμdef]
      unfold compactLaw
      infer_instance
    rw [lintegral_map hf' hpair, Measure.lintegral_compProd hf', hjoint,
      Measure.lintegral_bind hrevm hfz.aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [hmem, hK] with V hV hKV
    have hfV : Measurable (fun q => f (V, q)) := hf'.comp measurable_prodMk_left
    rw [hKV, lintegral_map hfV hundo]
    exact lintegral_congr_ae ((hsnd V hV).mono fun z hz => by
      change f (z.1.2, _) = f (V, _)
      rw [hz])
  · have hJ := (HistoryJointLaw.proof n hn C P c₀ cPath hd.positive.1 hd.positive.2.2.1
      hd.positive.2.2.2 g.coarse hg.1 g.X g.Y g.TestLabel d hd hsm).2.2.1
    have hu : Measurable (fun z : State g.X g.Y n × d.Collection =>
        Collection.undo z.2 z.1) :=
      HistorySiteOmission.measurable_collection_undo (budget := d.budget) hd.normalized
    rw [← hin, ← hJ, Measure.map_map measurable_fst hu]
    rfl

end SigmaModel.CalRestrictedCoupling
