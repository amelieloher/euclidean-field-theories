module

public import SigmaModel.Proofs.Del.DiskChange.Proof
public import SigmaModel.Statements.Hist.Law
import SigmaModel.Proofs.Gap.GradProjected
import SigmaModel.Proofs.Hist.ObservationKernel.Tools
import SigmaModel.Proofs.Hist.TerminalData.Tests
import SigmaModel.Proofs.Hist.JetInsertion.Measurable

/-!
# One level of p.del.insert
The reverse law of one level, its marginal and the two biases. P2:L3827, L4049-4066.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad SigmaModel.Del
open SigmaModel.DelDiskChange
open MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

namespace SigmaModel.DelInsertion

theorem measurableSet_Ecut {R : ℕ} [NeZero R] (rate c : ℝ) :
    MeasurableSet {q : Spins R 3 | Ecut rate q < c} :=
  (HistoryTerminalData.isOpen_Ecut_lt rate c).measurableSet

/-- The compact laws live below 3T. -/
theorem compact_support {R : ℕ} [NeZero R] {t : Tests} (hg : CutoffGuards (R := R) (n := 3) t)
    (b : ℝ) (U : Spins R 3 → ℝ) :
    ∀ᵐ q ∂compactLaw t b U, q ∈ chart t.τ ∧ Ecut t.rate q < 3*t.T := by
  have hs : MeasurableSet {q : Spins R 3 | q ∈ chart t.τ ∧ Ecut t.rate q < 3*t.T} :=
    (CompactLocalCentres.isOpen_chart _).measurableSet.inter
      (HistoryTerminalData.isOpen_Ecut_lt t.rate (3*t.T)).measurableSet
  unfold compactLaw
  rw [ae_iff]
  change ((productUnif (Site R R) 3).withDensity _)
    {q : Spins R 3 | q ∈ chart t.τ ∧ Ecut t.rate q < 3*t.T}ᶜ = 0
  rw [withDensity_apply _ hs.compl]
  refine setLIntegral_eq_zero hs.compl fun q hq => ?_
  have h0 : compactWeight t b U q = 0 := by
    unfold compactWeight
    split
    · next hc =>
      by_contra hne
      refine hq ⟨hc,(HistoryTerminalData.Ecut_lt_iff _ _ _).2 fun x => ?_⟩
      have h1 : t.χ q x ≠ 0 := (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hne)) x
        (Finset.mem_univ x)
      have hT : 0 < t.T := hg.1.2.2.2.2.2.2.2.1
      have h2 : t.Ezero q x / t.T < 2 := by
        by_contra hc
        exact h1 (t.cut.zero _ (not_lt.mp hc))
      rw [div_lt_iff₀ hT] at h2
      linarith [(hg.2.2 q x).2]
    · rfl
  simp [h0]

/-- The reverse law of one observation: its formula, and its marginal at the output law. -/
theorem grid_reverse (hN : HistoryNormalisation.Stmt) (hJ : HistoryJointLaw.Stmt)
    (hO : HistoryObservationKernel.Stmt) (g : Grid) (hg : g.Legal) [LinearOrder g.TestLabel]
    {φ : ℝ → ℝ} (hφ : IsBump φ) {t : Tests}
    (hcf : CutoffGuards (R := g.fine) (n := 3) t) (hcc : CutoffGuards (R := g.coarse) (n := 3) t)
    (p : StepData g.X g.Y g.Y g.TestLabel 3) {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}
    (hC : 1 ≤ C) (hc : 0 < c₀) (hcP : 0 < cPath) (hR : RuleProperties p C P c₀ cPath)
    (hS : RuleSmooth p C P) (U : Config g.X 3 → ℝ) (S : Config g.Y 3 → Config g.X 3) (θ : ℝ)
    (a : Allocation g) (hθ : 1/2 ≤ θ) (hθ' : θ ≤ 2) (hstep : ObservationStep g p φ t U S θ a)
    (hsm : ContDiffOn ℝ ∞ (normalizedExtension (fun V x => (S V x : Amb 3)))
      (ambientChart (chart t.τ))) :
    let rev := g.reverseJoint φ t p.b U S (p.weights ∅)
    (∀ V, (rev V).map (fun z => (Collection.undo z.2 z.1).1) =
      (g.conditionalFine φ t p.b U S (p.Z ∅) V).bind fun q => (p.weights ∅).reverse (q,V)) ∧
    ∀ k : Kernel (Config g.Y 3) (Config g.X 3),
      (∀ V ∈ chart t.τ, k V = (rev V).map (fun z => (Collection.undo z.2 z.1).1)) →
      (compactLaw t (p.b*θ) (g.nextEnergy φ t p.b (p.b*θ) U S (p.Z ∅))).bind k =
        compactLaw t p.b U := by
  intro rev
  obtain ⟨hfin,-,hw,hu,-,hpi⟩ := hN 3 le_rfl C P c₀ cPath hC hc hcP g.coarse hg.1 g.X g.Y
    g.TestLabel p hR hS ∅ MeasurableSet.empty
  obtain ⟨o1,-,o3,-,o5,o6,o7,-⟩ := hO 3 le_rfl φ hφ t C P c₀ cPath hC hc hcP g hg hcf hcc p
    hR hS U S θ a hθ hθ' hstep hsm
  obtain ⟨-,-,j3,-⟩ := hJ 3 le_rfl C P c₀ cPath hC hc hcP g.coarse hg.1 g.X g.Y g.TestLabel p
    hR hS
  have hu' : Measurable (fun z : State g.X g.Y 3 × p.Collection =>
      (Collection.undo z.2 z.1).1) := hu
  have := hfin
  refine ⟨?_,?_⟩
  · intro V
    have hj : Measurable fun q : Config g.X 3 => (p.weights ∅).joint (q,V) :=
      (HistoryObservationKernel.measurable_joint _ hw).comp measurable_prodMk_right
    refine (DelPairedReverse.bind_map' _ hj hu').trans ?_
    change (g.conditionalFine φ t p.b U S (p.Z ∅) V).bind _ = _
    congr 1
    funext q
    unfold HistoryWeights.joint HistoryWeights.reverse
    rw [Measure.map_map hu' measurable_prodMk_left]
    rfl
  · intro k hk
    set μ' := compactLaw t (p.b*θ) (g.nextEnergy φ t p.b (p.b*θ) U S (p.Z ∅))
    have hch : ∀ᵐ V ∂μ', V ∈ chart t.τ := by
      filter_upwards [compact_support hcc (p.b*θ)
        (g.nextEnergy φ t p.b (p.b*θ) U S (p.Z ∅))] with V hV using hV.1
    have hrev : AEMeasurable rev μ' := by
      have hms : MeasurableSet (chart t.τ : Set (Config g.Y 3)) :=
        (CompactLocalCentres.isOpen_chart _).measurableSet
      have h1 : Measurable (fun V : (chart t.τ : Set (Config g.Y 3)) => rev V) :=
        Measure.measurable_of_measurable_coe _ fun A hA => o5 A hA
      rw [← Measure.restrict_eq_self_of_ae_mem hch]
      exact (aemeasurable_restrict_iff_comap_subtype hms).2 h1.aemeasurable
    have hu₂ : Measurable (fun z : State g.X g.Y 3 × p.Collection =>
        Collection.undo z.2 z.1) :=
      HistoryJetInsertion.measurable_collection_undo hR
    ext B hB
    rw [← o1,← j3,Measure.map_map measurable_fst hu₂,
      Measure.map_apply (measurable_fst.comp hu₂) hB,o7,
      Measure.bind_apply hB k.measurable.aemeasurable,
      Measure.bind_apply ((measurable_fst.comp hu₂) hB) hrev]
    refine lintegral_congr_ae ?_
    filter_upwards [hch] with V hV
    rw [hk V hV,Measure.map_apply hu' hB]
    rfl

variable {L : ℕ} {r : Rules 3 L} {H β : ℝ} {R : ℕ} {hs : (r.schedule H β R).Valid}

/-- The kernels of one level: formula, marginal and the projected test. -/
theorem level_facts (hN : HistoryNormalisation.Stmt) (hJ : HistoryJointLaw.Stmt)
    (hO : HistoryObservationKernel.Stmt) (hr : r.Valid)
    {D : Chain (r.schedule H β R) hs} (hD : r.ChainValid D)
    {K : ReverseKernels (r.schedule H β R) hs false} (hK : ReverseIdentities D r.φ r.t K)
    (l : Fin (r.schedule H β R).J) :
    letI := (D.steps false l).order
    let g := (r.schedule H β R).grid hs false l
    let p := (D.steps false l).data
    ∀ W : ConditionalData g 2, W.φ = r.φ → W.tests = r.t → W.b = D.b l.val →
      W.incoming = D.incoming false l → W.centres = (D.laws false).centres l →
      W.Z = (D.laws false).Zstep l →
      (∃ Sstar, CompactCentreEstimates g r.φ W.incoming W.b r.t.τ r.t.kpen
        r.t.δ r.t.σ r.Cc r.ac r.Ader r.j Sstar W.centres) →
      (∀ V ∈ chart r.t.τ, K.steps l V =
        (compactResidual W V).bind fun q => (p.weights ∅).reverse (q,V)) ∧
      ((D.laws false).LevelLaw r.t D.b l.succ).bind (K.steps l) =
        (D.laws false).LevelLaw r.t D.b l.castSucc ∧
      ∀ f : Config ((r.schedule H β R).LevelSite false 0) 3 → ℂ, Measurable f →
        (∃ C : ℝ, ∀ q, ‖f q‖ ≤ C) → ∀ V ∈ chart r.t.τ,
        projected K f l.succ V = projectedTest W p (projected K f l.castSucc) V := by
  intro g p W w1 w2 w3 w4 w5 w6 hS
  let _ := (r.schedule H β R).levelNeZero hs false l.castSucc
  let _ := (r.schedule H β R).levelNeZero hs false l.succ
  let _ := (D.steps false l).order
  have hin := observation_input hr hD l W w1 w2 w3 w4 w5 w6 hS
  obtain ⟨i1,i2,i3,i4,i5,i6,i7,i8,i9,i10,-,-,i13,i14⟩ := hin
  have hr' := hr
  obtain ⟨-,-,-,-,ht,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,hCm,hcD,hcP,-⟩ := hr'
  have hτ : 0 < r.t.τ := ht.2.2.2.2.1
  rw [w1] at i2
  rw [w2] at i7 i8
  have hstep : ObservationStep g p r.φ r.t ((D.laws false).U l.castSucc)
      ((D.laws false).centres l) ((r.schedule H β R).trialRatio D.b l)
      (D.allocation false l) := ((hD.1 false).2.2.1 l).2.2.1
  have hpb : p.b = D.b l.val := ((hD.1 false).2.2.1 l).2.2.2.2.1
  have hZs : (D.laws false).Zstep l = p.Z ∅ := ((hD.1 false).2.2.1 l).2.2.2.2.2
  let S₀ : Config g.Y 3 → Config g.X 3 := (D.laws false).centres l
  let U₀ : Config g.X 3 → ℝ := (D.laws false).U l.castSucc
  have hsm : ContDiffOn ℝ ∞ (normalizedExtension (fun V x => (S₀ V x : Amb 3)))
      (ambientChart (chart r.t.τ)) := by
    rw [w2,w5] at i14
    refine i14.mono ?_
    rintro v ⟨hv,h⟩
    exact ⟨hv,fun e => (h e).trans (by linarith)⟩
  obtain ⟨hfin,-,hw,hu,-,-⟩ := hN 3 le_rfl r.Cmove r.Pmove r.cDrop r.cPath hCm hcD hcP
    g.coarse i1.1 g.X g.Y g.TestLabel p i9 i10 ∅ MeasurableSet.empty
  obtain ⟨-,-,o3,-⟩ := hO 3 le_rfl r.φ i2 r.t r.Cmove r.Pmove r.cDrop r.cPath hCm
    hcD hcP g i1 i7 i8 p i9 i10 U₀ S₀ ((r.schedule H β R).trialRatio D.b l)
    (D.allocation false l) i3 i4 hstep hsm
  obtain ⟨g1,g2⟩ := grid_reverse hN hJ hO g i1 i2 i7 i8 p hCm hcD hcP i9 i10 U₀ S₀
    ((r.schedule H β R).trialRatio D.b l) (D.allocation false l) i3 i4 hstep hsm
  have hres : ∀ V, compactResidual W V = g.conditionalFine r.φ r.t p.b U₀ S₀ (p.Z ∅) V := by
    intro V
    unfold compactResidual
    rw [w1,w2,w3,w4,w5,w6,hpb,hZs]
    rfl
  have hstepK : ∀ V ∈ chart r.t.τ, K.steps l V = (g.reverseJoint r.φ r.t p.b
      U₀ S₀ (p.weights ∅) V).map (fun z => (Collection.undo z.2 z.1).1) := by
    intro V hV
    rw [hK.2.2.2.2.2 l V hV,hpb]
    rfl
  refine ⟨?_,?_,?_⟩
  · intro V hV
    refine ((hstepK V hV).trans (g1 V)).trans ?_
    exact congrArg (fun m : Measure (Config g.X 3) =>
      m.bind fun q => (p.weights ∅).reverse (q,V)) (hres V).symm
  · have hpos : 0 < D.b l.val := hD.2.2.2.1.1.2.2.1 l.val l.isLt.le
    have hbθ : p.b*(r.schedule H β R).trialRatio D.b l = D.b (l.val+1 : ℕ) := by
      rw [hpb]; unfold Schedule.trialRatio
      rw [mul_div_cancel₀ _ hpos.ne']; push_cast; rfl
    have hlaw : (D.laws false).LevelLaw r.t D.b l.succ =
        compactLaw r.t (p.b*(r.schedule H β R).trialRatio D.b l) (g.nextEnergy r.φ r.t p.b
          (p.b*(r.schedule H β R).trialRatio D.b l) U₀ S₀ (p.Z ∅)) := by
      rw [hbθ]
      refine compact_congr r.t _ fun V hV => ?_
      rw [((hD.1 false).1.2.2 l V hV).2,hpb,hZs]
      push_cast
      rfl
    have h1 := g2 (K.steps l) hstepK
    rw [hlaw]
    refine Eq.trans h1 ?_
    rw [hpb]
    rfl
  · intro f hf hC V hV
    obtain ⟨C,hC⟩ := hC
    obtain ⟨-,q2,q3,-⟩ := o3 V hV
    have h1 := hres V
    rw [hpb] at q2 q3 h1
    refine (Gap.projected_succ hK hf hC l hV q2 q3 hfin hw hu).trans ?_
    exact congrArg (fun m : Measure (Config g.X 3) =>
      ∫ q, historyMean p (projected K f l.castSucc) (q,V) ∂m) h1.symm

end SigmaModel.DelInsertion
