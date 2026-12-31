module

public import SigmaModel.Proofs.Del.Insertion.Level
public import SigmaModel.Proofs.Del.CombinedCost.Reverse
public import SigmaModel.Proofs.Compact.Laws.LawGuards
public import SigmaModel.Proofs.Hist.ObservationKernel.Closed.HistoryObservationKernel
import SigmaModel.Proofs.Hist.JetInsertion.Measurable

/-!
# DelRefinedLaws: the level laws of one chain
The level laws and their omissions are finite, live in the chart, and the reverse kernel of a
level takes every omitted law to at most the level law below (`p.cpt.omit`, P2:L1894-1914,
L4521-4525).
-/

public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad SigmaModel.Del
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.DelRefinedLaws

variable {L : ℕ} {r : Rules 3 L} {H β : ℝ} {R : ℕ} {hs : (r.schedule H β R).Valid}

/-- Every omitted law of a level lives in the chart below the cutoff `8 T`. -/
theorem ae_levelOmission (hr : r.Valid) {D : Chain (r.schedule H β R) hs}
    (hD : r.ChainValid D) (i : Fin ((r.schedule H β R).J+1))
    (E : Finset ((r.schedule H β R).LevelSite false i)) :
    letI := (r.schedule H β R).levelNeZero hs false i
    ∀ᵐ q ∂levelOmission (D.laws false) r.t D.b i E,
      q ∈ chart r.t.τ ∧ Ecut r.t.rate q < 8*r.t.T := by
  let _ := (r.schedule H β R).levelNeZero hs false i
  have hT : 0 < r.t.T := hr.2.2.2.2.1.2.2.2.2.2.2.2.1
  unfold levelOmission
  split
  · have h := DelInsertion.compact_support (hD.2.2.2.2.1 false i).1 (D.b i.val)
      ((D.laws false).U i)
    exact h.mono fun q hq => ⟨hq.1, hq.2.trans (by linarith)⟩
  · exact DelDiskChange.omitted_support _ _ _

/-- Every omitted law of a level is finite. -/
theorem levelOmission_finite {D : Chain (r.schedule H β R) hs}
    (hD : r.ChainValid D) (i : Fin ((r.schedule H β R).J+1))
    (E : Finset ((r.schedule H β R).LevelSite false i)) :
    IsFiniteMeasure (levelOmission (D.laws false) r.t D.b i E) := by
  let _ := (r.schedule H β R).levelNeZero hs false i
  have hiJ : i.val ≤ (r.schedule H β R).J := Nat.le_of_lt_succ i.isLt
  have hb : 0 < D.b i.val := hD.2.2.2.1.1.2.2.1 i.val hiJ
  have hUc : ContinuousOn ((D.laws false).U i) (chart r.t.τ) :=
    HistoryObservationKernel.continuousOn_of_normalizedExtension
      (((hD.2.1 i).1 false).1.1).continuousOn
  have hg := (hD.2.2.2.2.1 false i).1
  obtain ⟨-, -, -, hprob, -, -, hom⟩ := CompactLawGuards.proof 3 _ le_rfl
    (hs.2.2.2.2.2.2.2.2.1 false i.val hiJ) r.t hg.1 hg.2.1 hg.2.2 (D.b i.val)
    ((D.laws false).U i) hb hUc
  unfold levelOmission
  split
  · refine ⟨?_⟩
    refine lt_of_le_of_lt (le_of_eq ?_) ENNReal.one_lt_top
    exact hprob.measure_univ
  · exact (hom E).2.2

/-- **The input marginal of the omitted laws**, P2:L1894-1914, L4521-4525: the reverse kernel
of one level takes each omitted law of the output level to at most the law of the input level. -/
theorem exists_omission_bind (hr : r.Valid) :
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∀ (H β : ℝ) (R : ℕ) (hs : (r.schedule H β R).Valid), b₀ ≤ H →
    ∀ D : Chain (r.schedule H β R) hs, r.ChainValid D → DelThreeControls r D →
    ∀ K : ReverseKernels (r.schedule H β R) hs false, ReverseIdentities D r.φ r.t K →
    ∀ (l : Fin (r.schedule H β R).J)
      (E : Finset ((r.schedule H β R).LevelSite false l.succ)),
      (levelOmission (D.laws false) r.t D.b l.succ E).bind (K.steps l) ≤
        (D.laws false).LevelLaw r.t D.b l.castSucc := by
  have hr' := hr
  obtain ⟨-,-,-,-,ht,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,hCm,hcD,hcP,-⟩ := hr'
  obtain ⟨b₀, hb₀, hgain⟩ := DelCombinedCost.exists_restored_le r.t ht
    (DelDiskChange.reserved hr) r.Cmove r.Pmove r.cDrop r.cPath hCm hcD hcP
  refine ⟨b₀, hb₀, fun H β R hs hH D hD hT K hK l E => ?_⟩
  let _ := (r.schedule H β R).levelNeZero hs false l.castSucc
  let _ := (r.schedule H β R).levelNeZero hs false l.succ
  let _ := (D.steps false l).order
  let g := (r.schedule H β R).grid hs false l
  let p := (D.steps false l).data
  obtain ⟨W,w1,w2,w3,w4,w5,w6,-,Sstar,hSs,-⟩ := hT l
  obtain ⟨i1,i2,i3,i4,i5,i6,i7,i8,i9,i10,-,-,i13,i14⟩ :=
    DelDiskChange.observation_input hr hD l W w1 w2 w3 w4 w5 w6 ⟨Sstar,hSs⟩
  rw [w1] at i2
  rw [w2] at i7 i8
  have hstep : ObservationStep g p r.φ r.t ((D.laws false).U l.castSucc)
      ((D.laws false).centres l) ((r.schedule H β R).trialRatio D.b l)
      (D.allocation false l) := ((hD.1 false).2.2.1 l).2.2.1
  have hpb : p.b = D.b l.val := ((hD.1 false).2.2.1 l).2.2.2.2.1
  have hZs : (D.laws false).Zstep l = p.Z ∅ := ((hD.1 false).2.2.1 l).2.2.2.2.2
  let S₀ : Config g.Y 3 → Config g.X 3 := (D.laws false).centres l
  let U₀ : Config g.X 3 → ℝ := (D.laws false).U l.castSucc
  have hτ : 0 < r.t.τ := ht.2.2.2.2.1
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (fun V x => (S₀ V x : Amb 3)))
      (ambientChart (chart r.t.τ)) := by
    rw [w2,w5] at i14
    refine i14.mono ?_
    rintro v ⟨hv,h⟩
    exact ⟨hv,fun e => (h e).trans (by linarith)⟩
  obtain ⟨o1,-,-,-,o5,-,-,o7⟩ := HistoryObservationKernel.proof 3 le_rfl r.φ i2 r.t r.Cmove
    r.Pmove r.cDrop r.cPath hCm hcD hcP g i1 i7 i8 p i9 i10 U₀ S₀
    ((r.schedule H β R).trialRatio D.b l) (D.allocation false l) i3 i4 hstep hsm
  have hb : b₀ ≤ p.b := by
    rw [hpb]
    exact hH.trans (hD.2.2.2.1.2.2.1 l.val l.isLt.le)
  have hmarg := hgain g i1.1 p hb i9 i10 hstep.2.2.2.2.2.2.2.2.2.2.1
    (fun e x hx => hstep.2.2.2.2.2.2.2.2.2.2.2.2 _ x hx) E
  rw [← o7 E, o1] at hmarg
  -- the outgoing law
  have hpos : 0 < D.b l.val := hD.2.2.2.1.1.2.2.1 l.val l.isLt.le
  have hbθ : p.b*(r.schedule H β R).trialRatio D.b l = D.b (l.val+1 : ℕ) := by
    rw [hpb]; unfold Schedule.trialRatio
    rw [mul_div_cancel₀ _ hpos.ne']; push_cast; rfl
  have hUU : ∀ V ∈ chart r.t.τ, (D.laws false).U l.succ V =
      g.nextEnergy r.φ r.t p.b (p.b*(r.schedule H β R).trialRatio D.b l) U₀ S₀ (p.Z ∅) V := by
    intro V hV
    rw [hbθ, ((hD.1 false).1.2.2 l V hV).2,hpb,hZs]
    push_cast
    rfl
  set ν := omittedLaw r.t (p.b*(r.schedule H β R).trialRatio D.b l)
    (g.nextEnergy r.φ r.t p.b (p.b*(r.schedule H β R).trialRatio D.b l) U₀ S₀ (p.Z ∅)) E
    with hν
  have hlev : levelOmission (D.laws false) r.t D.b l.succ E = ν := by
    have h1 : levelOmission (D.laws false) r.t D.b l.succ E =
        omittedLaw r.t (D.b (l.val+1 : ℕ)) ((D.laws false).U l.succ) E := by
      unfold levelOmission
      split
      · next h =>
          rw [h]
          exact (DelDiskChange.omitted_empty (hD.2.2.2.2.1 false l.succ).1 _ _).symm
      · rfl
    rw [h1, hν, hbθ]
    exact DelDiskChange.omitted_congr r.t _ (fun V hV => by rw [hUU V hV, hbθ]) E
  have hch : ∀ᵐ V ∂ν, V ∈ chart r.t.τ := DelCombinedCost.ae_omittedLaw_chart _ _ _ _
  set rev := g.reverseJoint r.φ r.t p.b U₀ S₀ (p.weights ∅) with hrv
  have hrev : AEMeasurable rev ν := by
    have hms : MeasurableSet (chart r.t.τ : Set (Config g.Y 3)) :=
      (CompactLocalCentres.isOpen_chart _).measurableSet
    have h1 : Measurable (fun V : (chart r.t.τ : Set (Config g.Y 3)) => rev V) :=
      Measure.measurable_of_measurable_coe _ fun A hA => o5 A hA
    rw [← Measure.restrict_eq_self_of_ae_mem hch]
    exact (aemeasurable_restrict_iff_comap_subtype hms).2 h1.aemeasurable
  have hu₂ : Measurable (fun z : State g.X g.Y 3 × p.Collection =>
      Collection.undo z.2 z.1) := HistoryJetInsertion.measurable_collection_undo i9
  have hu : Measurable (fun z : State g.X g.Y 3 × p.Collection =>
      (Collection.undo z.2 z.1).1) := measurable_fst.comp hu₂
  have hstepK : ∀ V ∈ chart r.t.τ, K.steps l V =
      (rev V).map (fun z => (Collection.undo z.2 z.1).1) := by
    intro V hV
    rw [hrv, hK.2.2.2.2.2 l V hV,hpb]
    rfl
  have key : Measure.bind (α := Config g.Y 3) (β := Config g.X 3) ν (fun V => K.steps l V) =
      (ν.bind rev).map (fun z => (Collection.undo z.2 z.1).1) := by
    refine (Measure.bind_congr_right (?_ : _ =ᵐ[ν] fun V =>
      (rev V).map (fun z => (Collection.undo z.2 z.1).1))).trans ?_
    · filter_upwards [hch] with V hV
      exact hstepK V hV
    ext B hB
    have h1 : AEMeasurable (fun V => (rev V).map (fun z => (Collection.undo z.2 z.1).1)) ν :=
      (Measure.measurable_map _ hu).comp_aemeasurable hrev
    refine (Measure.bind_apply hB h1).trans ?_
    refine Eq.trans ?_ (Measure.map_apply hu hB).symm
    refine Eq.trans ?_ (Measure.bind_apply (hu hB) hrev).symm
    exact lintegral_congr fun V => Measure.map_apply hu hB
  have hin : (D.laws false).LevelLaw r.t D.b l.castSucc = compactLaw r.t p.b U₀ := by
    rw [hpb]
    rfl
  refine le_trans (le_of_eq ?_) (le_trans hmarg (le_of_eq hin.symm))
  unfold StepData.restoredFine
  refine Eq.trans ?_ key
  exact congrArg (fun m => Measure.bind (α := Config g.Y 3) (β := Config g.X 3) m
    (fun V => K.steps l V)) hlev

end SigmaModel.DelRefinedLaws
