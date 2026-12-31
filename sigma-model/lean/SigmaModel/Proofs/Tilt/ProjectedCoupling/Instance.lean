module

public import SigmaModel.Proofs.Tilt.ProjectedCoupling.Moments
import SigmaModel.Proofs.Tilt.ProjectedCoupling.Noise
import SigmaModel.Proofs.Tilt.PathSumAssembly.Anchor
import SigmaModel.Proofs.Cal.TiltProjection.Proof
import SigmaModel.Proofs.Cal.ForwardStage.ReferenceJoint
import SigmaModel.Proofs.Tilt.DescentRuns.Main

/-!
# The atoms of one instance

Support for `TiltProjectedCoupling` (P2:L5626–5647): for one cutoff, one anchor square and one
target offset, the atoms of the telescoping estimate on the mixture space, from bounds for the
bonds of the restarted laws, the window variations, the initial coupling, the noise and the
failure patches.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory SigmaModel.Compact SigmaModel.Stiff
open SigmaModel.Tilt SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.TiltProjectedCoupling

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Cal.Rules}
  {E : Cal.Reference D true}

/-- The parent of the child with a given offset. -/
theorem index_placed (l : Fin s.J) (x : s.LevelSite true (Fin.last s.J)) (b : Site 0 0)
    (e : Fin s.L × Fin s.L) :
    (s.grid hs true l).index (placed s.L (s.J - l.castSucc.val) x (childOffset b e)) =
      placed s.L (s.J - l.succ.val) x b := by
  have h1 : s.J - l.castSucc.val = (s.J - l.succ.val) + 1 := by
    have := l.isLt
    simp only [Fin.val_succ, Fin.val_castSucc]
    omega
  rw [h1]
  exact (congrArg (s.grid hs true l).index (child_placed (hs := hs) l x b e _)).symm.trans
    (index_child l _ e)

theorem measurableSet_inPatch (l : Fin s.J) (y : (s.grid hs true l).Y) :
    MeasurableSet {ω : DescentSample D | inPatch D l (ω.2 l) y} := by
  let := (D.steps true l).order
  have e : {ω : DescentSample D | inPatch D l (ω.2 l) y} =
      ⋃ j ∈ {j | y ∈ ((D.steps true l).data.rules j).patch},
        {ω : DescentSample D | {j} ⊆ drawFailures (D.steps true l).data (ω.2 l)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.singleton_subset_iff, exists_prop]
    exact ⟨fun ⟨j, h1, h2⟩ => ⟨j, h2, h1⟩, fun ⟨j, h2, h1⟩ => ⟨j, h1, h2⟩⟩
  rw [e]
  refine MeasurableSet.biUnion (Set.to_countable _) fun j _ => ?_
  exact Tilt.PathSumAsm.measurableSet_draw l {j}

private theorem measurable_field_fst (m : Fin (s.J+1)) (a : s.LevelSite true m) :
    Measurable fun ω : DescentSample D => ((ω.1 m).1 a : Amb s.n) :=
  measurable_subtype_coe.comp ((measurable_pi_apply a).comp
    ((measurable_pi_apply (X := FieldPair s) m).comp measurable_fst).fst)

private theorem measurable_field_snd (m : Fin (s.J+1)) (a : s.LevelSite true m) :
    Measurable fun ω : DescentSample D => ((ω.1 m).2 a : Amb s.n) :=
  measurable_subtype_coe.comp ((measurable_pi_apply a).comp
    ((measurable_pi_apply (X := FieldPair s) m).comp measurable_fst).snd)

private theorem measurable_pair_chord (m m' : Fin (s.J+1)) (a : s.LevelSite true m)
    (a' : s.LevelSite true m') (q : ℝ) :
    Measurable fun p : Cal.Level s true m × Cal.Level s true m' =>
      ENNReal.ofReal ‖(p.1 a : Amb s.n) - (p.2 a' : Amb s.n)‖ ^ q := by
  have h1 : Measurable fun p : Cal.Level s true m × Cal.Level s true m' =>
      (p.1 a : Amb s.n) :=
    measurable_subtype_coe.comp ((measurable_pi_apply a).comp measurable_fst)
  have h2 : Measurable fun p : Cal.Level s true m × Cal.Level s true m' =>
      (p.2 a' : Amb s.n) :=
    measurable_subtype_coe.comp ((measurable_pi_apply a').comp measurable_snd)
  exact (h1.sub h2).norm.ennreal_ofReal.pow_const q

private theorem supported_map (hE : E.Valid r) (T : Measure (Cal.Run s true))
    [IsProbabilityMeasure T] (hT : T ≪ E.P) :
    Cal.Supported (T.map (Cal.Run.v (Fin.last s.J)))
      (Cal.levelSupport D r.t true (Fin.last s.J)) := by
  have hv := CalForwardStage.measurable_v (s := s) (ref := true) (Fin.last s.J)
  exact ⟨(Measure.isProbabilityMeasure_map_iff hv.aemeasurable).mpr inferInstance,
    (hT.map hv) (ae_iff.mp (CalForwardStage.ae_levelSupport hE (Fin.last s.J)))⟩

section instance_

variable {C : ℝ} {P : ℕ} {Cs : ℝ → ℝ}
  {κ : ∀ l : Fin s.J, Kernel (StepInput s hs l) (StepDraw D l)}
  {Pm : Measure (RecordedRun D)} {i t : Fin (s.J+1)} {T : Measure (Cal.Run s true)}
  {G : Finset (s.LevelSite true (Fin.last s.J))} {π : G → Measure (Cal.Run s true × Cal.Run s true)}
  {Q : G → Measure (DescentSample D)}

/-- The chord of a child and its parent under a restarted law, at an anchor. -/
theorem lintegral_restart_chord {M q : ℝ} (hq : 0 < q) {l : Fin s.J}
    {ν : Measure (Cal.Run s true)}
    (hbond : ∀ x : (s.grid hs true l).X,
      Lpb ν q (fun z => ‖(z.v l.castSucc x : Amb s.n) -
        (z.v l.succ ((s.grid hs true l).index x) : Amb s.n)‖) M)
    (x : s.LevelSite true (Fin.last s.J)) (b : Site 0 0) (e : Fin s.L × Fin s.L) :
    ∫⁻ z, ENNReal.ofReal ‖(z.v l.castSucc (placed s.L (s.J - l.castSucc.val) x
        (childOffset b e)) : Amb s.n) - (z.v l.succ (placed s.L (s.J - l.succ.val) x b) :
          Amb s.n)‖ ^ q ∂ν ≤ ENNReal.ofReal M ^ q := by
  have h := (hbond (placed s.L (s.J - l.castSucc.val) x (childOffset b e))).lintegral_le hq
  rwa [index_placed] at h

/-- The chord of two levels of each run is a test of `U_i`, resp. of the reference. -/
theorem lintegral_descent_chord (hE : E.Valid r) (hr : r.Valid)
    (hκ : ∀ l, IsReplayKernel r D l C P Cs (κ l)) (hPm : IsRecorded r E Pm) (hit : i ≤ t)
    [IsProbabilityMeasure T] (hT : T ≪ E.P) (hπ : ∀ x, Bg.IsCoupling (E.Uk i T) E.P (π x))
    (hQ : ∀ x, IsDescent D i t κ ((π x).map (Prod.map (Cal.Run.v i) (Cal.Run.v i))) (Q x))
    (x : G) (m m' : Fin (s.J+1)) (hm : i ≤ m ∧ m ≤ t) (hm' : i ≤ m' ∧ m' ≤ t)
    (a : s.LevelSite true m) (a' : s.LevelSite true m') (q : ℝ) :
    (∫⁻ ω, ENNReal.ofReal ‖((ω.1 m).1 a : Amb s.n) - ((ω.1 m').1 a' : Amb s.n)‖ ^ q ∂Q x) =
        (∫⁻ z, ENNReal.ofReal ‖(z.v m a : Amb s.n) - (z.v m' a' : Amb s.n)‖ ^ q ∂E.Uk i T) ∧
      (∫⁻ ω, ENNReal.ofReal ‖((ω.1 m).2 a : Amb s.n) - ((ω.1 m').2 a' : Amb s.n)‖ ^ q ∂Q x) =
        ∫⁻ z, ENNReal.ofReal ‖(z.v m a : Amb s.n) - (z.v m' a' : Amb s.n)‖ ^ q ∂E.P :=
  lintegral_fields hr hE hPm hκ hit hT (coupling_fields (hπ x)) (hQ x) m m' hm hm'
    (fun p => ENNReal.ofReal ‖(p.1 a : Amb s.n) - (p.2 a' : Amb s.n)‖ ^ q)
    (measurable_pair_chord m m' a a' q)

/-- The parent-child chords of both runs, from the bonds of the restarted laws. -/
theorem atoms_chord [Nonempty G] [MeasurableSpace G] [MeasurableSingletonClass G]
    (hE : E.Valid r) (hr : r.Valid) (hκ : ∀ l, IsReplayKernel r D l C P Cs (κ l))
    (hPm : IsRecorded r E Pm) (hit : i ≤ t) (htJ : t.val < s.J) [IsProbabilityMeasure T]
    (hT : T ≪ E.P) (hπ : ∀ x, Bg.IsCoupling (E.Uk i T) E.P (π x))
    (hQ : ∀ x, IsDescent D i t κ ((π x).map (Prod.map (Cal.Run.v i) (Cal.Run.v i))) (Q x))
    (N : ℕ) (q M ε B : ℝ) (hq : 0 < q)
    (hM : ENNReal.ofReal M ^ q + 2 * (ENNReal.ofReal 2 ^ q * ENNReal.ofReal ε) ≤
      ENNReal.ofReal B ^ q)
    (hbond : ∀ μ : Measure (Cal.Level s true (Fin.last s.J)),
      Cal.Supported μ (Cal.levelSupport D r.t true (Fin.last s.J)) →
      ∀ l : Fin s.J, i ≤ l.castSucc → l.succ ≤ t → ∀ x : (s.grid hs true l).X,
        Lpb (E.restart (Fin.last s.J) μ) q (fun z => ‖(z.v l.castSucc x : Amb s.n) -
          (z.v l.succ ((s.grid hs true l).index x) : Amb s.n)‖) M)
    (htv : ∀ S, S = E.T0 T ∨ S = E.Uk i T →
      (∑ x : G, (Bg.tv (T.map ((TiltPathGain.anchorWindows hs i N x.val).read E))
        (S.map ((TiltPathGain.anchorWindows hs i N x.val).read E))).toReal) /
          (Fintype.card G : ℝ) ≤ ε)
    (l : Fin s.J) (hil : i ≤ l.castSucc) (hlt : l.succ ≤ t) (b : Site 0 0)
    (e : Fin s.L × Fin s.L) (hb : b ∈ offsetBox N) (hc : childOffset b e ∈ offsetBox N) :
    Lpb (mix Q) q (fun z => ‖((z.2.1 l.castSucc).1
          (placed s.L (s.J - l.castSucc.val) z.1.val (childOffset b e)) : Amb s.n) -
        ((z.2.1 l.succ).1 (placed s.L (s.J - l.succ.val) z.1.val b) : Amb s.n)‖) B ∧
      Lpb (mix Q) q (fun z => ‖((z.2.1 l.castSucc).2
          (placed s.L (s.J - l.castSucc.val) z.1.val (childOffset b e)) : Amb s.n) -
        ((z.2.1 l.succ).2 (placed s.L (s.J - l.succ.val) z.1.val b) : Amb s.n)‖) B := by
  have hlJ : l.succ.val < s.J := lt_of_le_of_lt hlt htJ
  have hmc : i ≤ l.castSucc ∧ l.castSucc ≤ t := ⟨hil, Fin.castSucc_lt_succ.le.trans hlt⟩
  have hms : i ≤ l.succ ∧ l.succ ≤ t := ⟨hil.trans Fin.castSucc_lt_succ.le, hlt⟩
  have hP : IsProbabilityMeasure E.P := hE.2.2.2.1.1
  obtain ⟨h0, hU, -⟩ := CalTiltProjection.proof r s hs D E hE T inferInstance hT i
  have hleg : ∀ l : Fin s.J, (s.grid hs true l).Legal := fun l =>
    (hE.1.2.2.2.2.2.2.2.2.1 true l).1
  have key := fun x : G => lintegral_descent_chord hE hr hκ hPm hit hT hπ hQ x
    l.castSucc l.succ hmc hms
    (placed s.L (s.J - l.castSucc.val) x.val (childOffset b e))
    (placed s.L (s.J - l.succ.val) x.val b) q
  -- the chord under a restarted law
  have hres := fun (μ : Measure (Cal.Level s true (Fin.last s.J)))
      (hμ : Cal.Supported μ (Cal.levelSupport D r.t true (Fin.last s.J))) (x : G) =>
    lintegral_restart_chord (hs := hs) hq (hbond μ hμ l hil hlt) x.val b e
  constructor
  · refine lpb_mix hq (fun x => ((measurable_field_fst l.castSucc
        (placed s.L (s.J - l.castSucc.val) x.val (childOffset b e))).sub
      (measurable_field_fst l.succ (placed s.L (s.J - l.succ.val) x.val b))).norm)
      (fun _ => norm_nonneg _) ?_
    refine (Finset.sum_congr rfl fun x _ => (key x).1).trans_le ?_
    refine (sum_chord_le (E := E) G i N l hil hlJ hleg (fun _ => childOffset b e) (fun _ => b)
      (fun _ => hc) (fun _ => hb) q hq.le (E.Uk i T) T (E.T0 T) (ENNReal.ofReal M ^ q)
      (fun x => hres _ (supported_map hE T hT) x) ε (htv _ (Or.inr rfl))
      (htv _ (Or.inl rfl))).trans ?_
    exact mul_le_mul' le_rfl hM
  · refine lpb_mix hq (fun x => ((measurable_field_snd l.castSucc
        (placed s.L (s.J - l.castSucc.val) x.val (childOffset b e))).sub
      (measurable_field_snd l.succ (placed s.L (s.J - l.succ.val) x.val b))).norm)
      (fun _ => norm_nonneg _) ?_
    refine (Finset.sum_le_sum (g := fun _ => ENNReal.ofReal B ^ q) fun x _ => ?_).trans ?_
    · have h := hres _ (supported_map hE E.P Measure.AbsolutelyContinuous.rfl) x
      rw [reference_restart hE] at h
      exact (key x).2.trans_le (h.trans (le_self_add.trans hM))
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The initial discrepancy and its bump average, from the coupling of level `i`. -/
theorem atoms_initial [Nonempty G] [MeasurableSpace G] [MeasurableSingletonClass G]
    (hQ : ∀ x, IsDescent D i t κ ((π x).map (Prod.map (Cal.Run.v i) (Cal.Run.v i))) (Q x))
    (q : ℝ) (hq : 0 < q)
    (f : G → FieldPair s i → ℝ) (hf : ∀ x, Measurable (f x)) (h0 : ∀ x p, 0 ≤ f x p) (B : ℝ)
    (h : ∑ x : G, ∫⁻ z, ENNReal.ofReal (f x (Cal.Run.v i z.1, Cal.Run.v i z.2)) ^ q ∂π x ≤
      (Fintype.card G : ℝ≥0∞) * ENNReal.ofReal B ^ q) :
    Lpb (mix Q) q (fun z => f z.1 (z.2.1 i)) B := by
  have hv := CalForwardStage.measurable_v (s := s) (ref := true) i
  have hlev : Measurable fun ω : DescentSample D => ω.1 i :=
    (measurable_pi_apply (X := FieldPair s) i).comp measurable_fst
  refine lpb_mix hq (fun x => (hf x).comp hlev) (fun _ => h0 _ _) ?_
  refine le_of_eq_of_le (Finset.sum_congr rfl fun x _ => ?_) h
  have hfm : Measurable fun p => ENNReal.ofReal (f x p) ^ q :=
    (hf x).ennreal_ofReal.pow_const q
  rw [← lintegral_map hfm hlev, (hQ x).2.1, lintegral_map hfm (hv.prodMap hv)]
  rfl

/-- The noise chords of both runs. -/
theorem atoms_noise [Nonempty G] [MeasurableSpace G] [MeasurableSingletonClass G]
    (hE : E.Valid r) (hr : r.Valid) (hκ : ∀ l, IsReplayKernel r D l C P Cs (κ l))
    (hPm : IsRecorded r E Pm) (hit : i ≤ t) [IsProbabilityMeasure T] (hT : T ≪ E.P)
    (hπ : ∀ x, Bg.IsCoupling (E.Uk i T) E.P (π x))
    (hQ : ∀ x, IsDescent D i t κ ((π x).map (Prod.map (Cal.Run.v i) (Cal.Run.v i))) (Q x))
    (l : Fin s.J) (hil : i ≤ l.castSucc) (hlt : l.succ ≤ t) (y : G → (s.grid hs true l).Y)
    (q B : ℝ) (hq : 0 < q)
    (hA : ∀ v ∈ Cal.levelSupport D r.t true l.castSucc,
      IsProbabilityMeasure ((s.grid hs true l).noiseLaw r.φ r.t (D.b l.val) v) ∧
      ∀ y, ∫⁻ w, ENNReal.ofReal ((s.grid hs true l).noiseChord r.φ v w y) ^ q
        ∂(s.grid hs true l).noiseLaw r.φ r.t (D.b l.val) v ≤ ENNReal.ofReal B ^ q) :
    letI := (D.steps true l).order
    Lpb (mix Q) q (fun z => (s.grid hs true l).noiseChord r.φ (z.2.1 l.castSucc).1
        (z.2.2 l).1.1.1 (y z.1)) B ∧
      Lpb (mix Q) q (fun z => (s.grid hs true l).noiseChord r.φ (z.2.1 l.castSucc).2
        (z.2.2 l).1.2.1 (y z.1)) B := by
  let := (D.steps true l).order
  have hn : 3 ≤ s.n := by
    have hv := hr
    unfold Cal.Rules.Valid at hv
    exact hE.1.1 ▸ hv.1
  have hsup := fun x : G => (ae_support hr hE hPm hκ hit hT (coupling_fields (hπ x))
      (hQ x)).mono fun ω h =>
    h l.castSucc hil (Fin.castSucc_lt_succ.le.trans hlt)
  have key := fun x : G => noise_moment hE.1 hn hκ (hQ x) l hil hlt (hsup x) (y x) q
    (ENNReal.ofReal B ^ q) (fun v hv => (hA v hv).2 (y x)) (fun v hv => (hA v hv).1)
  have hm : ∀ (x : G) (V : DescentSample D → Config (s.grid hs true l).X s.n)
      (W : DescentSample D → Config (s.grid hs true l).Y s.n), Measurable V → Measurable W →
      Measurable fun ω => (s.grid hs true l).noiseChord r.φ (V ω) (W ω) (y x) := by
    intro x V W hV hW
    have h := measurable_noiseChord (s.grid hs true l) r.φ (y x) 1 V W hV hW
    have h' := h.ennreal_toReal
    simp only [ENNReal.rpow_one] at h'
    have e : (fun ω => (s.grid hs true l).noiseChord r.φ (V ω) (W ω) (y x)) =
        fun ω => (ENNReal.ofReal ((s.grid hs true l).noiseChord r.φ (V ω) (W ω) (y x))).toReal :=
      funext fun ω => (ENNReal.toReal_ofReal (norm_nonneg _)).symm
    rw [e]
    exact h'
  have hlev : Measurable fun ω : DescentSample D => ω.1 l.castSucc :=
    (measurable_pi_apply (X := FieldPair s) l.castSucc).comp measurable_fst
  have hdraw : Measurable fun ω : DescentSample D => ω.2 l :=
    (measurable_pi_apply (X := StepDraw D) l).comp measurable_snd
  have hsum : ∀ f : G → ℝ≥0∞, (∀ x, f x ≤ ENNReal.ofReal B ^ q) →
      ∑ x, f x ≤ (Fintype.card G : ℝ≥0∞) * ENNReal.ofReal B ^ q := by
    intro f h
    refine (Finset.sum_le_sum fun x _ => h x).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  constructor
  · exact lpb_mix hq (fun x => hm x _ _ hlev.fst hdraw.fst.fst.fst) (fun _ => norm_nonneg _)
      (hsum _ fun x => (key x).1)
  · exact lpb_mix hq (fun x => hm x _ _ hlev.snd hdraw.fst.snd.fst) (fun _ => norm_nonneg _)
      (hsum _ fun x => (key x).2)

/-- The failure indicator of one site. -/
theorem atoms_bad [Nonempty G] [MeasurableSpace G] [MeasurableSingletonClass G]
    [∀ x, IsProbabilityMeasure (Q x)] (l : Fin s.J) (y : G → (s.grid hs true l).Y) (p B : ℝ)
    (hp : 0 < p) (hB : 0 ≤ B)
    (h : ∑ x : G, Q x {ω | inPatch D l (ω.2 l) (y x)} ≤
      (Fintype.card G : ℝ≥0∞) * ENNReal.ofReal B ^ p) :
    Lpb (mix Q) p ({z : G × DescentSample D | inPatch D l (z.2.2 l) (y z.1)}.indicator
      fun _ => 1) B := by
  obtain ⟨S, hS⟩ : ∃ S : Set (G × DescentSample D),
      S = {z | inPatch D l (z.2.2 l) (y z.1)} := ⟨_, rfl⟩
  have hSm : MeasurableSet S := by
    have e : S = ⋃ x : G, {x} ×ˢ {ω : DescentSample D | inPatch D l (ω.2 l) (y x)} := by
      rw [hS]
      ext ⟨x, ω⟩
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
      exact ⟨fun h => ⟨x, rfl, h⟩, fun ⟨x', h1, h2⟩ => h1 ▸ h2⟩
    rw [e]
    exact MeasurableSet.iUnion fun x =>
      (measurableSet_singleton x).prod (measurableSet_inPatch l (y x))
  have : IsProbabilityMeasure (mix Q) := isProbabilityMeasure_mix fun _ => inferInstance
  rw [← hS]
  refine Lpb.indicator hSm hp hB ?_
  have e : mix Q S = (∑ x : G, Q x {ω | inPatch D l (ω.2 l) (y x)}) /
      (Fintype.card G : ℝ≥0∞) := by
    rw [← lintegral_indicator_one hSm, lintegral_mix _ (measurable_one.indicator hSm)]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← lintegral_indicator_one (measurableSet_inPatch l (y x))]
    refine lintegral_congr fun ω => ?_
    rw [hS]
    rfl
  rw [e, ← ENNReal.ofReal_rpow_of_nonneg hB hp.le]
  exact ENNReal.div_le_of_le_mul' h

end instance_

end SigmaModel.TiltProjectedCoupling
