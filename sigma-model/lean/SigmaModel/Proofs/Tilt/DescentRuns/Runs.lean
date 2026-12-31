module

public import SigmaModel.Statements.Tilt.DescentRuns
public import SigmaModel.Statements.Tilt.FailAssembly
public import SigmaModel.Proofs.Hist.RunLaw.Recovery
public import SigmaModel.Proofs.Tilt.DescentRuns.Joint

/-!
# The parts of a run up to a level (for `TiltDescentRuns`, P2:L5615–5621)

The fields and records of a run up to a level `l` are extended by the record of the step `l`: the
next field is the coarse spin field of this record. In the descent and in the recorded experiment
the record is a forward draw from the field at `l`, given the run up to `l`. `Side.step` is the
induction step over the levels which follows from this.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel.TiltDescentRuns

variable {s : Schedule} {hs : s.Valid}

noncomputable section

/-- Transport of a field along an equality of levels. -/
def castLevel {a b : Fin (s.J+1)} (h : a = b) (v : Cal.Level s true a) :
    Cal.Level s true b := h ▸ v

theorem measurable_castLevel {a b : Fin (s.J+1)} (h : a = b) :
    Measurable (castLevel (s := s) h) := by
  subst h; exact measurable_id

/-- Transport of a record along an equality of steps. -/
def castRecord (D : Chain s hs) {a b : Fin s.J} (h : a = b) (y : Record D a) :
    Record D b := h ▸ y

theorem measurable_castRecord (D : Chain s hs) {a b : Fin s.J} (h : a = b) :
    Measurable (castRecord D h) := by
  subst h; exact measurable_id

/-- The part at the single level `lo`. -/
def start (D : Chain s hs) (lo : Fin (s.J+1)) (v : Cal.Level s true lo) :
    RunPart D lo lo :=
  (fun k => castLevel (le_antisymm k.2.1 k.2.2) v,
    fun m => (lt_irrefl m.val.castSucc
      ((Fin.castSucc_lt_succ (i := m.val)).trans_le (m.2.2.trans m.2.1))).elim)

theorem measurable_start (D : Chain s hs) (lo : Fin (s.J+1)) :
    Measurable (start D lo) := by
  refine (Measurable.of_eval fun k => measurable_castLevel _).prodMk
    (Measurable.of_eval fun m => ?_)
  exact (lt_irrefl m.val.castSucc
    ((Fin.castSucc_lt_succ (i := m.val)).trans_le (m.2.2.trans m.2.1))).elim

theorem start_eq (D : Chain s hs) (lo : Fin (s.J+1))
    (vf : (k : Fin (s.J+1)) → Cal.Level s true k) (rf : (m : Fin s.J) → Record D m) :
    ((fun k : LevelsIn s lo lo => vf k.val, fun m : StepsIn s lo lo => rf m.val) :
      RunPart D lo lo) = start D lo (vf lo) := by
  refine Prod.ext (funext fun k => ?_) (funext fun m => ?_)
  · obtain ⟨k, hk1, hk2⟩ := k
    obtain rfl : lo = k := le_antisymm hk1 hk2
    rfl
  · exact (lt_irrefl m.val.castSucc
      ((Fin.castSucc_lt_succ (i := m.val)).trans_le (m.2.2.trans m.2.1))).elim

theorem succ_eq_of_not_le {l : Fin s.J} {k : Fin (s.J+1)} (h1 : k ≤ l.succ)
    (h2 : ¬ k ≤ l.castSucc) : l.succ = k :=
  le_antisymm (Fin.castSucc_lt_iff_succ_le.1 (not_le.1 h2)) h1

theorem step_eq_of_not_le {l m : Fin s.J} (h1 : m.succ ≤ l.succ)
    (h2 : ¬ m.succ ≤ l.castSucc) : l = m :=
  le_antisymm (not_lt.1 fun h => h2 (Fin.succ_le_castSucc_iff.2 h)) (Fin.succ_le_succ_iff.1 h1)

/-- Adds the record of the step `l`; the field at `l.succ` is its coarse spin field. -/
def extend (D : Chain s hs) (lo : Fin (s.J+1)) (l : Fin s.J)
    (p : RunPart D lo l.castSucc × Record D l) : RunPart D lo l.succ :=
  (fun k => if h : k.val ≤ l.castSucc then p.1.1 ⟨k.val, k.2.1, h⟩
      else castLevel (succ_eq_of_not_le k.2.2 h) (p.2.1.2 : Cal.Level s true l.succ),
    fun m => if h : m.val.succ ≤ l.castSucc then p.1.2 ⟨m.val, m.2.1, h⟩
      else castRecord D (step_eq_of_not_le m.2.2 h) p.2)

theorem measurable_coarseSpins (D : Chain s hs) (l : Fin s.J) :
    Measurable fun y : Record D l => (y.1.2 : Cal.Level s true l.succ) :=
  measurable_snd.comp measurable_fst

theorem measurable_extend (D : Chain s hs) (lo : Fin (s.J+1)) (l : Fin s.J) :
    Measurable (extend D lo l) := by
  refine (Measurable.of_eval fun k => ?_).prodMk (Measurable.of_eval fun m => ?_)
  · by_cases h : k.val ≤ l.castSucc
    · simp only [dite_eq_left h]
      exact (measurable_pi_apply (X := fun k : LevelsIn s lo l.castSucc =>
        Cal.Level s true k.val) _).comp (measurable_fst.comp measurable_fst)
    · simp only [dite_eq_right h]
      exact (measurable_castLevel _).comp ((measurable_coarseSpins D l).comp measurable_snd)
  · by_cases h : m.val.succ ≤ l.castSucc
    · simp only [dite_eq_left h]
      exact (measurable_pi_apply (X := fun m : StepsIn s lo l.castSucc => Record D m.val) _).comp
        (measurable_snd.comp measurable_fst)
    · simp only [dite_eq_right h]
      exact (measurable_castRecord D _).comp measurable_snd

theorem extend_eq (D : Chain s hs) (lo : Fin (s.J+1)) (l : Fin s.J)
    (vf : (k : Fin (s.J+1)) → Cal.Level s true k) (rf : (m : Fin s.J) → Record D m)
    (h : ((rf l).1.2 : Cal.Level s true l.succ) = vf l.succ) :
    ((fun k : LevelsIn s lo l.succ => vf k.val, fun m : StepsIn s lo l.succ => rf m.val) :
      RunPart D lo l.succ) =
      extend D lo l ((fun k => vf k.val, fun m => rf m.val), rf l) := by
  refine Prod.ext (funext fun k => ?_) (funext fun m => ?_)
  · by_cases hk : k.val ≤ l.castSucc
    · simp only [extend, dite_eq_left hk]
    · simp only [extend, dite_eq_right hk]
      obtain ⟨k, hk1, hk2⟩ := k
      obtain rfl : l.succ = k := succ_eq_of_not_le hk2 hk
      exact h.symm
  · by_cases hm : m.val.succ ≤ l.castSucc
    · simp only [extend, dite_eq_left hm]
    · simp only [extend, dite_eq_right hm]
      obtain ⟨m, hm1, hm2⟩ := m
      obtain rfl : l = m := step_eq_of_not_le hm2 hm
      rfl

theorem measurable_drawRecord (D : Chain s hs) (l : Fin s.J)
    (hn : let := (D.steps true l).order; ∀ j, ((D.steps true l).data.rules j).Normalized)
    {Ω : Type*} [MeasurableSpace Ω] (v : Ω → Config (s.grid hs true l).X s.n)
    (z : letI := (D.steps true l).order; Ω → Draw (D.steps true l).data) (hv : Measurable v)
    (hz : letI := (D.steps true l).order; Measurable z) :
    Measurable fun ω => drawRecord D l (v ω) (z ω) := by
  let := (D.steps true l).order
  have hf := HistoryRunLaw.measurable_finish (d := (D.steps true l).data) hn
  exact hf.comp ((hv.prodMk (measurable_fst.comp hz)).prodMk (measurable_snd.comp hz))

theorem measurable_part (D : Chain s hs) (lo hi : Fin (s.J+1)) {Ω : Type*}
    [MeasurableSpace Ω] (vf : Ω → (k : Fin (s.J+1)) → Cal.Level s true k)
    (rf : Ω → (m : Fin s.J) → Record D m) (hv : ∀ k, Measurable fun ω => vf ω k)
    (hr : ∀ m, Measurable fun ω => rf ω m) :
    Measurable fun ω => ((fun k : LevelsIn s lo hi => vf ω k.val,
      fun m : StepsIn s lo hi => rf ω m.val) : RunPart D lo hi) :=
  (Measurable.of_eval fun k => hv k.val).prodMk (Measurable.of_eval fun m => hr m.val)

/-- One of the two runs of a descent: the field which is read from the pair at each level, and
the draw which is read from the draws of each step. -/
structure Side (D : Chain s hs) where
  pf : (k : Fin (s.J+1)) → FieldPair s k → Cal.Level s true k
  pd : (l : Fin s.J) → StepDraw D l →
    letI := (D.steps true l).order
    Draw (D.steps true l).data
  mpf : ∀ k, Measurable (pf k)
  mpd : ∀ l, letI := (D.steps true l).order; Measurable (pd l)
  out : ∀ (l : Fin s.J) (v : StepInput s hs l) (z : StepDraw D l),
    pf l.succ (stepOutput D l v z) =
      ((drawRecord D l (pf l.castSucc v) (pd l z)).1.2 : Cal.Level s true l.succ)

/-- The first run. -/
def firstSide (D : Chain s hs) : Side D where
  pf _ v := v.1
  pd _ (z : StepDraw D _) := z.1.1
  mpf _ := measurable_fst
  mpd _ := measurable_fst.comp measurable_fst
  out _ _ _ := rfl

/-- The second run. -/
def secondSide (D : Chain s hs) : Side D where
  pf _ v := v.2
  pd _ (z : StepDraw D _) := z.1.2
  mpf _ := measurable_snd
  mpd _ := measurable_snd.comp measurable_fst
  out _ _ _ := rfl

variable {D : Chain s hs}

/-- The field of one run at a level. -/
def Side.field (S : Side D) (ω : DescentSample D) (k : Fin (s.J+1)) :
    Cal.Level s true k := S.pf k (ω.1 k)

/-- The record of one run at a step. -/
def Side.record (S : Side D) (ω : DescentSample D) (l : Fin s.J) : Record D l :=
  drawRecord D l (S.field ω l.castSucc) (S.pd l (ω.2 l))

/-- The fields and records of one run between two levels. -/
def Side.part (S : Side D) (lo hi : Fin (s.J+1)) (ω : DescentSample D) :
    RunPart D lo hi :=
  (fun k => S.field ω k.val, fun m => S.record ω m.val)

theorem Side.measurable_field (S : Side D) (k : Fin (s.J+1)) :
    Measurable fun ω => S.field ω k :=
  (S.mpf k).comp ((measurable_pi_apply (X := FieldPair s) k).comp measurable_fst)

theorem Side.measurable_record (S : Side D) (l : Fin s.J)
    (hn : letI := (D.steps true l).order; ∀ j, ((D.steps true l).data.rules j).Normalized) :
    Measurable fun ω => S.record ω l := by
  let := (D.steps true l).order
  have hz : Measurable fun ω : DescentSample D => ω.2 l :=
    (measurable_pi_apply (X := StepDraw D) l).comp measurable_snd
  exact measurable_drawRecord D l hn _ _ (S.measurable_field l.castSucc) ((S.mpd l).comp hz)

theorem Side.measurable_part (S : Side D) (lo hi : Fin (s.J+1))
    (hn : ∀ l, letI := (D.steps true l).order; ∀ j, ((D.steps true l).data.rules j).Normalized) :
    Measurable (S.part lo hi) :=
  TiltDescentRuns.measurable_part D lo hi S.field S.record S.measurable_field
    fun l => S.measurable_record l (hn l)

theorem measurable_runPart (D : Chain s hs) (lo hi : Fin (s.J+1)) :
    Measurable (runPart D lo hi) :=
  TiltDescentRuns.measurable_part D lo hi (fun (z : RecordedRun D) k => z.1.v k)
    (fun (z : RecordedRun D) m => z.2 m)
    (fun k => (FailAsm.measurable_v k).comp measurable_fst)
    (fun m => (measurable_pi_apply (X := fun l => Record D l) m).comp measurable_snd)

theorem measurable_finerRead (D : Chain s hs) (l : Fin s.J) :
    Measurable (finerRead D l) := by
  unfold finerRead Cal.Run.prefix
  fun_prop

theorem measurable_descentPast (D : Chain s hs) (l : Fin s.J) :
    Measurable (descentPast D l) := by
  unfold descentPast
  refine (Measurable.of_eval fun k => ?_).prodMk (Measurable.of_eval fun m => ?_)
  · exact (measurable_pi_apply (X := FieldPair s) k.val).comp measurable_fst
  · exact (measurable_pi_apply (X := StepDraw D) m.val).comp measurable_snd

/-- At the level `lo` a run is its field. -/
theorem Side.base (S : Side D) (lo : Fin (s.J+1)) (Q : Measure (DescentSample D))
    (M : Measure (RecordedRun D))
    (h : Q.map (fun ω => S.field ω lo) = M.map (fun z => z.1.v lo)) :
    Q.map (S.part lo lo) = M.map (runPart D lo lo) := by
  have h1 : S.part lo lo = fun ω => start D lo (S.field ω lo) :=
    funext fun ω => start_eq D lo (S.field ω) (S.record ω)
  have h2 : runPart D lo lo = fun z => start D lo (z.1.v lo) :=
    funext fun z => start_eq D lo (fun k => z.1.v k) z.2
  have hv : Measurable fun z : RecordedRun D => z.1.v lo :=
    (FailAsm.measurable_v lo).comp measurable_fst
  have e1 := Measure.map_map (μ := Q) (measurable_start D lo) (S.measurable_field lo)
  have e2 := Measure.map_map (μ := M) (measurable_start D lo) hv
  rw [h1, h2]
  exact e1.symm.trans ((congrArg (Measure.map (start D lo)) h).trans e2)

/-- One step: the law of the run up to `l.succ` from the law of the run up to `l`. -/
theorem Side.step (S : Side D) (lo : Fin (s.J+1)) (l : Fin s.J) (hlo : lo ≤ l.castSucc)
    (hn : ∀ l, letI := (D.steps true l).order; ∀ j, ((D.steps true l).data.rules j).Normalized)
    (Q : Measure (DescentSample D)) [IsProbabilityMeasure Q]
    (M : Measure (RecordedRun D)) [SFinite M]
    (κ : Kernel (StepInput s hs l) (StepDraw D l)) [IsMarkovKernel κ]
    (hQ : Q.map (fun ω => (descentPast D l ω, ω.2 l)) =
      Q.map (descentPast D l) ⊗ₘ κ.comap (pastInput D l) (measurable_pastInput D l))
    (hout : ∀ᵐ ω ∂Q, ω.1 l.succ = stepOutput D l (ω.1 l.castSucc) (ω.2 l))
    (η : Kernel (Cal.Level s true l.castSucc) (Record D l)) [IsMarkovKernel η]
    (hk : ∀ᵐ p ∂Q.map (descentPast D l),
      (κ (pastInput D l p)).map
          (fun z => drawRecord D l (S.pf l.castSucc (pastInput D l p)) (S.pd l z)) =
        η (S.pf l.castSucc (pastInput D l p)))
    (hm : Measurable (fineInput D l))
    (hM : M.map (fun z => (finerRead D l z, z.2 l)) =
      M.map (finerRead D l) ⊗ₘ η.comap (fineInput D l) hm)
    (hMf : ∀ᵐ z ∂M, ((z.2 l).1.2 : Cal.Level s true l.succ) = z.1.v l.succ)
    (hprev : Q.map (S.part lo l.castSucc) = M.map (runPart D lo l.castSucc)) :
    Q.map (S.part lo l.succ) = M.map (runPart D lo l.succ) := by
  let := (D.steps true l).order
  have hpast := measurable_descentPast D l
  have hz : Measurable fun ω : DescentSample D => ω.2 l :=
    (measurable_pi_apply (X := StepDraw D) l).comp measurable_snd
  have hrec : Measurable fun z : RecordedRun D => z.2 l :=
    (measurable_pi_apply (X := fun l => Record D l) l).comp measurable_snd
  have hread : Measurable fun x : RunPart D lo l.castSucc => x.1 ⟨l.castSucc, hlo, le_rfl⟩ :=
    (measurable_pi_apply (X := fun k : LevelsIn s lo l.castSucc => Cal.Level s true k.val)
      ⟨l.castSucc, hlo, le_rfl⟩).comp measurable_fst
  let η' : Kernel (RunPart D lo l.castSucc) (Record D l) := η.comap _ hread
  -- the joint law in the descent
  let G : DescentPast D l → RunPart D lo l.castSucc := fun p =>
    (fun k => S.pf k.val (p.1 ⟨k.val, k.2.2⟩),
      fun m => drawRecord D m.val (S.pf _ (p.1 ⟨m.val.castSucc,
          (Fin.castSucc_lt_succ (i := m.val)).le.trans m.2.2⟩))
        (S.pd m.val (p.2 ⟨m.val, Fin.succ_le_castSucc_iff.1 m.2.2⟩)))
  have hpf : ∀ (k : Fin (s.J+1)) (hk : k ≤ l.castSucc),
      Measurable fun p : DescentPast D l => S.pf k (p.1 ⟨k, hk⟩) := fun k hk =>
    (S.mpf k).comp ((measurable_pi_apply
      (X := fun k : {k : Fin (s.J+1) // k ≤ l.castSucc} => FieldPair s k.val)
      ⟨k, hk⟩).comp measurable_fst)
  have hG : Measurable G := by
    refine (Measurable.of_eval fun k => hpf _ _).prodMk (Measurable.of_eval fun m => ?_)
    have h2 : Measurable fun p : DescentPast D l =>
        p.2 ⟨m.val, Fin.succ_le_castSucc_iff.1 m.2.2⟩ :=
      (measurable_pi_apply (X := fun m : {m : Fin s.J // m < l} => StepDraw D m.val)
        ⟨m.val, Fin.succ_le_castSucc_iff.1 m.2.2⟩).comp measurable_snd
    let := (D.steps true m.val).order
    exact measurable_drawRecord D m.val (hn m.val) _ _ (hpf _ _) ((S.mpd m.val).comp h2)
  let F : DescentPast D l × StepDraw D l → Record D l := fun q =>
    drawRecord D l (S.pf l.castSucc (pastInput D l q.1)) (S.pd l q.2)
  have hF : Measurable F :=
    measurable_drawRecord D l (hn l) _ _
      ((S.mpf _).comp ((measurable_pastInput D l).comp measurable_fst))
      ((S.mpd l).comp measurable_snd)
  have h1 : Q.map (fun ω => (S.part lo l.castSucc ω, S.record ω l)) =
      Q.map (S.part lo l.castSucc) ⊗ₘ η' := by
    -- the search for `SFinite Q` first tries countability of the sample space, which is slow
    have hfin : IsFiniteMeasure Q := IsZeroOrProbabilityMeasure.toIsFiniteMeasure Q
    have hsig : SigmaFinite Q := IsFiniteMeasure.toSigmaFinite Q
    have hsf : SFinite Q := instSFiniteOfSigmaFinite
    have h := @map_pair_push _ _ _ _ _ _ _ _ _ _ Q hsf (descentPast D l) (fun ω => ω.2 l)
      hpast hz (κ.comap (pastInput D l) (measurable_pastInput D l)) _ hQ G hG F hF η' _ hk
    have e1 : (fun ω => (S.part lo l.castSucc ω, S.record ω l)) =
        fun ω => (G (descentPast D l ω), F (descentPast D l ω, ω.2 l)) :=
      funext fun ω => Prod.ext rfl rfl
    have e2 : S.part lo l.castSucc = fun ω => G (descentPast D l ω) := funext fun ω => rfl
    rw [e1, e2]
    exact h
  -- the joint law in the recorded experiment
  let Gm : Finer D l → RunPart D lo l.castSucc := fun x =>
    (fun k => x.1.2 ⟨k.val, k.2.2⟩,
      fun m => x.2 ⟨m.val, Fin.succ_le_castSucc_iff.1 m.2.2⟩)
  have hGm : Measurable Gm := by
    refine (Measurable.of_eval fun k => ?_).prodMk (Measurable.of_eval fun m => ?_)
    · exact (measurable_pi_apply
        (X := fun k : {k : Fin (s.J+1) // k ≤ l.castSucc} => Cal.Level s true k.val)
        ⟨k.val, k.2.2⟩).comp (measurable_snd.comp measurable_fst)
    · exact (measurable_pi_apply
        (X := fun m : {m : Fin s.J // m < l} => Record D m.val)
        ⟨m.val, Fin.succ_le_castSucc_iff.1 m.2.2⟩).comp measurable_snd
  have h2 : M.map (fun z => (runPart D lo l.castSucc z, z.2 l)) =
      M.map (runPart D lo l.castSucc) ⊗ₘ η' :=
    map_pair_push M (measurable_finerRead D l) hrec _ hM hGm measurable_snd η'
      (ae_of_all _ fun _ => Measure.map_id)
  have hjoint : Q.map (fun ω => (S.part lo l.castSucc ω, S.record ω l)) =
      M.map (fun z => (runPart D lo l.castSucc z, z.2 l)) := by
    rw [h1, h2, hprev]
  -- extend by the record
  have eQ : Q.map (S.part lo l.succ) =
      (Q.map (fun ω => (S.part lo l.castSucc ω, S.record ω l))).map (extend D lo l) := by
    rw [Measure.map_map (measurable_extend D lo l)
      ((S.measurable_part lo l.castSucc hn).prodMk (S.measurable_record l (hn l)))]
    refine Measure.map_congr ?_
    filter_upwards [hout] with ω hω
    refine extend_eq D lo l (S.field ω) (S.record ω) ?_
    exact (S.out l (ω.1 l.castSucc) (ω.2 l)).symm.trans (congrArg (S.pf l.succ) hω.symm)
  have eM : M.map (runPart D lo l.succ) =
      (M.map (fun z => (runPart D lo l.castSucc z, z.2 l))).map (extend D lo l) := by
    rw [Measure.map_map (measurable_extend D lo l)
      ((measurable_runPart D lo l.castSucc).prodMk hrec)]
    refine Measure.map_congr ?_
    filter_upwards [hMf] with z hz
    exact extend_eq D lo l (fun k => z.1.v k) z.2 hz
  rw [eQ, eM, hjoint]

end

end SigmaModel.TiltDescentRuns
