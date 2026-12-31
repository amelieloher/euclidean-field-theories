module

public import SigmaModel.Statements.Tilt.Paths
public import SigmaModel.Proofs.Tilt.ReplayAssembly.Draws
public import SigmaModel.Proofs.Tilt.PathCouple.CompProd

/-!
# `TiltPathCouple`: the coupled descent exists (P2:L5615–5621, L5668–5675)

The descent is built by a finite recursion on the number of steps. The start has the law `π`
at the level `lo` and constants at every other level and draw. Each step draws from its kernel
at the current fields, records the draw and overwrites the fields of the next level by the
outputs of the moves. The chain input makes the maps of the moves measurable.
-/

public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt
open SigmaModel.Hist
open scoped ENNReal

noncomputable section

namespace SigmaModel.TiltPathCouple

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs}

theorem measurable_field (k : Fin (s.J+1)) : Measurable fun ω : DescentSample D => ω.1 k :=
  (measurable_pi_apply (X := FieldPair s) k).comp measurable_fst

theorem measurable_draw (l : Fin s.J) : Measurable fun ω : DescentSample D => ω.2 l :=
  (measurable_pi_apply (X := StepDraw D) l).comp measurable_snd

theorem measurable_past (l : Fin s.J) : Measurable (descentPast D l) := by
  refine Measurable.prodMk ?_ ?_
  · exact Measurable.of_eval fun k : {k : Fin (s.J+1) // k ≤ l.castSucc} =>
      measurable_field (D := D) k.val
  · exact Measurable.of_eval fun m : {m : Fin s.J // m < l} => measurable_draw (D := D) m.val

/-- The inputs of a step, read from the sample. -/
private def inputs (D : Chain s hs) (l : Fin s.J) (ω : DescentSample D) : StepInput s hs l :=
  ω.1 l.castSucc

private theorem measurable_inputs (l : Fin s.J) : Measurable (inputs D l) :=
  measurable_field l.castSucc

/-- The maps of the moves are measurable for a chain which satisfies the chain input. -/
theorem measurable_stepOutput {r : Cal.Rules} (hD : r.ChainInput D) (l : Fin s.J) :
    Measurable fun q : StepInput s hs l × StepDraw D l => stepOutput D l q.1 q.2 := by
  let := (D.steps true l).order
  have := s.levelNeZero hs true l.castSucc
  have := s.levelNeZero hs true l.succ
  obtain ⟨-, -, hsteps, -⟩ := hD.2.2.2.2.2.2.1 true
  obtain ⟨hd, -⟩ := hsteps l
  have h := ReplayAsm.measurable_runState_word (d := (D.steps true l).data) hd.normalized
  have h1 : Measurable fun q : StepInput s hs l × StepDraw D l =>
      (((q.1.1, q.2.1.1.1), q.2.1.1.2) : State (s.grid hs true l).X (s.grid hs true l).Y s.n ×
        (D.steps true l).data.Word) :=
    ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp (measurable_fst.comp (measurable_fst.comp measurable_snd)))).prodMk
      (measurable_snd.comp (measurable_fst.comp (measurable_fst.comp measurable_snd)))
  have h2 : Measurable fun q : StepInput s hs l × StepDraw D l =>
      (((q.1.2, q.2.1.2.1), q.2.1.2.2) : State (s.grid hs true l).X (s.grid hs true l).Y s.n ×
        (D.steps true l).data.Word) :=
    ((measurable_snd.comp measurable_fst).prodMk
      (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_snd)))).prodMk
      (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_snd)))
  exact (measurable_snd.comp (h.comp h1)).prodMk (measurable_snd.comp (h.comp h2))

/-- Record the draw of the step `l` and put the outputs of the moves at the next level. -/
private def advance (D : Chain s hs) (l : Fin s.J) (p : DescentSample D × StepDraw D l) :
    DescentSample D :=
  (Function.update p.1.1 l.succ (stepOutput D l (p.1.1 l.castSucc) p.2),
    Function.update p.1.2 l p.2)

private theorem measurable_advance {r : Cal.Rules} (hD : r.ChainInput D) (l : Fin s.J) :
    Measurable (advance D l) := by
  have hin : Measurable fun p : DescentSample D × StepDraw D l =>
      ((p.1.1 l.castSucc, p.2) : StepInput s hs l × StepDraw D l) :=
    ((measurable_field l.castSucc).comp measurable_fst).prodMk measurable_snd
  have h1 : Measurable fun p : DescentSample D × StepDraw D l =>
      stepOutput D l (p.1.1 l.castSucc) p.2 :=
    (measurable_stepOutput hD l).comp hin
  refine Measurable.prodMk ?_ ?_
  · exact measurable_update'.comp ((measurable_fst.comp measurable_fst).prodMk h1)
  · exact measurable_update'.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)

private theorem advance_field (l : Fin s.J) (p : DescentSample D × StepDraw D l)
    {k : Fin (s.J+1)} (hk : k ≠ l.succ) : (advance D l p).1 k = p.1.1 k :=
  Function.update_of_ne hk _ _

private theorem advance_draw (l : Fin s.J) (p : DescentSample D × StepDraw D l)
    {m : Fin s.J} (hm : m ≠ l) : (advance D l p).2 m = p.1.2 m :=
  Function.update_of_ne hm _ _

private theorem advance_past (l m : Fin s.J) (hm : m ≤ l)
    (p : DescentSample D × StepDraw D l) :
    descentPast D m (advance D l p) = descentPast D m p.1 := by
  refine Prod.ext (funext fun k => ?_) (funext fun m' => ?_)
  · have hk : k.val < l.succ :=
      lt_of_le_of_lt k.2 (lt_of_le_of_lt (Fin.castSucc_le_castSucc_iff.2 hm)
        Fin.castSucc_lt_succ)
    exact advance_field l p hk.ne
  · exact advance_draw l p (lt_of_lt_of_le m'.2 hm).ne

/-- The law after one more step. -/
private def extend (D : Chain s hs) (l : Fin s.J)
    (κ : Kernel (StepInput s hs l) (StepDraw D l)) (Q : Measure (DescentSample D)) :
    Measure (DescentSample D) :=
  (Q ⊗ₘ κ.comap (inputs D l) (measurable_inputs l)).map (advance D l)

variable {r : Cal.Rules} {Q : Measure (DescentSample D)}

private theorem isProbability_extend {l : Fin s.J} {κ : Kernel (StepInput s hs l) (StepDraw D l)}
    [IsMarkovKernel κ] [IsProbabilityMeasure Q] (hD : r.ChainInput D) :
    IsProbabilityMeasure (extend D l κ Q) := by
  have : IsMarkovKernel (κ.comap (inputs D l) (measurable_inputs l)) :=
    Kernel.IsMarkovKernel.comap κ _
  exact (Measure.isProbabilityMeasure_map_iff (measurable_advance hD l).aemeasurable).2
    inferInstance

/-- A function which does not read what the step writes keeps its law. -/
private theorem map_extend_of_eq {l : Fin s.J} {κ : Kernel (StepInput s hs l) (StepDraw D l)}
    [IsMarkovKernel κ] [IsProbabilityMeasure Q] (hD : r.ChainInput D) {α : Type*}
    [MeasurableSpace α] {g : DescentSample D → α} (hg : Measurable g)
    (h : ∀ p : DescentSample D × StepDraw D l, g (advance D l p) = g p.1) :
    (extend D l κ Q).map g = Q.map g := by
  have : IsMarkovKernel (κ.comap (inputs D l) (measurable_inputs l)) :=
    Kernel.IsMarkovKernel.comap κ _
  exact map_map_compProd_of_eq Q _ (measurable_advance hD l) hg h

/-- What `IsDescent` asks of one step. -/
private def StepLaw (D : Chain s hs) (l : Fin s.J)
    (κ : Kernel (StepInput s hs l) (StepDraw D l)) (Q : Measure (DescentSample D)) : Prop :=
  Q.map (fun ω => (descentPast D l ω, ω.2 l)) =
      (Q.map (descentPast D l)) ⊗ₘ κ.comap (pastInput D l) (measurable_pastInput D l) ∧
    ∀ᵐ ω ∂Q, ω.1 l.succ = stepOutput D l (ω.1 l.castSucc) (ω.2 l)

private theorem measurableSet_output (hD : r.ChainInput D) (l : Fin s.J) :
    MeasurableSet
      {ω : DescentSample D | ω.1 l.succ = stepOutput D l (ω.1 l.castSucc) (ω.2 l)} := by
  have hin : Measurable fun ω : DescentSample D =>
      ((ω.1 l.castSucc, ω.2 l) : StepInput s hs l × StepDraw D l) :=
    (measurable_field l.castSucc).prodMk (measurable_draw l)
  have h : Measurable fun ω : DescentSample D =>
      stepOutput D l (ω.1 l.castSucc) (ω.2 l) := (measurable_stepOutput hD l).comp hin
  exact measurableSet_eq_fun (measurable_field l.succ) h

/-- The new step has its law. -/
private theorem stepLaw_extend_self {l : Fin s.J}
    {κ : Kernel (StepInput s hs l) (StepDraw D l)} [IsMarkovKernel κ] [IsProbabilityMeasure Q]
    (hD : r.ChainInput D) : StepLaw D l κ (extend D l κ Q) := by
  have hpast : (extend D l κ Q).map (descentPast D l) = Q.map (descentPast D l) :=
    map_extend_of_eq hD (measurable_past l) (advance_past l l le_rfl)
  constructor
  · have hpair : Measurable fun ω : DescentSample D => (descentPast D l ω, ω.2 l) :=
      (measurable_past l).prodMk (measurable_draw l)
    have he : (fun ω : DescentSample D => (descentPast D l ω, ω.2 l)) ∘ advance D l =
        Prod.map (descentPast D l) id := by
      funext p
      exact Prod.ext (advance_past l l le_rfl p) (Function.update_self _ _ _)
    have hK : κ.comap (inputs D l) (measurable_inputs l) =
        (κ.comap (pastInput D l) (measurable_pastInput D l)).comap (descentPast D l)
          (measurable_past l) := rfl
    have : IsMarkovKernel (κ.comap (pastInput D l) (measurable_pastInput D l)) :=
      Kernel.IsMarkovKernel.comap κ _
    rw [hpast, extend, Measure.map_map hpair (measurable_advance hD l), he, hK]
    exact map_prodMap_compProd_comap Q _ (measurable_past l)
  · refine (ae_map_iff (measurable_advance hD l).aemeasurable
      (measurableSet_output hD l)).2 (Filter.Eventually.of_forall fun p => ?_)
    have h1 : (advance D l p).1 l.succ = stepOutput D l (p.1.1 l.castSucc) p.2 :=
      Function.update_self _ _ _
    have h2 : (advance D l p).1 l.castSucc = p.1.1 l.castSucc :=
      advance_field l p Fin.castSucc_lt_succ.ne
    have h3 : (advance D l p).2 l = p.2 := Function.update_self _ _ _
    rw [h1, h2, h3]

/-- An earlier step keeps its law. -/
private theorem stepLaw_extend_of_lt {l m : Fin s.J}
    {κ : Kernel (StepInput s hs l) (StepDraw D l)}
    {κm : Kernel (StepInput s hs m) (StepDraw D m)} [IsMarkovKernel κ] [IsProbabilityMeasure Q]
    (hD : r.ChainInput D) (hm : m < l) (h : StepLaw D m κm Q) :
    StepLaw D m κm (extend D l κ Q) := by
  have hsucc : m.succ < l.succ := Fin.succ_lt_succ_iff.2 hm
  have hcast : m.castSucc < l.succ := Fin.castSucc_lt_succ.trans hsucc
  have hpast : (extend D l κ Q).map (descentPast D m) = Q.map (descentPast D m) :=
    map_extend_of_eq hD (measurable_past m) (advance_past l m hm.le)
  have hpair : (extend D l κ Q).map (fun ω => (descentPast D m ω, ω.2 m)) =
      Q.map (fun ω => (descentPast D m ω, ω.2 m)) :=
    map_extend_of_eq hD ((measurable_past m).prodMk (measurable_draw m)) fun p =>
      Prod.ext (advance_past l m hm.le p) (advance_draw l p hm.ne)
  refine ⟨by rw [hpair, hpast]; exact h.1, ?_⟩
  refine (ae_map_iff (measurable_advance hD l).aemeasurable (measurableSet_output hD m)).2 ?_
  have : IsMarkovKernel (κ.comap (inputs D l) (measurable_inputs l)) :=
    Kernel.IsMarkovKernel.comap κ _
  have hQ : ∀ᵐ p ∂(Q ⊗ₘ κ.comap (inputs D l) (measurable_inputs l)),
      p.1.1 m.succ = stepOutput D m (p.1.1 m.castSucc) (p.1.2 m) :=
    Measure.ae_compProd_of_ae_fst _ (measurableSet_output hD m) h.2
  filter_upwards [hQ] with p hp
  rw [advance_field l p hsucc.ne, advance_field l p hcast.ne, advance_draw l p hm.ne]
  exact hp

/-- The descent after `n` steps from `lo`. -/
private theorem exists_steps (hD : r.ChainInput D) (lo : Fin (s.J+1))
    (κ : ∀ l : Fin s.J, Kernel (StepInput s hs l) (StepDraw D l))
    (hκ : ∀ l, IsMarkovKernel (κ l)) (π : Measure (FieldPair s lo)) [IsProbabilityMeasure π]
    (Q₀ : Measure (DescentSample D)) [IsProbabilityMeasure Q₀]
    (h₀ : Q₀.map (fun ω => ω.1 lo) = π) (n : ℕ) (hn : lo.val + n ≤ s.J) :
    ∃ Q : Measure (DescentSample D), IsProbabilityMeasure Q ∧ Q.map (fun ω => ω.1 lo) = π ∧
      ∀ l : Fin s.J, lo.val ≤ l.val → l.val < lo.val + n → StepLaw D l (κ l) Q := by
  induction n with
  | zero => exact ⟨Q₀, inferInstance, h₀, fun l h1 h2 => by omega⟩
  | succ n ih =>
    obtain ⟨Q, hQ, hlo, hsteps⟩ := ih (by omega)
    let l : Fin s.J := ⟨lo.val + n, by omega⟩
    have hl : l.val = lo.val + n := rfl
    have := hκ l
    refine ⟨extend D l (κ l) Q, isProbability_extend hD, ?_, fun m h1 h2 => ?_⟩
    · refine (map_extend_of_eq hD (measurable_field lo) fun p => ?_).trans hlo
      refine advance_field l p (Fin.ne_of_val_ne ?_)
      rw [Fin.val_succ]
      omega
    · rcases eq_or_ne m l with rfl | hne
      · exact stepLaw_extend_self hD
      · have hlt : m < l := by
          have := Fin.val_ne_of_ne hne
          exact Fin.lt_def.2 (by omega)
        exact stepLaw_extend_of_lt hD hlt (hsteps m h1 (by
          have := Fin.lt_def.1 hlt
          omega))

/-- A law of the whole sample with the law `π` at the level `lo`. -/
private theorem exists_start (lo : Fin (s.J+1))
    (κ : ∀ l : Fin s.J, Kernel (StepInput s hs l) (StepDraw D l))
    (hκ : ∀ l, IsMarkovKernel (κ l)) (π : Measure (FieldPair s lo)) [IsProbabilityMeasure π] :
    ∃ Q : Measure (DescentSample D), IsProbabilityMeasure Q ∧ Q.map (fun ω => ω.1 lo) = π := by
  have hsph : Nonempty (Sph s.n) := by
    have : NeZero s.n := ⟨by have := hs.1; omega⟩
    exact ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have hfield : ∀ k : Fin (s.J+1), Nonempty (FieldPair s k) := fun k =>
    ⟨(fun _ => Classical.choice hsph, fun _ => Classical.choice hsph)⟩
  have hdraw : ∀ l : Fin s.J, Nonempty (StepDraw D l) := fun l => by
    have := hκ l
    have : Nonempty (StepInput s hs l) :=
      ⟨(fun _ => Classical.choice hsph, fun _ => Classical.choice hsph)⟩
    exact nonempty_of_isProbabilityMeasure (κ l (Classical.arbitrary _))
  let c : (k : Fin (s.J+1)) → FieldPair s k := fun k => Classical.choice (hfield k)
  let z : (l : Fin s.J) → StepDraw D l := fun l => Classical.choice (hdraw l)
  let f : FieldPair s lo → DescentSample D := fun p => (Function.update c lo p, z)
  have hf : Measurable f := (measurable_update c).prodMk measurable_const
  refine ⟨π.map f, (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance, ?_⟩
  have he : (fun ω : DescentSample D => ω.1 lo) ∘ f = id :=
    funext fun p => Function.update_self _ _ _
  rw [Measure.map_map (measurable_field lo) hf, he, Measure.map_id]

end SigmaModel.TiltPathCouple

namespace SigmaModel

open TiltPathCouple in
/-- The coupled descent exists for all step kernels and every law of the inputs
(P2:L5615–5621, L5668–5675). -/
theorem TiltPathCouple.proof : TiltPathCouple.Stmt := by
  intro r _ s hs D hD lo hi hlh κ hκ π hπ
  obtain ⟨Q₀, hQ₀, h₀⟩ := exists_start (D := D) lo κ hκ π
  have hle : lo.val ≤ hi.val := hlh
  have hhi := hi.isLt
  obtain ⟨Q, hQ, hlo, hsteps⟩ :=
    exists_steps hD lo κ hκ π Q₀ h₀ (hi.val - lo.val) (by omega)
  refine ⟨Q, hQ, hlo, fun l h1 h2 => hsteps l h1 ?_⟩
  have h3 : l.val + 1 ≤ hi.val := h2
  omega

end SigmaModel
