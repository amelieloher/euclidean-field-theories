module

public import SigmaModel.Proofs.Moves.EndCounts.Words
public import SigmaModel.Defs.Hist.Words

/-!
# Moves on disjoint patches (used for P2:L1835–1857)

A local marked move changes only its moving blocks and depends only on its patch. Hence
the inverse map is local, the support of a mark is local, and moves with disjoint patches
commute. Words of attempts whose failures have disjoint patches can be interleaved in any
order. These are general facts about `MoveRule.Local`.
-/

@[expose] public section

namespace SigmaModel.HistorySupportedReconstruction

open Compact MoveEndCounts

variable {X Y B J : Type*} [DecidableEq B] {block : X → B} {obs : Y → B} {n : ℕ}
  {rules : J → MoveRule X Y B block obs n}

/-- Two states agree on the sites whose block lies in `A`. -/
def AgreeOn (block : X → B) (obs : Y → B) (A : Set B) (r r' : Config X n × Config Y n) : Prop :=
  (∀ x, block x ∈ A → r.1 x = r'.1 x) ∧ ∀ y, obs y ∈ A → r.2 y = r'.2 y

omit [DecidableEq B] in
theorem AgreeOn.refl (A : Set B) (r : Config X n × Config Y n) : AgreeOn block obs A r r :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

omit [DecidableEq B] in
theorem AgreeOn.symm {A : Set B} {r r' : Config X n × Config Y n}
    (h : AgreeOn block obs A r r') : AgreeOn block obs A r' r :=
  ⟨fun x hx => (h.1 x hx).symm, fun y hy => (h.2 y hy).symm⟩

omit [DecidableEq B] in
theorem AgreeOn.trans {A : Set B} {r r' r'' : Config X n × Config Y n}
    (h : AgreeOn block obs A r r') (h' : AgreeOn block obs A r' r'') :
    AgreeOn block obs A r r'' :=
  ⟨fun x hx => (h.1 x hx).trans (h'.1 x hx), fun y hy => (h.2 y hy).trans (h'.2 y hy)⟩

omit [DecidableEq B] in
theorem AgreeOn.mono {A A' : Set B} {r r' : Config X n × Config Y n}
    (h : AgreeOn block obs A r r') (hA : A' ⊆ A) : AgreeOn block obs A' r r' :=
  ⟨fun x hx => h.1 x (hA hx), fun y hy => h.2 y (hA hy)⟩

section Rule

variable {j : MoveRule X Y B block obs n}

theorem map_agree_off (hj : j.Local) (mark : j.Mark) {A : Set B}
    (hA : ∀ b ∈ j.moving, b ∉ A) (r : Config X n × Config Y n) :
    AgreeOn block obs A (j.map mark r) r :=
  ⟨fun x hx => hj.2.1 r mark x fun h => hA _ h hx,
    fun y hy => hj.2.2.1 r mark y fun h => hA _ h hy⟩

theorem symm_agree_off (hj : j.Local) (mark : j.Mark) {A : Set B}
    (hA : ∀ b ∈ j.moving, b ∉ A) (r : Config X n × Config Y n) :
    AgreeOn block obs A ((j.map mark).symm r) r := by
  have h := map_agree_off hj mark hA ((j.map mark).symm r)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

theorem map_agree (hj : j.Local) (mark : j.Mark) {A : Set B} (hA : ∀ b ∈ j.patch, b ∈ A)
    {r r' : Config X n × Config Y n} (h : AgreeOn block obs A r r') :
    AgreeOn block obs A (j.map mark r) (j.map mark r') := by
  have hp := hj.2.2.2 r r' (fun x hx => h.1 x (hA _ hx)) (fun y hy => h.2 y (hA _ hy))
  constructor
  · intro x hx
    by_cases hm : block x ∈ j.moving
    · exact hp.2.2.1 mark x hm
    · rw [hj.2.1 r mark x hm, hj.2.1 r' mark x hm]
      exact h.1 x hx
  · intro y hy
    by_cases hm : obs y ∈ j.moving
    · exact hp.2.2.2 mark y hm
    · rw [hj.2.2.1 r mark y hm, hj.2.2.1 r' mark y hm]
      exact h.2 y hy

/-- The state with the coordinates of `r` on the patch and those of `r'` elsewhere. -/
def glue (j : MoveRule X Y B block obs n) (r r' : Config X n × Config Y n) :
    Config X n × Config Y n :=
  (fun x => if block x ∈ j.patch then r.1 x else r'.1 x,
    fun y => if obs y ∈ j.patch then r.2 y else r'.2 y)

theorem glue_patch (r r' : Config X n × Config Y n) :
    AgreeOn block obs (j.patch : Set B) (glue j r r') r :=
  ⟨fun _ hx => ite_eq_left (Finset.mem_coe.1 hx), fun _ hy => ite_eq_left (Finset.mem_coe.1 hy)⟩

theorem glue_off (r r' : Config X n × Config Y n) :
    AgreeOn block obs {b | b ∉ j.patch} (glue j r r') r' :=
  ⟨fun _ hx => ite_eq_right hx, fun _ hy => ite_eq_right hy⟩

theorem symm_agree (hj : j.Local) (mark : j.Mark) {A : Set B} (hA : ∀ b ∈ j.patch, b ∈ A)
    {s s' : Config X n × Config Y n} (h : AgreeOn block obs A s s') :
    AgreeOn block obs A ((j.map mark).symm s) ((j.map mark).symm s') := by
  set t := (j.map mark).symm s with ht
  set t' := (j.map mark).symm s' with ht'
  have hs : j.map mark t = s := by rw [ht, Equiv.apply_symm_apply]
  have hs' : j.map mark t' = s' := by rw [ht', Equiv.apply_symm_apply]
  have hoff : AgreeOn block obs {b | b ∈ A ∧ b ∉ j.moving} t t' := by
    have h1 : AgreeOn block obs {b | b ∈ A ∧ b ∉ j.moving} s t := by
      rw [← hs]
      exact map_agree_off hj mark (fun b hb hb' => hb'.2 hb) t
    have h2 : AgreeOn block obs {b | b ∈ A ∧ b ∉ j.moving} s' t' := by
      rw [← hs']
      exact map_agree_off hj mark (fun b hb hb' => hb'.2 hb) t'
    exact h1.symm.trans ((h.mono fun _ hb => hb.1).trans h2)
  set u := glue j t t' with hu
  have hut : AgreeOn block obs (j.patch : Set B) u t := glue_patch t t'
  have hmu : j.map mark u = j.map mark t' := by
    have hp := hj.2.2.2 u t hut.1 hut.2
    refine Prod.ext (funext fun x => ?_) (funext fun y => ?_)
    · by_cases hm : block x ∈ j.moving
      · rw [hp.2.2.1 mark x hm, hs, hs']
        exact h.1 x (hA _ (hj.1 hm))
      · rw [hj.2.1 u mark x hm, hj.2.1 t' mark x hm]
        by_cases hx : block x ∈ j.patch
        · exact (hut.1 x hx).trans (hoff.1 x ⟨hA _ hx, hm⟩)
        · exact (glue_off t t').1 x hx
    · by_cases hm : obs y ∈ j.moving
      · rw [hp.2.2.2 mark y hm, hs, hs']
        exact h.2 y (hA _ (hj.1 hm))
      · rw [hj.2.2.1 u mark y hm, hj.2.2.1 t' mark y hm]
        by_cases hy : obs y ∈ j.patch
        · exact (hut.2 y hy).trans (hoff.2 y ⟨hA _ hy, hm⟩)
        · exact (glue_off t t').2 y hy
  have hut' : u = t' := (j.map mark).injective hmu
  constructor
  · intro x hx
    by_cases hm : block x ∈ j.moving
    · rw [← hut']
      exact (hut.1 x (hj.1 hm)).symm
    · exact hoff.1 x ⟨hx, hm⟩
  · intro y hy
    by_cases hm : obs y ∈ j.moving
    · rw [← hut']
      exact (hut.2 y (hj.1 hm)).symm
    · exact hoff.2 y ⟨hy, hm⟩

theorem continuous_glue (r' : Config X n × Config Y n) :
    Continuous fun r => glue j r r' := by
  refine Continuous.prodMk (continuous_pi fun x => ?_) (continuous_pi fun y => ?_)
  · by_cases hx : block x ∈ j.patch
    · simp only [hx, ite_true]
      exact (continuous_apply x).comp continuous_fst
    · simp only [hx, ite_false]
      exact continuous_const
  · by_cases hy : obs y ∈ j.patch
    · simp only [hy, ite_true]
      exact (continuous_apply y).comp continuous_snd
    · simp only [hy, ite_false]
      exact continuous_const

/-- The closed support of a mark depends only on the patch. -/
theorem support_agree (hj : j.Local) {r r' : Config X n × Config Y n} {mark : j.Mark}
    (h : AgreeOn block obs (j.patch : Set B) r r') (hs : (r, mark) ∈ j.support) :
    (r', mark) ∈ j.support := by
  let Φ : j.State × j.Mark → j.State × j.Mark := fun z => (glue j z.1 r', z.2)
  have hΦ : Continuous Φ :=
    ((continuous_glue r').comp continuous_fst).prodMk continuous_snd
  have hmaps : Set.MapsTo Φ {z | 0 < j.fail z} {z | 0 < j.fail z} := by
    intro z hz
    have ha : AgreeOn block obs (j.patch : Set B) (glue j z.1 r') z.1 := glue_patch z.1 r'
    have hp := hj.2.2.2 (glue j z.1 r') z.1 ha.1 ha.2
    change 0 < j.fail (glue j z.1 r', z.2)
    rw [hp.2.1]
    exact hz
  have h1 : Φ (r, mark) ∈ j.support := map_mem_closure hΦ hs hmaps
  have h2 : Φ (r, mark) = (r', mark) := by
    refine Prod.ext (Prod.ext (funext fun x => ?_) (funext fun y => ?_)) rfl
    · by_cases hx : block x ∈ j.patch
      · exact (ite_eq_left hx).trans (h.1 x hx)
      · exact ite_eq_right hx
    · by_cases hy : obs y ∈ j.patch
      · exact (ite_eq_left hy).trans (h.2 y hy)
      · exact ite_eq_right hy
  rwa [h2] at h1

end Rule

/-- Two local moves with disjoint patches commute. -/
theorem map_comm {j k : MoveRule X Y B block obs n} (hj : j.Local) (hk : k.Local)
    (hjk : Disjoint j.patch k.patch) (m : j.Mark) (m' : k.Mark)
    (r : Config X n × Config Y n) :
    j.map m (k.map m' r) = k.map m' (j.map m r) := by
  have hkj : AgreeOn block obs (j.patch : Set B) (k.map m' r) r :=
    map_agree_off hk m' (fun b hb hb' => Finset.disjoint_left.1 hjk hb' (hk.1 hb)) r
  have hjk' : AgreeOn block obs (k.patch : Set B) (j.map m r) r :=
    map_agree_off hj m (fun b hb hb' => Finset.disjoint_left.1 hjk (hj.1 hb) hb') r
  have hpj := hj.2.2.2 _ _ hkj.1 hkj.2
  have hpk := hk.2.2.2 _ _ hjk'.1 hjk'.2
  refine Prod.ext (funext fun x => ?_) (funext fun y => ?_)
  · by_cases hm : block x ∈ j.moving
    · have hm' : block x ∉ k.moving := fun h => Finset.disjoint_left.1 hjk (hj.1 hm) (hk.1 h)
      rw [hpj.2.2.1 m x hm, hk.2.1 (j.map m r) m' x hm']
    · rw [hj.2.1 (k.map m' r) m x hm]
      by_cases hm' : block x ∈ k.moving
      · exact (hpk.2.2.1 m' x hm').symm
      · rw [hk.2.1 r m' x hm', hk.2.1 (j.map m r) m' x hm', hj.2.1 r m x hm]
  · by_cases hm : obs y ∈ j.moving
    · have hm' : obs y ∉ k.moving := fun h => Finset.disjoint_left.1 hjk (hj.1 hm) (hk.1 h)
      rw [hpj.2.2.2 m y hm, hk.2.2.1 (j.map m r) m' y hm']
    · rw [hj.2.2.1 (k.map m' r) m y hm]
      by_cases hm' : obs y ∈ k.moving
      · exact (hpk.2.2.2 m' y hm').symm
      · rw [hk.2.2.1 r m' y hm', hk.2.2.1 (j.map m r) m' y hm', hj.2.2.1 r m y hm]

/-! ### Words -/

/-- If both attempts fail, their patches are disjoint. -/
def Indep (a b : Attempt rules) : Prop :=
  a.2.isSome → b.2.isSome → Disjoint (rules a.1).patch (rules b.1).patch

theorem attemptMap_comm (hl : ∀ j, (rules j).Local) {a b : Attempt rules} (h : Indep a b)
    (r : Config X n × Config Y n) :
    attemptMap a (attemptMap b r) = attemptMap b (attemptMap a r) := by
  obtain ⟨j, m⟩ := a
  obtain ⟨k, m'⟩ := b
  cases m with
  | none => rfl
  | some m =>
    cases m' with
    | none => rfl
    | some m' => exact map_comm (hl j) (hl k) (h rfl rfl) m m' r

theorem runState_comm (hl : ∀ j, (rules j).Local) {b : Attempt rules}
    (l : List (Attempt rules)) (h : ∀ a ∈ l, Indep a b) (r : Config X n × Config Y n) :
    runState (attemptMap b r) l = attemptMap b (runState r l) := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    rw [runState_cons, runState_cons, attemptMap_comm hl (h a List.mem_cons_self),
      ih fun c hc => h c (List.mem_cons_of_mem _ hc)]

/-- Running an interleaving is running one word and then the other. -/
theorem runState_merge (hl : ∀ j, (rules j).Local) (le : Attempt rules → Attempt rules → Bool)
    (l₁ l₂ : List (Attempt rules)) (h : ∀ a ∈ l₁, ∀ b ∈ l₂, Indep a b)
    (r : Config X n × Config Y n) :
    runState r (l₁.merge l₂ le) = runState (runState r l₂) l₁ := by
  induction l₁ generalizing l₂ r with
  | nil => rw [List.nil_merge]; rfl
  | cons a l₁ ih₁ =>
    induction l₂ generalizing r with
    | nil => rw [List.merge_right]; rfl
    | cons b l₂ ih₂ =>
      rw [List.cons_merge_cons]
      split
      · rw [runState_cons, ih₁ (b :: l₂) (fun c hc => h c (List.mem_cons_of_mem _ hc)),
          runState_cons (runState r (b :: l₂)),
          runState_comm hl (b := a) (b :: l₂) (r := r)]
        intro c hc hcs has
        exact (h a List.mem_cons_self c hc has hcs).symm
      · rw [runState_cons, ih₂ (fun c hc d hd => h c hc d (List.mem_cons_of_mem _ hd)),
          runState_cons r b]

theorem runState_success (l : List (Attempt rules)) (h : ∀ a ∈ l, a.2 = none)
    (r : Config X n × Config Y n) : runState r l = r := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    have ha : attemptMap a r = r :=
      attemptMap_of_success (by simp [failureAt, h a List.mem_cons_self]) r
    rw [runState_cons, ha, ih fun c hc => h c (List.mem_cons_of_mem _ hc)]

theorem supported_agree (hl : ∀ j, (rules j).Local) {a : Attempt rules} {A : Set B}
    (hA : a.2.isSome → ∀ b ∈ (rules a.1).patch, b ∈ A) {r r' : Config X n × Config Y n}
    (h : AgreeOn block obs A r r') (hs : Supported a r) :
    Supported a r' ∧ AgreeOn block obs A (attemptMap a r) (attemptMap a r') := by
  obtain ⟨j, m⟩ := a
  cases m with
  | none => exact ⟨trivial, h⟩
  | some m =>
    exact ⟨support_agree (hl j) (h.mono fun b hb => hA rfl b hb) hs,
      map_agree (hl j) m (hA rfl) h⟩

/-- Support of a word depends only on the patches of its failures. -/
theorem supportedWord_agree (hl : ∀ j, (rules j).Local) (l : List (Attempt rules)) {A : Set B}
    (hA : ∀ a ∈ l, a.2.isSome → ∀ b ∈ (rules a.1).patch, b ∈ A)
    {r r' : Config X n × Config Y n} (h : AgreeOn block obs A r r') (hs : SupportedWord r l) :
    SupportedWord r' l := by
  induction l generalizing r r' with
  | nil => intro k; exact k.elim0
  | cons a l ih =>
    rw [supportedWord_cons] at hs ⊢
    obtain ⟨h1, h2⟩ := supported_agree hl (hA a List.mem_cons_self) h hs.1
    exact ⟨h1, ih (fun c hc => hA c (List.mem_cons_of_mem _ hc)) h2 hs.2⟩

theorem supportedWord_step (hl : ∀ j, (rules j).Local) {a : Attempt rules}
    (l : List (Attempt rules)) (h : ∀ b ∈ l, Indep a b) {r : Config X n × Config Y n}
    (hs : SupportedWord r l) : SupportedWord (attemptMap a r) l := by
  obtain ⟨j, m⟩ := a
  cases m with
  | none => exact hs
  | some m =>
    refine supportedWord_agree hl l
      (A := {c | ∃ b ∈ l, b.2.isSome ∧ c ∈ (rules b.1).patch})
      (fun b hb hbs c hc => ⟨b, hb, hbs, hc⟩) ?_ hs
    refine (map_agree_off (hl j) m ?_ r).symm
    rintro c hc ⟨b, hb, hbs, hcb⟩
    exact Finset.disjoint_left.1 (h b hb rfl hbs) ((hl j).1 hc) hcb

/-- An interleaving of two supported independent words is supported. -/
theorem supportedWord_merge (hl : ∀ j, (rules j).Local)
    (le : Attempt rules → Attempt rules → Bool)
    (l₁ l₂ : List (Attempt rules)) (h : ∀ a ∈ l₁, ∀ b ∈ l₂, Indep a b)
    {r : Config X n × Config Y n} (h₁ : SupportedWord r l₁) (h₂ : SupportedWord r l₂) :
    SupportedWord r (l₁.merge l₂ le) := by
  induction l₁ generalizing l₂ r with
  | nil => rwa [List.nil_merge]
  | cons a l₁ ih₁ =>
    induction l₂ generalizing r with
    | nil => rwa [List.merge_right]
    | cons b l₂ ih₂ =>
      have h₁' := (supportedWord_cons _ _ _).1 h₁
      have h₂' := (supportedWord_cons _ _ _).1 h₂
      rw [List.cons_merge_cons]
      split
      · refine (supportedWord_cons _ _ _).2 ⟨h₁'.1, ih₁ (b :: l₂)
          (fun c hc => h c (List.mem_cons_of_mem _ hc)) h₁'.2 ?_⟩
        exact supportedWord_step hl _ (h a List.mem_cons_self) h₂
      · refine (supportedWord_cons _ _ _).2 ⟨h₂'.1, ih₂
          (fun c hc d hd => h c hc d (List.mem_cons_of_mem _ hd)) ?_ h₂'.2⟩
        refine supportedWord_step hl _ (fun c hc hbs hcs => ?_) h₁
        exact (h c hc b List.mem_cons_self hcs hbs).symm

/-! ### Backward words -/

/-- The inverse of a word, applied to an end state. -/
def runBack (l : List (Attempt rules)) (r : Config X n × Config Y n) : Config X n × Config Y n :=
  l.reverse.foldl (fun z a => (attemptMap a).symm z) r

theorem runBack_cons (a : Attempt rules) (l : List (Attempt rules))
    (r : Config X n × Config Y n) :
    runBack (a :: l) r = (attemptMap a).symm (runBack l r) := by
  simp [runBack]

theorem runBack_append (l l' : List (Attempt rules)) (r : Config X n × Config Y n) :
    runBack (l ++ l') r = runBack l (runBack l' r) := by
  simp [runBack]

theorem runState_runBack (l : List (Attempt rules)) (r : Config X n × Config Y n) :
    runState (runBack l r) l = r := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [runBack_cons, runState_cons, Equiv.apply_symm_apply, ih]

theorem runBack_agree_off (hl : ∀ j, (rules j).Local) (l : List (Attempt rules)) {A : Set B}
    (hA : ∀ a ∈ l, a.2.isSome → ∀ b ∈ (rules a.1).moving, b ∉ A)
    (r : Config X n × Config Y n) : AgreeOn block obs A (runBack l r) r := by
  induction l with
  | nil => exact AgreeOn.refl _ _
  | cons a l ih =>
    rw [runBack_cons]
    refine AgreeOn.trans ?_ (ih fun c hc => hA c (List.mem_cons_of_mem _ hc))
    have ha := hA a List.mem_cons_self
    obtain ⟨j, m⟩ := a
    cases m with
    | none => exact AgreeOn.refl _ _
    | some m => exact symm_agree_off (hl j) m (ha rfl) _

theorem runBack_agree (hl : ∀ j, (rules j).Local) (l : List (Attempt rules)) {A : Set B}
    (hA : ∀ a ∈ l, a.2.isSome → ∀ b ∈ (rules a.1).patch, b ∈ A)
    {r r' : Config X n × Config Y n} (h : AgreeOn block obs A r r') :
    AgreeOn block obs A (runBack l r) (runBack l r') := by
  induction l with
  | nil => exact h
  | cons a l ih =>
    rw [runBack_cons, runBack_cons]
    have ha := hA a List.mem_cons_self
    have hi := ih fun c hc => hA c (List.mem_cons_of_mem _ hc)
    obtain ⟨j, m⟩ := a
    cases m with
    | none => exact hi
    | some m => exact symm_agree (hl j) m (ha rfl) hi

end SigmaModel.HistorySupportedReconstruction
