module

public import SigmaModel.Defs.Hist.Hypotheses
public import SigmaModel.Proofs.Hist.ScoreCovariance.Ambient

/-!
# Fixed-volume first-jet bounds for local history weights

Tools for HistoryScoreIdentity (P2:L1510–1512, L1714–1724, L1760, L1997–2001). At a fixed step
and volume the local weights, and the inverse maps of the history words, are tame uniformly over
all words: marks and priorities vary, and there are finitely many shapes. This is the domination
needed to differentiate under the history integral. No strength threshold is used.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryScoreIdentity

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  (d : StepData X Y (Site R R) J n)

/-- A map of states read on joint configurations. -/
def lift (T : State X Y n → State X Y n) (q : Config (X ⊕ Y) n) : Config (X ⊕ Y) n :=
  joinState (T (splitState q))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem join_split (q : Config (X ⊕ Y) n) : joinState (splitState q) = q := by
  funext z
  cases z <;> rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem split_join (r : State X Y n) : splitState (joinState r) = r := rfl

/-- The factor of one attempt. -/
def attemptFactor (j : J) (o : Option (d.rules j).Mark) (r : State X Y n) : ℝ :=
  match o with
  | none => (d.rules j).pass r
  | some mark => (d.rules j).fail (r, mark)

/-- The inverse Jacobian factor of one attempt. -/
def jacFactor (j : J) (o : Option (d.rules j).Mark) (r : State X Y n) : ℝ :=
  match o with
  | none => 1
  | some mark => d.invJac j mark r

variable {d} {C c₀ cPath : ℝ} {P : ℕ}

omit [DecidableEq X] [DecidableEq Y] in
theorem tameFn_of_smooth {κ : Type*} {f : State X Y n → ℝ} (hf : SmoothOn f Set.univ) :
    TameFn fun (_ : κ) (q : Config (X ⊕ Y) n) => f (splitState q) :=
  TameFn.of_contDiffOn (f := fun q => f (splitState q))
    (hf.of_le (by exact_mod_cast le_top))

/-- Scalar families from their `SmoothOn`, value and first-jet bounds. -/
theorem tameFn_of_jets {κ : Type*} {f : κ → State X Y n → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hs : ∀ k, SmoothOn (f k) Set.univ) (hv : ∀ k r, |f k r| ≤ M)
    (hj : ∀ k r (x : X ⊕ Y) (v : Amb n), ‖v‖ ≤ 1 → |jointJet (f k) r ![x] ![v]| ≤ M) :
    TameFn fun k (q : Config (X ⊕ Y) n) => f k (splitState q) := by
  refine TameFn.of_directions hM (fun k u hu => ?_) (fun k q => hv k _) fun k q x v hv' => ?_
  · exact ((hs k).contDiffAt (isOpen_regular.mem_nhds hu)).differentiableAt (by simp)
  · have h := hj k (splitState q) x v hv'
    unfold jointJet jet at h
    rw [join_split, iteratedFDeriv_one_apply] at h
    simp only [Matrix.cons_val_fin_one, Function.comp_def] at h
    rw [Real.norm_eq_abs]
    exact h

omit [Fintype J] [LinearOrder J] [NeZero R] in
private theorem tame_invMap (hs : RuleSmooth d C P) (j : J) (hC : 0 ≤ C) :
    TameMap fun mark : (d.rules j).Mark => lift ((d.rules j).map mark).symm := by
  set T : (d.rules j).Mark → State X Y n → State X Y n :=
    fun mark => ((d.rules j).map mark).symm with hT
  let g : (d.rules j).Mark → X ⊕ Y → Config (X ⊕ Y) n → Amb n :=
    fun mark z q => (joinState (T mark (splitState q)) z : Amb n)
  have he : ∀ mark, normalizedExtension (fun q => sv (lift (T mark) q)) =
      fun u z => normalizedExtension (g mark z) u := by
    intro mark
    funext u z
    by_cases h : ∀ x, u x ≠ 0
    · simp only [ext_of_regular _ h]
      rfl
    · simp only [ext_of_not_regular _ h, Pi.zero_apply]
  have hd : ∀ mark z, ∀ u ∈ regular (X ⊕ Y) n,
      DifferentiableAt ℝ (normalizedExtension (g mark z)) u := by
    intro mark z u hu
    have h := hs.maps j mark z (T mark) (Or.inr rfl)
    exact (h.contDiffAt (isOpen_regular.mem_nhds hu)).differentiableAt (by simp)
  have hD : ∀ mark, ∀ u ∈ regular (X ⊕ Y) n,
      DifferentiableAt ℝ (normalizedExtension (fun q => sv (lift (T mark) q))) u := by
    intro mark u hu
    rw [he]
    exact differentiableAt_pi.mpr fun z => hd mark z u hu
  refine TameFn.of_directions (M := max C 1) (hC.trans (le_max_left _ _)) hD
    (fun mark q => ?_) fun mark q x v hv => ?_
  · refine (pi_norm_le_iff_of_nonneg (hC.trans (le_max_left _ _))).mpr fun z => ?_
    exact (CompactMinimumTools.norm_unitSpin _).le.trans (le_max_right _ _)
  · refine (pi_norm_le_iff_of_nonneg (hC.trans (le_max_left _ _))).mpr fun z => ?_
    refine le_trans ?_ (le_max_left C 1)
    have h := (hs.mapBound 1 ![x] ![v] (splitState q) le_rfl (by norm_num)
      (fun _ => by simpa using hv) j mark z).2
    unfold vectorJet jet at h
    rw [join_split, iteratedFDeriv_one_apply] at h
    have hq := sv_mem_regular (n := n) q
    rw [he, fderiv_pi fun z => hd mark z _ hq, ContinuousLinearMap.pi_apply]
    simp only [Matrix.cons_val_fin_one, Function.comp_def] at h
    exact h

omit [Fintype J] [LinearOrder J] [NeZero R] in
/-- The inverse of one attempt map, uniformly in its mark. -/
theorem tame_attempt (hs : RuleSmooth d C P) (hC : 0 ≤ C) (j : J) :
    TameMap fun o : Option (d.rules j).Mark =>
      lift (attemptMap (n := n) (rules := d.rules) ⟨j, o⟩).symm := by
  refine TameMap.option ?_ (tame_invMap hs j hC)
  have he : (fun _ : Unit => lift (attemptMap (n := n) (rules := d.rules) ⟨j, none⟩).symm) =
      fun _ q => q :=
    funext fun _ => funext fun q => join_split q
  rw [he]
  exact TameMap.id

theorem tame_attemptFactor (hp : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    (j : J) : TameFn fun (o : Option (d.rules j).Mark) q =>
      attemptFactor d j o (splitState q) := by
  have hC : 0 ≤ C := zero_le_one.trans hp.positive.1
  have hb : 0 ≤ d.b := zero_le_one.trans hp.positive.2.1
  have := (hp.normalized j).1
  have : Nonempty (d.rules j).Mark :=
    MeasureTheory.nonempty_of_isProbabilityMeasure (d.rules j).reference
  refine TameFn.option ?_ ?_
  · exact tameFn_of_smooth (hs.factors j (Classical.arbitrary _)).1
  · refine tameFn_of_jets (M := max C (C * d.b ^ P)) (hC.trans (le_max_left _ _))
      (fun mark => (hs.factors j mark).2.1) (fun mark r => ?_) fun mark r x v hv => ?_
    · obtain ⟨-, -, -, -, -, -, -, -, h0, -⟩ := hp.normalized j
      change |(d.rules j).fail (r, mark)| ≤ _
      rw [abs_of_nonneg (h0 _)]
      exact (hp.failBound j r mark).trans (le_max_left _ _)
    · exact ((hs.quantitative 1 ![x] ![v] r le_rfl (by norm_num)
        (fun _ => by simpa using hv)).2 j mark).2.1.trans (le_max_right _ _)

theorem tame_jacFactor (hp : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P) (j : J) :
    TameFn fun (o : Option (d.rules j).Mark) q => jacFactor d j o (splitState q) := by
  have hC : 0 ≤ C := zero_le_one.trans hp.positive.1
  refine TameFn.option (TameFn.const 1) ?_
  refine tameFn_of_jets hC (fun mark => (hs.factors j mark).2.2) (fun mark r => ?_)
    fun mark r x v hv => ?_
  · obtain ⟨-, -, h⟩ := hp.jacobian j mark
    change |d.invJac j mark r| ≤ _
    rw [abs_of_pos (h r).1]
    exact (h r).2
  · exact ((hs.quantitative 1 ![x] ![v] r le_rfl (by norm_num)
      (fun _ => by simpa using hv)).2 j mark).2.2

/-- The words of one shape. -/
abbrev Fibre (s : Shape J d.budget) := (s.1 → ℝ) × Marks d.rules s

variable (d) in
/-- The word of one shape with given priorities and marks. -/
def word (s : Shape J d.budget) (k : Fibre (d := d) s) : d.Word := ⟨s, k⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem preTest_eq (g : d.Word) (r : State X Y n) (i : ℕ) :
    d.preTest g r i = (((List.finRange g.1.2.1.val).drop i).reverse).foldl
      (fun z a => (attemptMap (g.attempt a)).symm z) r := by
  unfold StepData.preTest Word.attempts
  rw [List.ofFn_eq_map, ← List.map_drop, ← List.map_reverse, List.foldl_map]

theorem tame_preTest (hp : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    (s : Shape J d.budget) (i : ℕ) :
    TameMap fun k : Fibre (d := d) s => lift fun r => d.preTest (word d s k) r i := by
  have hC : 0 ≤ C := zero_le_one.trans hp.positive.1
  have key : ∀ L : List (Fin s.2.1.val), TameMap fun k : Fibre (d := d) s =>
      lift (n := n) fun r => L.foldl
        (fun z a => (attemptMap ((word d s k).attempt a)).symm z) r := by
    intro L
    induction L with
    | nil =>
      have he : (fun k : Fibre (d := d) s => lift (n := n) fun r =>
          ([] : List (Fin s.2.1.val)).foldl
            (fun z a => (attemptMap ((word d s k).attempt a)).symm z) r) = fun _ q => q :=
        funext fun _ => funext fun q => join_split q
      rw [he]
      exact TameMap.id
    | cons a L ih =>
      have ha : TameMap fun k : Fibre (d := d) s =>
          lift (n := n) (attemptMap ((word d s k).attempt a)).symm :=
        (tame_attempt hs hC (s.2.2 a).1).reindex fun k : Fibre (d := d) s => (k.2 a).getRight?
      exact ih.comp ha
  have he : (fun k : Fibre (d := d) s => lift (n := n) fun r => d.preTest (word d s k) r i) =
      fun k => lift fun r => (((List.finRange s.2.1.val).drop i).reverse).foldl
        (fun z a => (attemptMap ((word d s k).attempt a)).symm z) r := by
    exact funext fun k => funext fun q =>
      congrArg joinState (preTest_eq (word d s k) (splitState q) i)
  rw [he]
  exact key _

theorem tame_word (hp : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    (s : Shape J d.budget) :
    TameFn fun (k : Fibre (d := d) s) q => d.localWeight (word d s k) (splitState q) := by
  classical
  have hpre : ∀ (i : ℕ) (a : Fin s.2.1.val),
      TameFn (fun (k : Fibre (d := d) s) q => jacFactor d (s.2.2 a).1 (k.2 a).getRight?
        (d.preTest (word d s k) (splitState q) i)) ∧
      TameFn (fun (k : Fibre (d := d) s) q => attemptFactor d (s.2.2 a).1 (k.2 a).getRight?
        (d.preTest (word d s k) (splitState q) i)) := by
    intro i a
    exact ⟨((tame_jacFactor hp hs (s.2.2 a).1).reindex
        fun k : Fibre (d := d) s => (k.2 a).getRight?).comp (tame_preTest hp hs s i),
      ((tame_attemptFactor hp hs (s.2.2 a).1).reindex
        fun k : Fibre (d := d) s => (k.2 a).getRight?).comp (tame_preTest hp hs s i)⟩
  have hjac : TameFn fun (k : Fibre (d := d) s) q =>
      d.jacobian (word d s k) (splitState q) := by
    have he : (fun (k : Fibre (d := d) s) (q : Config (X ⊕ Y) n) =>
        d.jacobian (word d s k) (splitState q)) = fun k q => ∏ a : Fin s.2.1.val,
          jacFactor d (s.2.2 a).1 (k.2 a).getRight?
            (d.preTest (word d s k) (splitState q) (a.val + 1)) := by
      funext k q
      unfold StepData.jacobian
      refine Finset.prod_congr rfl fun a _ => ?_
      simp only [jacFactor, Word.attempt, word]
      cases (k.2 a).getRight? <;> rfl
    rw [he]
    exact TameFn.finsetProd _ fun a _ => (hpre (a.val + 1) a).1
  have hden : TameFn fun (k : Fibre (d := d) s) q => ∏ a : Fin s.2.1.val,
      if d.last (word d s k) a then 1 else d.attemptDensity (word d s k) (splitState q) a := by
    refine TameFn.finsetProd _ fun a _ => ?_
    by_cases hl : ∀ b : Fin s.2.1.val, a < b → (s.2.2 b).1 ≠ (s.2.2 a).1
    · have he : (fun (k : Fibre (d := d) s) (q : Config (X ⊕ Y) n) =>
          if d.last (word d s k) a then (1 : ℝ)
            else d.attemptDensity (word d s k) (splitState q) a) = fun _ _ => 1 :=
        funext fun k => funext fun q => ite_eq_left hl
      rw [he]
      exact TameFn.const 1
    · have he : (fun (k : Fibre (d := d) s) (q : Config (X ⊕ Y) n) =>
          if d.last (word d s k) a then (1 : ℝ)
            else d.attemptDensity (word d s k) (splitState q) a) =
          fun k q => attemptFactor d (s.2.2 a).1 (k.2 a).getRight?
            (d.preTest (word d s k) (splitState q) a.val) := by
        funext k q
        refine (ite_eq_right (c := d.last (word d s k) a) hl).trans ?_
        unfold StepData.attemptDensity
        simp only [attemptFactor, Word.attempt, word]
        cases (k.2 a).getRight? <;> rfl
      rw [he]
      exact (hpre a.val a).2
  have hcut : TameFn fun (k : Fibre (d := d) s) q =>
      ∏ z ∈ Finset.univ.filter fun z => (d.cutoffPatch z ∩
          s.failures.biUnion fun j => (d.rules j).moving).Nonempty,
        d.cutoff z ((word d s k).undo (splitState q)) := by
    refine TameFn.finsetProd _ fun z _ => ?_
    have hz : SmoothOn (d.cutoff z) Set.univ := (hp.cutoff z).2.1
    exact (tameFn_of_smooth (κ := Fibre (d := d) s) hz).comp (tame_preTest hp hs s 0)
  exact (hjac.mul hden).mul hcut

/-- All local weights of a step, uniformly over the words. -/
theorem tame_localWeight (hp : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P) :
    TameFn fun (g : d.Word) q => d.localWeight g (splitState q) :=
  TameFn.sigma fun s => tame_word hp hs s

/-- The inverse map of every word, uniformly over the words. -/
theorem tame_wordUndo (hp : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P) :
    TameMap fun g : d.Word => lift fun r => g.undo r :=
  TameFn.sigma (f := fun (g : d.Word) q => sv (lift (fun r => g.undo r) q))
    fun s => tame_preTest hp hs s 0

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem length_memberList_le (γ : d.Collection) : (memberList γ).length ≤ Fintype.card J :=
  (List.length_filterMap_le _ _).trans (by
    rw [Finset.length_sort]
    exact Finset.card_le_univ _)

/-- The product of the local weights of a collection. -/
theorem tame_memberProd (hp : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P) :
    TameFn fun (γ : d.Collection) q =>
      ((memberList γ).map fun g => d.localWeight g (splitState q)).prod :=
  ((tame_localWeight hp hs).listProd (Fintype.card J)).reindex
    fun γ => ⟨memberList γ, length_memberList_le γ⟩

/-- The inverse map of a collection. -/
theorem tame_collectionUndo (hp : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P) :
    TameMap fun γ : d.Collection => lift (Collection.undo γ) := by
  have key : ∀ (l : List d.Word) (q : Config (X ⊕ Y) n),
      l.foldl (fun z g => lift (fun r => g.undo r) z) q =
        lift (fun r => l.foldl (fun z g => g.undo z) r) q := by
    intro l
    induction l with
    | nil => exact fun q => (join_split q).symm
    | cons g l ih =>
      intro q
      rw [List.foldl_cons, ih]
      rfl
  have he : (fun γ : d.Collection => lift (n := n) (Collection.undo γ)) =
      fun γ q => (memberList γ).foldl (fun z g => lift (fun r => g.undo r) z) q :=
    funext fun γ => funext fun q => (key (memberList γ) q).symm
  rw [he]
  exact ((tame_wordUndo hp hs).listFold (Fintype.card J)).reindex
    fun γ => ⟨memberList γ, length_memberList_le γ⟩

end

end SigmaModel.HistoryScoreIdentity
