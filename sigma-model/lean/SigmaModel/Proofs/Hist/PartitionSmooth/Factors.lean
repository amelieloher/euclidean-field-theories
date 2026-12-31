module

public import SigmaModel.Defs.Hist.Hypotheses
public import SigmaModel.Proofs.Hist.PartitionSmooth.Ambient

/-!
# Uniform jets of history weights

Used for `HistoryPartitionSmooth` (P2:L1815, L1878): the product of the local weights of a
collection and its inverse map have jets of every order which are bounded uniformly in the
collection. The bounds come from the fixed volume domination in `RuleSmooth`.
-/

@[expose] public section

namespace SigmaModel.HistoryPartitionSmooth

open Set Filter LiftFlatScore Compact Hist
open scoped Topology

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  (d : StepData X Y (Site R R) J n) {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}

/-- The inverse maps of a list of attempts, applied from the head. -/
def back (l : List (Attempt d.rules)) (r : State X Y n) : State X Y n :=
  l.foldl (fun z a => (attemptMap a).symm z) r

/-- Names of the local scalar factors. -/
abbrev Prim : Type :=
  Unit ⊕ (X ⊕ Y) ⊕ J ⊕ (Σ j, (d.rules j).Mark) ⊕ (Σ j, (d.rules j).Mark)

/-- The local scalar factors: one, cutoffs, passes, failures, inverse Jacobians. -/
noncomputable def prim : Prim d → State X Y n → ℝ :=
  Sum.elim (fun _ _ => 1) <| Sum.elim (fun z => d.cutoff z) <|
    Sum.elim (fun j => (d.rules j).pass) <|
      Sum.elim (fun p r => (d.rules p.1).fail (r, p.2)) (fun p => d.invJac p.1 p.2)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem ambientChart_univ_eq :
    ambientChart (splitState ⁻¹' (univ : Set (State X Y n))) = nonzero X Y n := by
  ext v
  exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, trivial⟩⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem ambientChart_univ_eq' :
    ambientChart (univ : Set (Config (X ⊕ Y) n)) = nonzero X Y n := by
  ext v
  exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, trivial⟩⟩

theorem uniformJets_prim (h : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P) :
    UniformJets (fun _ => unitPoints X Y n) (fun p => lift (prim d p)) := by
  have hmark (j : J) : Nonempty (d.rules j).Mark := by
    have := (h.normalized j).1
    exact MeasureTheory.nonempty_of_isProbabilityMeasure (d.rules j).reference
  have hfac (j : J) (mark : (d.rules j).Mark) := hs.factors j mark
  have h1 : UniformJets (fun _ => unitPoints X Y n)
      (fun _ : Unit => lift (fun _ : State X Y n => (1 : ℝ))) := by
    refine uniformJets_of_sites (fun _ : Unit => fun _ : State X Y n => (1 : ℝ)) ?_ ?_
    · intro _
      refine (contDiffOn_const (c := (1 : ℝ))).congr fun v hv => ?_
      exact lift_of_mem _ hv
    · intro m
      refine ⟨‖(1 : ℝ)‖, by norm_num, fun _ I v r _ => ?_⟩
      have he : normalizedExtension ((fun _ : State X Y n => (1 : ℝ)) ∘ splitState)
          =ᶠ[𝓝 (amb r)] fun _ => 1 := by
        filter_upwards [isOpen_nonzero.mem_nhds (amb_mem_nonzero r)] with w hw
        exact lift_of_mem _ hw
      change ‖iteratedFDeriv ℝ m _ (amb r) _‖ ≤ _
      rw [(he.iteratedFDeriv ℝ m).eq_of_nhds]
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      cases m with
      | zero => simp [norm_iteratedFDeriv_zero]
      | succ m => simp [iteratedFDeriv_succ_const]
  have h2 : UniformJets (fun _ => unitPoints X Y n) (fun z => lift (d.cutoff z)) := by
    refine uniformJets_of_sites _ (fun z => ?_) (fun m => ?_)
    · rw [← ambientChart_univ_eq]
      exact (h.cutoff z).2.1
    · obtain ⟨K, hK, hb⟩ := hs.allOrders m
      exact ⟨K, hK, fun z I v r hv => (hb I v r hv).1 z⟩
  have h3 : UniformJets (fun _ => unitPoints X Y n) (fun j => lift (d.rules j).pass) := by
    refine uniformJets_of_sites _ (fun j => ?_) (fun m => ?_)
    · rw [← ambientChart_univ_eq]
      exact (hfac j (hmark j).some).1
    · obtain ⟨K, hK, hb⟩ := hs.allOrders m
      exact ⟨K, hK, fun j I v r hv => ((hb I v r hv).2 j (hmark j).some).1⟩
  have h4 : UniformJets (fun _ => unitPoints X Y n)
      (fun p : Σ j, (d.rules j).Mark => lift (fun r => (d.rules p.1).fail (r, p.2))) := by
    refine uniformJets_of_sites (fun p : Σ j, (d.rules j).Mark =>
      fun r => (d.rules p.1).fail (r, p.2)) (fun p => ?_) (fun m => ?_)
    · rw [← ambientChart_univ_eq]
      exact (hfac p.1 p.2).2.1
    · obtain ⟨K, hK, hb⟩ := hs.allOrders m
      exact ⟨K, hK, fun p I v r hv => ((hb I v r hv).2 p.1 p.2).2.1⟩
  have h5 : UniformJets (fun _ => unitPoints X Y n)
      (fun p : Σ j, (d.rules j).Mark => lift (d.invJac p.1 p.2)) := by
    refine uniformJets_of_sites (fun p : Σ j, (d.rules j).Mark => d.invJac p.1 p.2)
      (fun p => ?_) (fun m => ?_)
    · rw [← ambientChart_univ_eq]
      exact (hfac p.1 p.2).2.2
    · obtain ⟨K, hK, hb⟩ := hs.allOrders m
      exact ⟨K, hK, fun p I v r hv => ((hb I v r hv).2 p.1 p.2).2.2.1⟩
  have key := h1.sum_elim (h2.sum_elim (h3.sum_elim (h4.sum_elim h5)))
  refine key.congr fun p x _ => ?_
  rcases p with _ | _ | _ | _ | _ <;> exact EventuallyEq.rfl

omit [DecidableEq X] [DecidableEq Y] in
theorem transport_id_eventuallyEq {x : X ⊕ Y → Amb n} (hx : x ∈ unitPoints X Y n) :
    transport (fun r : State X Y n => r) =ᶠ[𝓝 x] radial := by
  filter_upwards [isOpen_nonzero.mem_nhds (unitPoints_subset hx)] with v hv
  rw [transport_of_mem _ hv, radial_eq_amb hv]

omit [DecidableEq X] [DecidableEq Y] in
theorem uniformJets_transport_id (ι : Type*) :
    UniformJets (fun _ : ι => unitPoints X Y n)
      (fun _ => transport (fun r : State X Y n => r)) :=
  (UniformJets.of_compact isCompact_unitPoints fun _ hx _ =>
    contDiffAt_radial (unitPoints_subset hx)).congr fun _ _ hx => transport_id_eventuallyEq hx

omit [Fintype J] [LinearOrder J] [NeZero R] in
theorem uniformJets_attempt (hs : RuleSmooth d C P) :
    UniformJets (fun _ => unitPoints X Y n)
      (fun a : Attempt d.rules => transport (attemptMap a).symm) := by
  have h2 : UniformJets (fun _ => unitPoints X Y n)
      (fun p : (Σ j, (d.rules j).Mark) × (X ⊕ Y) =>
        lift (fun s => (joinState (((d.rules p.1.1).map p.1.2).symm s) p.2 : Amb n))) := by
    refine uniformJets_of_sites (fun p : (Σ j, (d.rules j).Mark) × (X ⊕ Y) =>
      fun s => (joinState (((d.rules p.1.1).map p.1.2).symm s) p.2 : Amb n))
      (fun p => ?_) (fun m => ?_)
    · rw [← ambientChart_univ_eq']
      exact hs.maps p.1.1 p.1.2 p.2 _ (Or.inr rfl)
    · obtain ⟨K, hK, hb⟩ := hs.allOrders m
      exact ⟨K, hK, fun p I v r hv => (((hb I v r hv).2 p.1.1 p.1.2).2.2.2 p.2).2⟩
  intro r
  obtain ⟨A, hA⟩ := uniformJets_transport_id (X := X) (Y := Y) (n := n) Unit r
  obtain ⟨B, hB⟩ := h2 r
  refine ⟨max A (max B 0), ?_⟩
  rintro ⟨j, _ | mark⟩ x hx
  · exact (hA () x hx).mono (le_max_left _ _)
  · refine JetAt.mono ?_ (le_max_right A (max B 0))
    exact jetAt_pi (le_max_right B 0) fun z =>
      (hB (⟨j, mark⟩, z) x hx).mono (le_max_left _ _)

omit [Fintype J] [LinearOrder J] [NeZero R] in
theorem uniformJets_back (hs : RuleSmooth d C P) (N : ℕ) :
    UniformJets (fun _ => unitPoints X Y n)
      (fun l : {l : List (Attempt d.rules) // l.length ≤ N} => transport (back d l.1)) := fun r => by
  obtain ⟨A, hA⟩ := uniformJets_attempt d hs r
  obtain ⟨I, hI⟩ := uniformJets_transport_id (X := X) (Y := Y) (n := n) Unit r
  have key : ∀ N : ℕ, ∃ B : ℝ, ∀ l : List (Attempt d.rules), l.length ≤ N →
      ∀ x ∈ unitPoints X Y n, JetAt r (transport (back d l)) x B := by
    intro N
    induction N with
    | zero =>
      refine ⟨I, fun l hl x hx => ?_⟩
      obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl)
      exact hI () x hx
    | succ N ih =>
      obtain ⟨B, hB⟩ := ih
      refine ⟨max I (r.factorial * B * (max 1 A) ^ r), fun l hl x hx => ?_⟩
      cases l with
      | nil => exact (hI () x hx).mono (le_max_left _ _)
      | cons a l =>
        have hc := (hA a x hx).comp
          (hB l (Nat.le_of_succ_le_succ hl) _ (mapsTo_transport _ hx))
        refine (hc.congr ?_).mono (le_max_right _ _)
        filter_upwards [isOpen_nonzero.mem_nhds (unitPoints_subset hx)] with v hv
        rw [Function.comp_apply, transport_of_mem _ hv, transport_of_mem _ hv, transport_amb]
        rfl
  obtain ⟨B, hB⟩ := key N
  exact ⟨B, fun l x hx => hB l.1 l.2 x hx⟩

/-- A scalar factor read after the inverse maps of at most one budget of attempts. -/
abbrev Term : Type := Prim d × {l : List (Attempt d.rules) // l.length ≤ d.budget}

noncomputable def termValue (t : Term d) (r : State X Y n) : ℝ := prim d t.1 (back d t.2.1 r)

theorem uniformJets_term (h : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P) :
    UniformJets (fun _ => unitPoints X Y n) (fun t : Term d => lift (termValue d t)) := by
  have h1 := (uniformJets_prim d h hs).reindex (fun t : Term d => t.1)
  have h2 := (uniformJets_back d hs d.budget).reindex (fun t : Term d => t.2)
  refine (h1.comp h2 fun t => mapsTo_transport _).congr fun t x hx => ?_
  filter_upwards [isOpen_nonzero.mem_nhds (unitPoints_subset hx)] with v hv
  exact lift_comp (prim d t.1) (back d t.2.1) hv

/-- The inverse attempts which precede the factor at position `k`. -/
def suffix (g : d.Word) (k : ℕ) : {l : List (Attempt d.rules) // l.length ≤ d.budget} :=
  ⟨(g.attempts.drop k).reverse, by
    have hb := g.1.2.1.isLt
    simp only [List.length_reverse, List.length_drop, Word.attempts, List.length_ofFn]
    omega⟩

def noAttempt : {l : List (Attempt d.rules) // l.length ≤ d.budget} := ⟨[], Nat.zero_le _⟩

def jacTerm (g : d.Word) (i : Fin g.1.2.1.val) : Term d :=
  match (g.attempt i).2 with
  | none => (Sum.inl (), noAttempt d)
  | some mark =>
    (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨(g.attempt i).1, mark⟩))), suffix d g (i.val + 1))

open Classical in
noncomputable def densTerm (g : d.Word) (i : Fin g.1.2.1.val) : Term d :=
  if d.last g i then (Sum.inl (), noAttempt d) else
  match (g.attempt i).2 with
  | none => (Sum.inr (Sum.inr (Sum.inl (g.attempt i).1)), suffix d g i.val)
  | some mark =>
    (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(g.attempt i).1, mark⟩))), suffix d g i.val)

def cutTerm (g : d.Word) (z : X ⊕ Y) : Term d := (Sum.inr (Sum.inl z), suffix d g 0)

/-- The factors of one local weight. -/
noncomputable def factors (g : d.Word) : List (Term d) :=
  (List.finRange g.1.2.1.val).map (jacTerm d g) ++
    (List.finRange g.1.2.1.val).map (densTerm d g) ++
    (d.cutoffsFor g).toList.map (cutTerm d g)

omit [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
theorem length_factors (g : d.Word) :
    (factors d g).length ≤ 2 * d.budget + Fintype.card (X ⊕ Y) := by
  have hb := g.1.2.1.isLt
  have hc := Finset.card_le_univ (d.cutoffsFor g)
  simp only [factors, List.length_append, List.length_map, List.length_finRange,
    Finset.length_toList]
  omega

omit [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
theorem localWeight_eq (g : d.Word) (r : State X Y n) :
    d.localWeight g r = ((factors d g).map fun t => termValue d t r).prod := by
  classical
  have hj : d.jacobian g r =
      (((List.finRange g.1.2.1.val).map (jacTerm d g)).map fun t => termValue d t r).prod := by
    rw [List.map_map, StepData.jacobian, Fin.prod_univ_def]
    refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
    simp only [Function.comp_apply, jacTerm]
    cases (g.attempt i).2 <;> rfl
  have hd : (∏ i : Fin g.1.2.1.val, if d.last g i then 1 else d.attemptDensity g r i) =
      (((List.finRange g.1.2.1.val).map (densTerm d g)).map fun t => termValue d t r).prod := by
    rw [List.map_map, Fin.prod_univ_def]
    refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
    simp only [Function.comp_apply, densTerm, StepData.attemptDensity]
    by_cases hl : d.last g i
    · simp only [ite_eq_left hl]
      rfl
    · simp only [ite_eq_right hl]
      cases (g.attempt i).2 <;> rfl
  have hc : (∏ z ∈ d.cutoffsFor g, d.cutoff z (g.undo r)) =
      (((d.cutoffsFor g).toList.map (cutTerm d g)).map fun t => termValue d t r).prod := by
    rw [List.map_map]
    exact (Finset.prod_map_toList _ _).symm
  rw [factors, List.map_append, List.map_append, List.prod_append, List.prod_append, ← hj, ← hd,
    ← hc]
  unfold StepData.localWeight
  congr

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem length_memberList (γ : d.Collection) : (memberList γ).length ≤ Fintype.card J := by
  refine (List.length_filterMap_le _ _).trans ?_
  rw [Finset.length_sort]
  exact Finset.card_le_univ _

omit [DecidableEq X] [DecidableEq Y] [LinearOrder J] in
theorem length_flatMap_le {α β : Type*} (f : α → List β) (M : ℕ) (hf : ∀ a, (f a).length ≤ M)
    (l : List α) : (l.flatMap f).length ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add ih (hf a)

theorem uniformJets_weights (h : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P) :
    UniformJets (fun _ => unitPoints X Y n)
      (fun γ : d.Collection =>
        lift (fun r => ((memberList γ).map fun g => d.localWeight g r).prod)) := by
  have hlen (γ : d.Collection) : ((memberList γ).flatMap (factors d)).length ≤
      Fintype.card J * (2 * d.budget + Fintype.card (X ⊕ Y)) :=
    (length_flatMap_le _ _ (length_factors d) _).trans
      (Nat.mul_le_mul_right _ (length_memberList d γ))
  refine ((uniformJets_term d h hs).list_prod _ _ hlen).congr fun γ x hx => ?_
  filter_upwards [isOpen_nonzero.mem_nhds (unitPoints_subset hx)] with v hv
  have hprod (l : List d.Word) (r : State X Y n) :
      (l.map fun g => d.localWeight g r).prod =
        ((l.flatMap (factors d)).map fun t => termValue d t r).prod := by
    induction l with
    | nil => rfl
    | cons g l ih =>
      rw [List.map_cons, List.prod_cons, List.flatMap_cons, List.map_append, List.prod_append,
        ih, localWeight_eq d]
  rw [lift_of_mem _ hv, hprod]
  exact congrArg List.prod (List.map_congr_left fun t _ => (lift_of_mem _ hv).symm)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem undo_eq_back (l : List d.Word) (r : State X Y n) :
    l.foldl (fun z g => g.undo z) r = back d (l.flatMap fun g => g.attempts.reverse) r := by
  induction l generalizing r with
  | nil => rfl
  | cons g l ih =>
    rw [List.foldl_cons, ih, List.flatMap_cons]
    simp only [back, List.foldl_append]
    rfl

omit [NeZero R] in
theorem uniformJets_undo (hs : RuleSmooth d C P) :
    UniformJets (fun _ => unitPoints X Y n)
      (fun γ : d.Collection => transport (Collection.undo γ)) := by
  have hlen (γ : d.Collection) :
      ((memberList γ).flatMap fun g => g.attempts.reverse).length ≤
        Fintype.card J * d.budget := by
    refine (length_flatMap_le _ d.budget (fun g => ?_) _).trans
      (Nat.mul_le_mul_right _ (length_memberList d γ))
    have hb := g.1.2.1.isLt
    simp only [List.length_reverse, Word.attempts, List.length_ofFn]
    omega
  refine ((uniformJets_back d hs (Fintype.card J * d.budget)).reindex
    (fun γ : d.Collection => ⟨_, hlen γ⟩)).congr fun γ x _ => ?_
  have he : Collection.undo γ = back d ((memberList γ).flatMap fun g => g.attempts.reverse) :=
    funext fun r => undo_eq_back d (memberList γ) r
  rw [he]

omit [DecidableEq X] [DecidableEq Y] in
theorem localWeight_nonneg (h : RuleProperties d C P c₀ cPath) (g : d.Word) (r : State X Y n) :
    0 ≤ d.localWeight g r := by
  classical
  rw [localWeight_eq d]
  refine List.prod_nonneg fun a ha => ?_
  obtain ⟨t, -, rfl⟩ := List.mem_map.mp ha
  unfold termValue
  rcases t.1 with _ | z | j | p | p
  · exact zero_le_one
  · exact ((h.cutoff z).2.2 _).1
  · exact ((h.normalized j).2.2.2.2.2.2.2.1 _).1
  · exact (h.normalized p.1).2.2.2.2.2.2.2.2.1 _
  · exact abs_nonneg _

end SigmaModel.HistoryPartitionSmooth

end
