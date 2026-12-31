module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.List.Sort
public import Mathlib.Logic.Relation
public import Mathlib.Order.Fin.Basic

/-!
# A linear extension with small connected enclosures of its prefixes

The graph step of l.hist.prefix (P2:L1931–1937). On a finite set `V` of positions that is connected
for a symmetric relation `adj`, direct each edge forward in time. There is a listing of `V` which
respects the directed edges and whose first `t` entries lie in a connected subset of `V` with at
most `2 t` elements.

The listing is the paper's depth first search: a call at a vertex calls its predecessors in
decreasing height and then lists the vertex.
-/

public section

noncomputable section

namespace SigmaModel.HistPrefixOrder

variable {N : ℕ} (V : Finset (Fin N)) (adj : Fin N → Fin N → Prop) [DecidableRel adj]

/-- Immediate predecessors in the forward directed graph. -/
def preds (v : Fin N) : Finset (Fin N) := V.filter fun u => u < v ∧ adj u v

/-- The number of vertices on a longest directed path ending at `v`. -/
def height (v : Fin N) : ℕ :=
  (preds V adj v).attach.sup (fun u => height u.1) + 1
termination_by v.val
decreasing_by exact (Finset.mem_filter.mp u.2).2.1

/-- The predecessors in decreasing height. -/
def children (v : Fin N) : List (Fin N) :=
  (preds V adj v).toList.mergeSort fun a b => decide (height V adj b ≤ height V adj a)

/-- The call at `v`: extend the listed vertices `M` by the unlisted ancestors of `v` and `v`. -/
def visit (v : Fin N) (M : List (Fin N)) : List (Fin N) :=
  if v ∈ M then M else
    (children V adj v).attach.foldl (fun L u => visit u.1 L) M ++ [v]
termination_by v.val
decreasing_by
  have h := u.2
  unfold children at h
  rw [List.mem_mergeSort, Finset.mem_toList] at h
  exact (Finset.mem_filter.mp h).2.1

/-- Connection inside `S`. -/
def Conn (S : Finset (Fin N)) (x y : Fin N) : Prop :=
  Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ adj a b) x y

/-- A duplicate free list of vertices closed under predecessors and respecting the edges. -/
structure Listed (L : List (Fin N)) : Prop where
  nodup : L.Nodup
  subset : ∀ x ∈ L, x ∈ V
  topo : ∀ k ∈ L, ∀ i ∈ preds V adj k, i ∈ L ∧ L.idxOf i < L.idxOf k

variable {V adj}

theorem mem_children {u v : Fin N} : u ∈ children V adj v ↔ u ∈ preds V adj v := by
  rw [children, List.mem_mergeSort, Finset.mem_toList]

theorem visit_eq (v : Fin N) (M : List (Fin N)) :
    visit V adj v M = if v ∈ M then M else
      (children V adj v).foldl (fun L u => visit V adj u L) M ++ [v] := by
  rw [visit, List.foldl_attach (f := fun L u => visit V adj u L)]

theorem height_eq (v : Fin N) :
    height V adj v = (preds V adj v).sup (height V adj) + 1 := by
  rw [height, Finset.sup_attach]

theorem height_lt {u v : Fin N} (h : u ∈ preds V adj v) : height V adj u < height V adj v := by
  rw [height_eq (v := v)]
  exact Nat.lt_succ_of_le (Finset.le_sup h)

omit [DecidableRel adj] in
theorem Conn.mono {S T : Finset (Fin N)} (h : S ⊆ T) {x y : Fin N} (c : Conn adj S x y) :
    Conn adj T x y :=
  Relation.ReflTransGen.mono (fun _ _ hab => ⟨h hab.1, h hab.2.1, hab.2.2⟩) _ _ c

omit [DecidableRel adj] in
theorem Conn.symm (hs : ∀ a b, adj a b → adj b a) {S : Finset (Fin N)} {x y : Fin N}
    (c : Conn adj S x y) : Conn adj S y x := by
  have : Std.Symm (fun a b => a ∈ S ∧ b ∈ S ∧ adj a b) :=
    ⟨fun a b h => ⟨h.2.1, h.1, hs a b h.2.2⟩⟩
  exact Std.Symm.symm (r := Relation.ReflTransGen _) _ _ c

theorem Listed.nil : Listed V adj [] :=
  ⟨List.nodup_nil, by simp, by simp⟩

theorem Listed.snoc {M : List (Fin N)} (h : Listed V adj M) {v : Fin N} (hv : v ∈ V)
    (hn : v ∉ M) (hp : ∀ i ∈ preds V adj v, i ∈ M) : Listed V adj (M ++ [v]) := by
  refine ⟨?_, ?_, ?_⟩
  · exact List.nodup_append.mpr ⟨h.nodup, List.nodup_singleton v, fun a ha b hb hab =>
      hn (List.mem_singleton.mp hb ▸ hab ▸ ha)⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h.subset x hx
    · exact List.mem_singleton.mp hx ▸ hv
  · intro k hk i hi
    rcases List.mem_append.mp hk with hk | hk
    · obtain ⟨hi1, hi2⟩ := h.topo k hk i hi
      refine ⟨List.mem_append_left _ hi1, ?_⟩
      rwa [List.idxOf_append_of_mem hi1, List.idxOf_append_of_mem hk]
    · rw [List.mem_singleton.mp hk] at hi ⊢
      have hi1 := hp i hi
      refine ⟨List.mem_append_left _ hi1, ?_⟩
      rw [List.idxOf_append_of_mem hi1, List.idxOf_append_of_notMem hn]
      exact Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem hi1) (Nat.le_add_right _ _)

theorem Listed.height_le {L : List (Fin N)} (h : Listed V adj L) (v : Fin N) (hv : v ∈ L) :
    height V adj v ≤ L.idxOf v + 1 := by
  induction v using WellFoundedLT.induction with
  | _ v ih =>
    rw [height_eq]
    refine Nat.succ_le_succ (Finset.sup_le fun u hu => ?_)
    obtain ⟨hu1, hu2⟩ := h.topo v hv u hu
    exact (ih u (Finset.mem_filter.mp hu).2.1 hu1).trans hu2

theorem Listed.height_le_length {L : List (Fin N)} (h : Listed V adj L) {v : Fin N}
    (hv : v ∈ L) : height V adj v ≤ L.length :=
  (h.height_le v hv).trans (List.idxOf_lt_length_of_mem hv)

/-- The first `s` new entries together with `E` are connected to the root `v`. -/
private def Chain (V : Finset (Fin N)) (adj : Fin N → Fin N → Prop) (K : List (Fin N))
    (v : Fin N) (s : ℕ) (E : Finset (Fin N)) : Prop :=
  E ⊆ V ∧ (v ∈ K.take s ∨ v ∈ E) ∧
    ∀ x, x ∈ K.take s ∨ x ∈ E → Conn adj ((K.take s).toFinset ∪ E) x v

private def VisitSpec (V : Finset (Fin N)) (adj : Fin N → Fin N → Prop) [DecidableRel adj]
    (v : Fin N) : Prop :=
  ∀ M, Listed V adj M → ∃ K, visit V adj v M = M ++ K ∧ Listed V adj (M ++ K) ∧
    (∀ x ∈ K, x ≤ v) ∧ v ∈ M ++ K ∧
    ∀ s, 1 ≤ s → s ≤ K.length → ∃ E, E.card + 1 ≤ height V adj v ∧
      Chain V adj K v s E ∧ (s = K.length → E = ∅)

private theorem fold_spec {v : Fin N} (hv : v ∈ V)
    (ih : ∀ u < v, u ∈ V → VisitSpec V adj u) (us : List (Fin N))
    (hus : ∀ u ∈ us, u ∈ preds V adj v) (M : List (Fin N)) (hM : Listed V adj M) :
    ∃ K, us.foldl (fun L u => visit V adj u L) M = M ++ K ∧ Listed V adj (M ++ K) ∧
      (∀ x ∈ K, x < v) ∧ (∀ u ∈ us, u ∈ M ++ K) ∧
      ∀ s, 1 ≤ s → s ≤ K.length → ∃ E, E.card + 1 ≤ height V adj v ∧
        v ∈ E ∧ Chain V adj K v s E ∧ (s = K.length → E = {v}) := by
  induction us using List.reverseRecOn with
  | nil =>
    refine ⟨[], by simp, by simpa using hM, by simp, by simp, fun s h1 h2 => ?_⟩
    simp only [List.length_nil] at h2
    omega
  | append_singleton us u IH =>
    have hu : u ∈ preds V adj v := hus u (by simp)
    obtain ⟨huV, huv, huadj⟩ := Finset.mem_filter.mp hu
    obtain ⟨K0, e0, l0, lt0, mem0, p0⟩ := IH (fun w hw => hus w (List.mem_append_left _ hw))
    obtain ⟨K1, e1, l1, le1, mem1, p1⟩ := ih u huv huV (M ++ K0) l0
    rw [List.append_assoc] at e1 l1 mem1
    refine ⟨K0 ++ K1, by rw [List.foldl_append, e0]; exact e1, l1, ?_, ?_, fun s h1 h2 => ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact lt0 x hx
      · exact lt_of_le_of_lt (le1 x hx) huv
    · intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · have := mem0 w hw
        rw [← List.append_assoc]
        exact List.mem_append_left _ this
      · exact List.mem_singleton.mp hw ▸ mem1
    rw [List.length_append] at h2 ⊢
    by_cases hs : s ≤ K0.length
    · obtain ⟨E, hE, hvE, hc, hfull⟩ := p0 s h1 hs
      have ht : (K0 ++ K1).take s = K0.take s := List.take_append_of_le_length hs
      refine ⟨E, hE, hvE, ?_, fun h => hfull (by omega)⟩
      unfold Chain at hc ⊢
      rwa [ht]
    · have ht : (K0 ++ K1).take s = K0 ++ K1.take (s - K0.length) := by
        rw [List.take_append, List.take_of_length_le (by omega)]
      obtain ⟨E1, hE1, ⟨sub1, root1, con1⟩, full1⟩ :=
        p1 (s - K0.length) (by omega) (by omega)
      have hcard : (insert v E1).card + 1 ≤ height V adj v := by
        have := height_lt hu
        have := Finset.card_insert_le v E1
        omega
      set S := (K0 ++ K1.take (s - K0.length)).toFinset ∪ insert v E1 with hS
      have hsub : (K1.take (s - K0.length)).toFinset ∪ E1 ⊆ S := by
        intro x hx
        simp only [hS, Finset.mem_union, List.mem_toFinset, List.mem_append,
          Finset.mem_insert] at hx ⊢
        tauto
      have huS : u ∈ S := by
        refine hsub ?_
        simpa only [Finset.mem_union, List.mem_toFinset] using root1
      have hvS : v ∈ S := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      have hstep : Conn adj S u v := Relation.ReflTransGen.single ⟨huS, hvS, huadj⟩
      refine ⟨insert v E1, hcard, Finset.mem_insert_self _ _, ?_, fun h => ?_⟩
      · unfold Chain
        rw [ht]
        refine ⟨Finset.insert_subset hv sub1, Or.inr (Finset.mem_insert_self _ _), ?_⟩
        intro x hx
        have key : x ∈ K0 ∨ (x ∈ K1.take (s - K0.length) ∨ x ∈ E1) ∨ x = v := by
          simp only [List.mem_append, Finset.mem_insert] at hx
          tauto
        rcases key with hx | hx | rfl
        · have hpos : 1 ≤ K0.length := List.length_pos_of_mem hx
          obtain ⟨E, -, -, ⟨-, -, con0⟩, hfull⟩ := p0 K0.length hpos le_rfl
          rw [hfull rfl, List.take_length] at con0
          refine (con0 x (Or.inl hx)).mono ?_
          intro y hy
          simp only [Finset.mem_union, List.mem_toFinset, List.mem_append,
            Finset.mem_insert, Finset.mem_singleton] at hy ⊢
          tauto
        · exact ((con1 x hx).mono hsub).trans hstep
        · exact Relation.ReflTransGen.refl
      · rw [full1 (by omega)]
        rfl

private theorem visit_spec (v : Fin N) (hv : v ∈ V) : VisitSpec V adj v := by
  induction v using WellFoundedLT.induction with
  | _ v ih =>
    intro M hM
    by_cases hvM : v ∈ M
    · refine ⟨[], by rw [visit_eq, ite_eq_left hvM, List.append_nil], by simpa using hM, by simp,
        by simpa using hvM, fun s h1 h2 => ?_⟩
      simp only [List.length_nil] at h2
      omega
    obtain ⟨K, e, l, lt, mem, p⟩ :=
      fold_spec hv ih (children V adj v) (fun u hu => mem_children.mp hu) M hM
    have hvMK : v ∉ M ++ K := fun h => by
      rcases List.mem_append.mp h with h | h
      · exact hvM h
      · exact lt_irrefl v (lt v h)
    have hl := l.snoc hv hvMK fun i hi => mem i (mem_children.mpr hi)
    rw [List.append_assoc] at hl
    refine ⟨K ++ [v], by rw [visit_eq, ite_eq_right hvM, e, List.append_assoc], hl, ?_, by simp,
      fun s h1 h2 => ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact (lt x hx).le
      · exact (List.mem_singleton.mp hx).le
    rw [List.length_append, List.length_singleton] at h2 ⊢
    by_cases hs : s ≤ K.length
    · obtain ⟨E, hE, -, hc, -⟩ := p s h1 hs
      have ht : (K ++ [v]).take s = K.take s := List.take_append_of_le_length hs
      refine ⟨E, hE, ?_, fun h => by omega⟩
      unfold Chain at hc ⊢
      rwa [ht]
    · have ht : (K ++ [v]).take s = K ++ [v] :=
        List.take_of_length_le (by rw [List.length_append, List.length_singleton]; omega)
      refine ⟨∅, by rw [height_eq]; simp, ?_, fun _ => rfl⟩
      unfold Chain
      rw [ht, Finset.union_empty]
      refine ⟨Finset.empty_subset _, Or.inl (by simp), fun x hx => ?_⟩
      simp only [List.mem_append, List.mem_singleton, Finset.notMem_empty, or_false] at hx
      rcases hx with hx | rfl
      · have hpos : 1 ≤ K.length := List.length_pos_of_mem hx
        obtain ⟨E, -, -, ⟨-, -, con0⟩, hfull⟩ := p K.length hpos le_rfl
        rw [hfull rfl, List.take_length] at con0
        refine (con0 x (Or.inl hx)).mono ?_
        intro y hy
        simpa only [Finset.mem_union, List.mem_toFinset, Finset.mem_singleton,
          List.mem_append, List.mem_singleton] using hy
      · exact Relation.ReflTransGen.refl

/-- The first `t` entries of `L` lie in a connected subset of `V` of size at most `2 t`. -/
private def Enclosed (V : Finset (Fin N)) (adj : Fin N → Fin N → Prop) (L : List (Fin N))
    (t : ℕ) : Prop :=
  ∃ A : Finset (Fin N), A.card ≤ 2 * t ∧ A ⊆ V ∧ (∀ i ∈ L.take t, i ∈ A) ∧
    ∀ i ∈ A, ∀ k ∈ A, Conn adj A i k

omit [DecidableRel adj] in
private theorem enclosed_of_root (hs : ∀ a b, adj a b → adj b a) {L : List (Fin N)} {t : ℕ}
    (A : Finset (Fin N)) (hc : A.card ≤ 2 * t) (hA : A ⊆ V) (ht : ∀ i ∈ L.take t, i ∈ A)
    (w : Fin N) (hw : ∀ x ∈ A, Conn adj A x w) : Enclosed V adj L t :=
  ⟨A, hc, hA, ht, fun i hi k hk => (hw i hi).trans ((hw k hk).symm hs)⟩

private theorem enclosed_visit_nil (hs : ∀ a b, adj a b → adj b a) (v : Fin N) (hv : v ∈ V)
    (t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ (visit V adj v []).length) :
    Enclosed V adj (visit V adj v []) t := by
  induction v using WellFoundedLT.induction with
  | _ v ih =>
    have he : visit V adj v [] =
        (children V adj v).foldl (fun L u => visit V adj u L) [] ++ [v] := by
      rw [visit_eq, ite_eq_right List.not_mem_nil]
    cases hch : children V adj v with
    | nil =>
      rw [hch, List.foldl_nil, List.nil_append] at he
      rw [he] at h2 ⊢
      rw [List.length_singleton] at h2
      refine enclosed_of_root hs {v} (by rw [Finset.card_singleton]; omega)
        (Finset.singleton_subset_iff.mpr hv) (fun i hi => ?_) v (fun x hx => ?_)
      · exact Finset.mem_singleton.mpr (List.mem_singleton.mp (List.mem_of_mem_take hi))
      · rw [Finset.mem_singleton.mp hx]
        exact Relation.ReflTransGen.refl
    | cons u rest =>
      have hmem : ∀ w ∈ u :: rest, w ∈ preds V adj v := fun w hw =>
        mem_children.mp (hch ▸ hw)
      have hu := hmem u List.mem_cons_self
      obtain ⟨huV, huv, -⟩ := Finset.mem_filter.mp hu
      obtain ⟨K1, e1, l1, -, mem1, -⟩ := visit_spec (adj := adj) u huV [] Listed.nil
      rw [List.nil_append] at e1 l1 mem1
      obtain ⟨K2, e2, -⟩ := fold_spec hv (fun w _ hw => visit_spec w hw) rest
        (fun w hw => hmem w (List.mem_cons_of_mem _ hw)) K1 l1
      have he' : visit V adj v [] = K1 ++ (K2 ++ [v]) := by
        rw [he, hch, List.foldl_cons, e1, e2, List.append_assoc]
      by_cases ht : t ≤ K1.length
      · have htake : (visit V adj v []).take t = (visit V adj u []).take t := by
          rw [he', e1, List.take_append_of_le_length ht]
        obtain ⟨A, a, b, c, d⟩ := ih u huv huV (by rwa [e1])
        exact ⟨A, a, b, htake ▸ c, d⟩
      -- the first child has maximal height
      have hmax : ∀ w ∈ preds V adj v, height V adj w ≤ height V adj u := by
        intro w hw
        have hpair : (children V adj v).Pairwise
            (fun a b => decide (height V adj b ≤ height V adj a) = true) := by
          refine List.pairwise_mergeSort (fun a b c h h' => ?_) (fun a b => ?_) _
          · exact decide_eq_true ((of_decide_eq_true h').trans (of_decide_eq_true h))
          · simpa using Nat.le_total (height V adj b) (height V adj a)
        rw [hch, List.pairwise_cons] at hpair
        have hw' : w ∈ u :: rest := hch ▸ mem_children.mpr hw
        rcases List.mem_cons.mp hw' with rfl | hw'
        · exact le_rfl
        · exact of_decide_eq_true (hpair.1 w hw')
      have hhv : height V adj v ≤ height V adj u + 1 := by
        rw [height_eq]
        exact Nat.succ_le_succ (Finset.sup_le hmax)
      have hhu := l1.height_le_length mem1
      obtain ⟨K, e, -, -, -, p⟩ := visit_spec (adj := adj) v hv [] Listed.nil
      rw [List.nil_append] at e
      obtain ⟨E, hE, ⟨sub, root, con⟩, -⟩ := p t h1 (e ▸ h2)
      rw [e]
      refine enclosed_of_root hs ((K.take t).toFinset ∪ E) ?_ ?_
        (fun i hi => Finset.mem_union_left _ (List.mem_toFinset.mpr hi)) v
        (fun x hx => con x (by simpa only [Finset.mem_union, List.mem_toFinset] using hx))
      · have := Finset.card_union_le (K.take t).toFinset E
        have := List.toFinset_card_le (K.take t)
        have := List.length_take_le t K
        omega
      · refine Finset.union_subset (fun x hx => ?_) sub
        obtain ⟨K', e', l', -⟩ := visit_spec (adj := adj) v hv [] Listed.nil
        rw [List.nil_append] at e' l'
        exact l'.subset x (e'.symm.trans e ▸ List.mem_of_mem_take (List.mem_toFinset.mp hx))

private structure Stage (V : Finset (Fin N)) (adj : Fin N → Fin N → Prop) [DecidableRel adj]
    (M : List (Fin N)) : Prop where
  listed : Listed V adj M
  nonempty : M ≠ []
  connected : ∀ x ∈ M, ∀ y ∈ M, Conn adj M.toFinset x y
  tall : ∀ v ∈ V, height V adj v ≤ M.length
  enclosed : ∀ t, 1 ≤ t → t ≤ M.length → Enclosed V adj M t

omit [DecidableRel adj] in
private theorem exists_boundary {M : List (Fin N)} {x y : Fin N} (c : Conn adj V x y)
    (hx : x ∈ M) (hy : y ∉ M) : ∃ u ∈ M, ∃ w ∈ V, w ∉ M ∧ adj u w := by
  induction c with
  | refl => exact absurd hx hy
  | @tail b c _ hbc ih =>
    by_cases hb : b ∈ M
    · exact ⟨b, hb, c, hbc.2.1, hy, hbc.2.2⟩
    · exact ih hb

private theorem Stage.next (hs : ∀ a b, adj a b → adj b a) {M : List (Fin N)}
    (h : Stage V adj M) {u w : Fin N} (hu : u ∈ M) (hw : w ∈ V) (hwM : w ∉ M)
    (ha : adj u w) : ∃ M', Stage V adj M' ∧ M.length < M'.length := by
  obtain ⟨K, -, l, -, mem, p⟩ := visit_spec (adj := adj) w hw M h.listed
  have hwK : w ∈ K := (List.mem_append.mp mem).resolve_left hwM
  have hK : 1 ≤ K.length := List.length_pos_of_mem hwK
  have hlen : (M ++ K).length = M.length + K.length := List.length_append
  have hMsub : ∀ S : Finset (Fin N), M.toFinset ⊆ S → ∀ x ∈ M, Conn adj S x u :=
    fun S hS x hx => (h.connected x hx u hu).mono hS
  refine ⟨M ++ K, ⟨l, ?_, ?_, ?_, fun t h1 h2 => ?_⟩, by omega⟩
  · exact fun hc => h.nonempty (List.append_eq_nil_iff.mp hc).1
  · have root : ∀ x ∈ M ++ K, Conn adj (M ++ K).toFinset x u := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hMsub _ (fun y hy => by
          rw [List.mem_toFinset] at hy ⊢
          exact List.mem_append_left _ hy) x hx
      obtain ⟨E, -, ⟨-, -, con⟩, full⟩ := p K.length hK le_rfl
      rw [full rfl, Finset.union_empty, List.take_length] at con
      have c1 : Conn adj (M ++ K).toFinset x w := (con x (Or.inl hx)).mono fun y hy => by
        rw [List.mem_toFinset] at hy ⊢
        exact List.mem_append_right _ hy
      exact c1.trans (Relation.ReflTransGen.single
        ⟨List.mem_toFinset.mpr mem, List.mem_toFinset.mpr (List.mem_append_left _ hu),
          hs _ _ ha⟩)
    exact fun x hx y hy => (root x hx).trans ((root y hy).symm hs)
  · exact fun v hv => (h.tall v hv).trans (by omega)
  by_cases ht : t ≤ M.length
  · have htake : (M ++ K).take t = M.take t := List.take_append_of_le_length ht
    obtain ⟨A, a, b, c, d⟩ := h.enclosed t h1 ht
    exact ⟨A, a, b, htake ▸ c, d⟩
  have htake : (M ++ K).take t = M ++ K.take (t - M.length) := by
    rw [List.take_append, List.take_of_length_le (by omega)]
  obtain ⟨E, hE, ⟨sub, root, con⟩, -⟩ := p (t - M.length) (by omega) (by omega)
  set A := M.toFinset ∪ ((K.take (t - M.length)).toFinset ∪ E) with hA
  have hsub : (K.take (t - M.length)).toFinset ∪ E ⊆ A := Finset.subset_union_right
  have huA : u ∈ A := Finset.mem_union_left _ (List.mem_toFinset.mpr hu)
  have hwA : w ∈ A := hsub (by simpa only [Finset.mem_union, List.mem_toFinset] using root)
  refine enclosed_of_root hs A ?_ ?_ (fun i hi => ?_) u (fun x hx => ?_)
  · have htall := h.tall w hw
    have := Finset.card_union_le M.toFinset ((K.take (t - M.length)).toFinset ∪ E)
    have := Finset.card_union_le (K.take (t - M.length)).toFinset E
    have := List.toFinset_card_le M
    have := List.toFinset_card_le (K.take (t - M.length))
    have := List.length_take_le (t - M.length) K
    rw [← hA] at *
    omega
  · refine Finset.union_subset (fun x hx => h.listed.subset x (List.mem_toFinset.mp hx))
      (Finset.union_subset (fun x hx => l.subset x ?_) sub)
    exact List.mem_append_right _ (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  · rw [htake] at hi
    rcases List.mem_append.mp hi with hi | hi
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr hi)
    · exact hsub (Finset.mem_union_left _ (List.mem_toFinset.mpr hi))
  · rw [hA, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact hMsub A Finset.subset_union_left x (List.mem_toFinset.mp hx)
    refine ((con x ?_).mono hsub).trans (Relation.ReflTransGen.single ⟨hwA, huA, hs _ _ ha⟩)
    simpa only [Finset.mem_union, List.mem_toFinset] using hx

private theorem Stage.exhaust (hs : ∀ a b, adj a b → adj b a)
    (hc : ∀ x ∈ V, ∀ y ∈ V, Conn adj V x y) (m : ℕ) :
    ∀ M, Stage V adj M → V.card - M.length = m →
      ∃ L, Stage V adj L ∧ ∀ x ∈ V, x ∈ L := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro M h hm
    by_cases hall : ∀ x ∈ V, x ∈ M
    · exact ⟨M, h, hall⟩
    push Not at hall
    obtain ⟨y, hy, hyM⟩ := hall
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h.nonempty
    obtain ⟨u, hu, w, hw, hwM, ha⟩ :=
      exists_boundary (hc x (h.listed.subset x hx) y hy) hx hyM
    obtain ⟨M', h', hlt⟩ := h.next hs hu hw hwM ha
    have hle : M'.length ≤ V.card := by
      rw [← List.toFinset_card_of_nodup h'.listed.nodup]
      exact Finset.card_le_card fun z hz => h'.listed.subset z (List.mem_toFinset.mp hz)
    exact ih (V.card - M'.length) (by omega) M' h' rfl

/-- A connected forward directed graph on positions has a listing which respects the edges and
whose prefixes of length `t` have connected enclosures of size at most `2 t`. -/
theorem exists_enclosing_order (V : Finset (Fin N)) (adj : Fin N → Fin N → Prop)
    (hs : ∀ a b, adj a b → adj b a)
    (hc : ∀ x ∈ V, ∀ y ∈ V, Relation.ReflTransGen
      (fun a b => a ∈ V ∧ b ∈ V ∧ adj a b) x y) :
    ∃ L : List (Fin N), L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ V) ∧
      (∀ i k, k ∈ L → i ∈ V → i < k → adj i k → i ∈ L ∧ L.idxOf i < L.idxOf k) ∧
      ∀ t, 1 ≤ t → t ≤ L.length →
        ∃ A : Finset (Fin N), A.card ≤ 2 * t ∧ (∀ i ∈ A, i ∈ L) ∧ (∀ i ∈ L.take t, i ∈ A) ∧
          ∀ i ∈ A, ∀ k ∈ A, Relation.ReflTransGen
            (fun a b => a ∈ A ∧ b ∈ A ∧ adj a b) i k := by
  classical
  rcases V.eq_empty_or_nonempty with rfl | hne
  · refine ⟨[], List.nodup_nil, by simp, by simp, fun t h1 h2 => ?_⟩
    simp only [List.length_nil] at h2
    omega
  obtain ⟨v, hv, hmax⟩ := V.exists_max_image (height V adj) hne
  obtain ⟨K, e, l, -, mem, p⟩ := visit_spec (adj := adj) v hv [] Listed.nil
  rw [List.nil_append] at e l mem
  have hK : 1 ≤ K.length := List.length_pos_of_mem mem
  have h0 : Stage V adj K := by
    refine ⟨l, List.ne_nil_of_mem mem, ?_, fun w hw => ?_, fun t h1 h2 => ?_⟩
    · obtain ⟨E, -, ⟨-, -, con⟩, full⟩ := p K.length hK le_rfl
      rw [full rfl, Finset.union_empty, List.take_length] at con
      exact fun x hx y hy => (con x (Or.inl hx)).trans ((con y (Or.inl hy)).symm hs)
    · exact (hmax w hw).trans (l.height_le_length mem)
    · have := enclosed_visit_nil hs v hv t h1 (e ▸ h2)
      rwa [e] at this
  obtain ⟨L, hL, hall⟩ := Stage.exhaust hs hc _ K h0 rfl
  refine ⟨L, hL.listed.nodup, fun x => ⟨hL.listed.subset x, hall x⟩, ?_, fun t h1 h2 => ?_⟩
  · intro i k hk hi hik ha
    exact hL.listed.topo k hk i (Finset.mem_filter.mpr ⟨hi, hik, ha⟩)
  · obtain ⟨A, a, b, c, d⟩ := hL.enclosed t h1 h2
    exact ⟨A, a, fun i hi => hall i (b hi), c, d⟩

end SigmaModel.HistPrefixOrder
