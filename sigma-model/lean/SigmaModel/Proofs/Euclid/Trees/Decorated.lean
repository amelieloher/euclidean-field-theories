module

public import SigmaModel.Proofs.Euclid.Trees.Nodes

/-!
# Decorated trees of the partition expansion
P2:L2627–2633. Expansion choices and their sets of vertex records have the same
weights, and the records determine all choices.
-/

@[expose] public section

namespace SigmaModel.EuclidTreeExpansion

open Finset

noncomputable section

variable {α ι κ : Type} [DecidableEq α]

abbrev choiceNode {r : ℕ} {J : Finset α} (x : ι) (c : Choice ι (r+1) J) : Node α ι :=
  ⟨J, c.1.1.val, c.1.parts, c.2.2.1, some (x, c.2.1)⟩

theorem choiceNode_valid {r : ℕ} {J : Finset α} (hJ : J.Nonempty)
    (x : ι) (c : Choice ι (r+1) J) : (choiceNode x c).Valid :=
  ⟨hJ, c.1.direct_subset, c.1.2.val.biUnion_parts, c.1.2.val.disjoint,
    fun B hB => ⟨c.1.part_nonempty ⟨B,hB⟩, c.1.part_ssubset ⟨B,hB⟩⟩⟩

/-- Assemble the decorated expansion by joining the root record to its children. -/
def choiceTree : (r : ℕ) → (J : Finset α) → J.Nonempty →
    (x : ι) → Choice ι r J → Tree J (some x)
  | 0, _, _, _, c => nomatch c
  | r+1, _, hJ, x, c =>
    join (C := fun B => choiceTree r B.val (c.1.part_nonempty B) (c.2.2.1 B) (c.2.2.2 B))
      (choiceNode_valid hJ x c)

theorem choiceTree_root {r : ℕ} {J : Finset α} (hJ : J.Nonempty)
    (x : ι) (c : Choice ι (r+1) J) :
    (choiceTree (r+1) J hJ x c).root = choiceNode x c := rfl

def Node.weight (label : α → κ) (d : ℕ) (K : ι → ι → ℝ) (A : List κ → List ι → ℝ)
    (v : Node α ι) : ℝ :=
  (match v.incoming with
   | none => 1
   | some (x,y) => (d : ℝ)^2 * K x y) *
    A (v.direct.toList.map label)
      (v.incoming.toList.map Prod.snd ++ v.children.attach.toList.map v.site)

theorem choiceTree_weight (label : α → κ) (d : ℕ) (K : ι → ι → ℝ)
    (A : List κ → List ι → ℝ) (r : ℕ) (J : Finset α)
    (hJ : J.Nonempty) (x : ι) (c : Choice ι r J) :
    (∏ v ∈ (choiceTree r J hJ x c).nodes, v.weight label d K A) =
      weight label d K A r J x c := by
  induction r generalizing J x with
  | zero => exact Empty.elim c
  | succ r ih =>
    rw [choiceTree]
    change (∏ v ∈ joinedNodes _ _, _) = _
    rw [joined_prod (choiceNode_valid hJ x c)]
    simp_rw [ih]
    rfl

private theorem split_eq {J : Finset α} {s t : Split J}
    (hD : s.1.val = t.1.val) (hP : s.parts = t.parts) : s = t := by
  obtain ⟨D, p⟩ := s
  obtain ⟨E, q⟩ := t
  have he : D = E := Subtype.ext hD
  subst E
  congr 1
  exact Subtype.ext (Finpartition.ext hP)

private theorem node_eq_split {r : ℕ} {J : Finset α} {x : ι}
    {c e : Choice ι (r+1) J} (h : choiceNode x c = choiceNode x e) :
    c.1 = e.1 :=
  split_eq (congrArg Node.direct h) (congrArg Node.children h)

theorem choiceTree_injective (r : ℕ) (J : Finset α) (hJ : J.Nonempty) (x : ι) :
    Function.Injective (fun c : Choice ι r J => (choiceTree r J hJ x c).nodes) := by
  induction r generalizing J x with
  | zero => intro c; exact Empty.elim c
  | succ r ih =>
    intro c e he
    let T := choiceTree (r+1) J hJ x c
    let S := choiceTree (r+1) J hJ x e
    have hr : choiceNode x c = choiceNode x e := by
      change T.root = S.root
      have hnodes : T.nodes = S.nodes := he
      exact S.root_eq (hnodes ▸ T.root_mem) T.root_group
    have hs := node_eq_split hr
    obtain ⟨s, y, sites, sub⟩ := c
    obtain ⟨t, z, loc, other⟩ := e
    change s = t at hs
    subst t
    have hy : y = z := by
      simpa [choiceNode] using congrArg Node.incoming hr
    subst z
    have hl : sites = loc := by
      cases hr
      rfl
    subst loc
    congr 3
    funext B
    apply ih B.val (s.part_nonempty B) (sites B)
    have hc := joined_filter (C := fun D =>
      choiceTree r D.val (s.part_nonempty D) (sites D) (sub D))
      (choiceNode_valid hJ x ⟨s,y,sites,sub⟩) B
    have hd := joined_filter (C := fun D =>
      choiceTree r D.val (s.part_nonempty D) (sites D) (other D))
      (choiceNode_valid hJ x ⟨s,y,sites,other⟩) B
    exact hc.symm.trans ((congrArg (fun ns : Finset (Node α ι) =>
      ns.filter (fun w => w.group ⊆ B.val)) he).trans hd)

/-- The root has at least one child, and the distinguished last occurrence
is always direct. Its remaining partition may have just one child. -/
abbrev RootChoice (ι : Type) (r : ℕ) (J : Finset α) :=
  Σ D : J.powerset, Σ p : {p : Finpartition (J \ D.val) // p.parts.Nonempty},
    (p.val.parts → ι) × (∀ B : p.val.parts, Choice ι r B.val)

abbrev rootNode {r : ℕ} {J : Finset α} (a : α) (c : RootChoice ι r J) : Node α ι :=
  ⟨insert a J, insert a c.1.val, c.2.1.val.parts, c.2.2.1, none⟩

theorem rootNode_valid {r : ℕ} {J : Finset α} {a : α} (ha : a ∉ J)
    (c : RootChoice ι r J) : (rootNode a c).Valid := by
  have hD := mem_powerset.mp c.1.property
  refine ⟨insert_nonempty _ _, insert_subset_insert _ hD, ?_, c.2.1.val.disjoint, ?_⟩
  · rw [c.2.1.val.biUnion_parts]
    ext i
    simp only [mem_sdiff, mem_insert]
    have hna : a ∉ c.1.val := fun h => ha (hD h)
    by_cases h : i = a
    · subst i; simp [ha, hna]
    · simp [h]
  · intro B hB
    refine ⟨nonempty_iff_ne_empty.mpr (c.2.1.val.ne_bot hB), ?_⟩
    have hsub : B ⊆ J := (c.2.1.val.le hB).trans sdiff_subset
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨hsub.trans (subset_insert _ _), ?_⟩
    intro he
    exact ha (hsub (he.symm ▸ mem_insert_self _ _))

def rootTree {r : ℕ} {J : Finset α} {a : α} (ha : a ∉ J) (c : RootChoice ι r J) :
    Tree (insert a J) (none : Option ι) :=
  join (C := fun B => choiceTree r B.val
    (nonempty_iff_ne_empty.mpr (c.2.1.val.ne_bot B.property)) (c.2.2.1 B) (c.2.2.2 B))
    (rootNode_valid ha c)

theorem rootTree_card {r : ℕ} {J : Finset α} {a : α} (ha : a ∉ J)
    (c : RootChoice ι r J) : 2 ≤ (rootTree ha c).nodes.card := by
  let T := rootTree ha c
  obtain ⟨B,hB⟩ := c.2.1.property
  obtain ⟨w,hw,hg,_⟩ := T.child T.root T.root_mem ⟨B,hB⟩
  have hn : w ≠ T.root := by
    intro he
    have hg' : T.root.group = B := he.symm ▸ hg
    exact T.not_root_child T.root_mem (hg'.symm ▸ hB)
  change 2 ≤ T.nodes.card
  by_contra! h
  exact hn (card_le_one.mp (by omega : T.nodes.card ≤ 1) w hw T.root T.root_mem)

def rootWeight {r : ℕ} {J : Finset α} (a : α) (label : α → κ) (d : ℕ)
    (K : ι → ι → ℝ) (A : List κ → List ι → ℝ) (c : RootChoice ι r J) : ℝ :=
  A (label a :: c.1.val.toList.map label) (c.2.1.val.parts.attach.toList.map c.2.2.1) *
    ∏ B : c.2.1.val.parts, weight label d K A r B.val (c.2.2.1 B) (c.2.2.2 B)

theorem rootTree_weight {r : ℕ} {J : Finset α} {a : α} (ha : a ∉ J)
    (label : α → κ) (d : ℕ) (K : ι → ι → ℝ) (A : List κ → List ι → ℝ)
    (hA : ∀ D D' C C', List.Perm D D' → List.Perm C C' → A D C = A D' C')
    (c : RootChoice ι r J) :
    (∏ v ∈ (rootTree ha c).nodes, v.weight label d K A) =
      rootWeight a label d K A c := by
  rw [rootTree]
  change (∏ v ∈ joinedNodes _ _, _) = _
  rw [joined_prod (rootNode_valid ha c)]
  simp_rw [choiceTree_weight]
  simp only [Node.weight, rootNode, Option.toList, List.map_nil, List.nil_append, one_mul,
    rootWeight]
  congr 1
  apply hA _ _ _ _ _ List.Perm.rfl
  have hnot : a ∉ c.1.val := fun h => ha (mem_powerset.mp c.1.property h)
  have hp : (insert a c.1.val).toList.Perm (a :: c.1.val.toList) :=
    List.perm_of_nodup_nodup_toFinset_eq (nodup_toList _) (by simp [hnot, nodup_toList]) (by simp)
  simpa using hp.map label

theorem rootTree_injective {r : ℕ} {J : Finset α} {a : α} (ha : a ∉ J) :
    Function.Injective (fun c : RootChoice ι r J => (rootTree ha c).nodes) := by
  intro c e he
  let T := rootTree ha c
  let S := rootTree ha e
  have hr : rootNode a c = rootNode a e := by
    change T.root = S.root
    have hnodes : T.nodes = S.nodes := he
    exact S.root_eq (hnodes ▸ T.root_mem) T.root_group
  have hns (D : J.powerset) : a ∉ D.val := fun h => ha (mem_powerset.mp D.property h)
  obtain ⟨D,p,sites,sub⟩ := c
  obtain ⟨E,q,loc,other⟩ := e
  have hDE : D = E := by
    apply Subtype.ext
    have h := congrArg (fun v : Node α ι => v.direct.erase a) hr
    simpa [rootNode, hns] using h
  subst E
  have hpq : p = q := Subtype.ext (Finpartition.ext (congrArg Node.children hr))
  subst q
  have hl : sites = loc := by
    cases hr
    rfl
  subst loc
  congr 3
  funext B
  apply choiceTree_injective r B.val (nonempty_iff_ne_empty.mpr (p.val.ne_bot B.property))
    (sites B)
  have hc := joined_filter (C := fun D =>
    choiceTree r D.val (nonempty_iff_ne_empty.mpr (p.val.ne_bot D.property))
      (sites D) (sub D)) (rootNode_valid ha ⟨D,p,sites,sub⟩) B
  have hd := joined_filter (C := fun D =>
    choiceTree r D.val (nonempty_iff_ne_empty.mpr (p.val.ne_bot D.property))
      (sites D) (other D)) (rootNode_valid ha ⟨D,p,sites,other⟩) B
  exact hc.symm.trans ((congrArg (fun ns : Finset (Node α ι) =>
    ns.filter (fun w => w.group ⊆ B.val)) he).trans hd)

private theorem sum_nonempty_partition {J : Finset α} (f : Finpartition J → ℝ) :
    (∑ p : {p : Finpartition J // p.parts.Nonempty}, f p.val) =
      ∑ p : Finpartition J, if p.parts.Nonempty then f p else 0 := by
  classical
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _
    (by simp only [mem_filter, mem_univ, true_and]; intro _; trivial) f).symm

theorem sum_rootWeight [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {m : ℕ} (label : Fin (m+1) → κ) (d : ℕ) (K : ι → ι → ℝ)
    (A : List κ → List ι → ℝ) :
    (∑ c : RootChoice ι m (univ.erase (Fin.last m)),
      rootWeight (Fin.last m) label d K A c) = euclidRootMajorant d label K A := by
  classical
  rw [euclidRootMajorant]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, rootWeight]
  simp_rw [← Finset.mul_sum, ← Fintype.prod_sum, sum_weight]
  conv_rhs =>
    rw [← Finset.sum_attach (univ.erase (Fin.last m)).powerset, ← Finset.univ_eq_attach]
  apply Finset.sum_congr rfl
  intro D _
  exact sum_nonempty_partition (fun p : Finpartition ((univ.erase (Fin.last m)) \ D.val) =>
    ∑ site : p.parts → ι, A (label (Fin.last m) :: D.val.toList.map label)
      (p.parts.attach.toList.map site) *
      ∏ B : p.parts, (d : ℝ) * euclidResponseMajorant d label K A m B.val (site B))

end

end SigmaModel.EuclidTreeExpansion
