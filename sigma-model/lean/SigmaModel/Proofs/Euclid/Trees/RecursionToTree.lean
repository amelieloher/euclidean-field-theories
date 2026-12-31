module

public import SigmaModel.Proofs.Euclid.Trees.Weights

/-!
# Finite expansion into topologically numbered response trees
P2:L2627–2641. Each decorated partition expansion injects into the finite tree
sum with exactly its weight. All other summands are nonnegative.
-/

public section

namespace SigmaModel

open Finset

noncomputable section

namespace EuclidTreeExpansion

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private abbrev Index (ι : Type) (n : ℕ) :=
  Σ v : (Icc 2 (2*n) : Finset ℕ), (Fin v.val → Fin v.val) × (Fin n → Fin v.val) ×
    (EuclidTreeEdge v.val → ι) × (EuclidTreeEdge v.val → ι)

private def indexedWeight {n : ℕ} (d : ℕ) (label : Fin n → κ)
    (K : ι → ι → ℝ) (A : List κ → List ι → ℝ) (c : Index ι n) : ℝ := by
  classical
  exact if EuclidTreeValid c.2.1 c.2.2.1 then
    (∏ e, (d : ℝ)^2 * K (c.2.2.2.1 e) (c.2.2.2.2 e)) *
      ∏ k, A (euclidTreeExternal c.2.2.1 label k)
        (euclidTreeInternal c.2.1 c.2.2.2.1 c.2.2.2.2 k)
    else 0

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private theorem indexedWeight_nonneg {n : ℕ} (d : ℕ) (label : Fin n → κ)
    (K : ι → ι → ℝ) (A : List κ → List ι → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hA : ∀ D C, 0 ≤ A D C) (c : Index ι n) :
    0 ≤ indexedWeight d label K A c := by
  unfold indexedWeight
  split
  · exact mul_nonneg (prod_nonneg fun e _ => mul_nonneg (sq_nonneg _) (hK _ _))
      (prod_nonneg fun k _ => hA _ _)
  · exact le_rfl

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private theorem sum_indexedWeight {n : ℕ} (d : ℕ) (label : Fin n → κ)
    (K : ι → ι → ℝ) (A : List κ → List ι → ℝ) :
    (∑ c : Index ι n, indexedWeight d label K A c) = euclidTreeMajorant d label K A := by
  classical
  rw [euclidTreeMajorant]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, indexedWeight]
  conv_rhs =>
    rw [← Finset.sum_attach (Icc 2 (2*n)), ← Finset.univ_eq_attach]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro parent _
  apply sum_congr rfl
  intro loc _
  by_cases h : EuclidTreeValid parent loc <;> simp [h, euclidTreeWeight]

private def pack {n : ℕ} (v : (Icc 2 (2*n) : Finset ℕ))
    {T : Tree (univ : Finset (Fin n)) (none : Option ι)} (P : Numbering v.val T) :
    Index ι n := ⟨v, P.parent, P.loc, P.left, P.right⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem pack_eq_nodes {n : ℕ} {v w : (Icc 2 (2*n) : Finset ℕ)}
    {T S : Tree (univ : Finset (Fin n)) (none : Option ι)}
    (P : Numbering v.val T) (Q : Numbering w.val S) (h : pack v P = pack w Q) :
    T.nodes = S.nodes := by
  have he : v = w := congrArg Sigma.fst h
  subst w
  have hdata : (P.parent,P.loc,P.left,P.right) = (Q.parent,Q.loc,Q.left,Q.right) :=
    eq_of_heq (Sigma.ext_iff.mp h).2
  exact P.recover_nodes Q (congrArg Prod.fst hdata) (congrArg (fun a => a.2.1) hdata)
    (congrArg (fun a => a.2.2.1) hdata) (congrArg (fun a => a.2.2.2) hdata)

private abbrev RootIndex (ι : Type) (m : ℕ) :=
  RootChoice ι m (univ.erase (Fin.last m))

private def fullTree {m : ℕ} (c : RootIndex ι m) :
    Tree (univ : Finset (Fin (m+1))) (none : Option ι) :=
  (insert_erase (mem_univ (Fin.last m))) ▸ rootTree (notMem_erase _ _) c

omit [Fintype ι] [DecidableEq ι] in
private theorem cast_nodes {n : ℕ} {J J' : Finset (Fin n)} (h : J = J')
    (T : Tree J (none : Option ι)) : (h ▸ T : Tree J' (none : Option ι)).nodes = T.nodes := by
  cases h
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem cast_root {n : ℕ} {J J' : Finset (Fin n)} (h : J = J')
    (T : Tree J (none : Option ι)) : (h ▸ T : Tree J' (none : Option ι)).root = T.root := by
  cases h
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem fullTree_nodes {m : ℕ} (c : RootIndex ι m) :
    (fullTree c).nodes = (rootTree (notMem_erase _ _) c).nodes :=
  cast_nodes _ _

omit [Fintype ι] [DecidableEq ι] in
private theorem fullTree_root {m : ℕ} (c : RootIndex ι m) :
    (fullTree c).root = (rootTree (notMem_erase _ _) c).root :=
  cast_root _ _

omit [Fintype ι] [DecidableEq ι] in
private theorem fullTree_card {m : ℕ} (c : RootIndex ι m) :
    (fullTree c).nodes.card ∈ Icc 2 (2*(m+1)) := by
  apply mem_Icc.mpr
  refine ⟨?_, ?_⟩
  · rw [fullTree_nodes]
    exact rootTree_card (notMem_erase _ _) c
  · have h := (fullTree c).card_bound
    simp only [card_univ, Fintype.card_fin] at h
    omega

private def encodeRoot {m : ℕ} (c : RootIndex ι m) : Index ι (m+1) :=
  pack ⟨_, fullTree_card c⟩ (fullTree c).numbering

omit [Fintype ι] [DecidableEq ι] in
private theorem encodeRoot_injective {m : ℕ} :
    Function.Injective (encodeRoot (ι := ι) (m := m)) := by
  intro c e he
  apply rootTree_injective (notMem_erase (Fin.last m) univ)
  have hn := pack_eq_nodes (v := ⟨_,fullTree_card c⟩) (w := ⟨_,fullTree_card e⟩)
    (fullTree c).numbering (fullTree e).numbering he
  simpa only [fullTree_nodes] using hn

private theorem encodeRoot_weight {m : ℕ} (d : ℕ) (label : Fin (m+1) → κ)
    (K : ι → ι → ℝ) (A : List κ → List ι → ℝ)
    (hp : ∀ D D' C C', List.Perm D D' → List.Perm C C' → A D C = A D' C')
    (c : RootIndex ι m) :
    indexedWeight d label K A (encodeRoot c) = rootWeight (Fin.last m) label d K A c := by
  let P := (fullTree c).numbering
  have hv : EuclidTreeValid P.parent P.loc := P.treeValid (by
    intro i hi
    have he : i = Fin.last m := Fin.ext (by simpa using hi)
    subst i
    rw [fullTree_root]
    exact mem_insert_self _ _)
  rw [indexedWeight, ite_eq_left (show EuclidTreeValid (encodeRoot c).2.1
    (encodeRoot c).2.2.1 from hv)]
  change ((∏ e, (d : ℝ)^2 * K (P.left e) (P.right e)) *
    ∏ k, A (euclidTreeExternal P.loc label k) (euclidTreeInternal P.parent P.left P.right k)) = _
  rw [← P.weight_eq label d K A hp, fullTree_nodes]
  exact rootTree_weight (notMem_erase _ _) label d K A hp c

end EuclidTreeExpansion

open EuclidTreeExpansion

theorem EuclidRecursionToTree.proof : EuclidRecursionToTree.Stmt := by
  intro ι κ _ _ _ _ d m label K A hK hA hp
  classical
  rw [← sum_rootWeight label d K A, ← sum_indexedWeight d label K A]
  apply Finset.sum_le_sum_of_injOn encodeRoot encodeRoot_injective.injOn
    (fun _ _ => mem_univ _) (fun c _ => ?_) (fun a _ _ => indexedWeight_nonneg d label K A hK hA a)
  exact (encodeRoot_weight d label K A hp c).ge

end

end SigmaModel
