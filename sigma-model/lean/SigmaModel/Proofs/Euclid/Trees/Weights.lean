module

public import SigmaModel.Proofs.Euclid.Trees.Numbering
public import SigmaModel.Proofs.Euclid.Trees.Decorated
public import SigmaModel.Proofs.Euclid.Trees.Enumeration

/-!
# Matching the numbered tree weight
P2:L2633–2641. The bijections of incident occurrences identify the vertex jets,
using their permutation symmetry.
-/

@[expose] public section

namespace SigmaModel.EuclidTreeExpansion

open Finset

noncomputable section

variable {ι κ : Type} {n v : ℕ}
variable {T : Tree (univ : Finset (Fin n)) (none : Option ι)} (P : Numbering v T)

theorem Numbering.direct_labels_eq [Fintype κ] [DecidableEq κ] (label : Fin n → κ)
    (k : Fin v) :
    euclidTreeExternal P.loc label k = (P.node k).direct.toList.map label := by
  unfold euclidTreeExternal
  congr 2
  ext a
  simp [P.loc_iff]

private theorem Numbering.incoming_perm (k : Fin v) :
    ((univ.filter (fun e : EuclidTreeEdge v => e.val = k)).toList.map P.right).Perm
      ((P.node k).incoming.toList.map Prod.snd) := by
  classical
  by_cases h : k.val = 0
  · have he : univ.filter (fun e : EuclidTreeEdge v => e.val = k) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      have he' := (mem_filter.mp he).2
      have := e.property
      rw [he', h] at this
      omega
    simp [he, P.root_input k h]
  · let e : EuclidTreeEdge v := ⟨k, Nat.pos_of_ne_zero h⟩
    have he : univ.filter (fun e : EuclidTreeEdge v => e.val = k) = {e} := by
      ext f
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    change ((univ.filter (fun f : EuclidTreeEdge v => f.val = e.val)).toList.map P.right).Perm
      ((P.node e.val).incoming.toList.map Prod.snd)
    rw [he, P.input_eq e]
    simp [Numbering.right]

private theorem Numbering.outgoing_perm (k : Fin v) :
    ((univ.filter (fun e : EuclidTreeEdge v => P.parent e.val = k)).toList.map P.left).Perm
      ((P.node k).children.attach.toList.map (P.node k).site) := by
  classical
  let s := univ.filter (fun e : EuclidTreeEdge v => P.parent e.val = k)
  let e : s ≃ (P.node k).children :=
    (Equiv.subtypeEquivRight (fun a => by simp [s])).trans (P.childEquiv k)
  have hp := finset_attach_map_perm e (fun a : s => P.left a.val) (P.node k).site
    (fun a => (P.site_eq k ((Equiv.subtypeEquivRight (fun a => by simp [s])) a)).symm)
  exact ((finset_attach_toList_perm s).map P.left).symm.trans (by
    simpa only [List.map_map, Function.comp_def] using hp)

theorem Numbering.internal_perm (k : Fin v) :
    (euclidTreeInternal P.parent P.left P.right k).Perm
      ((P.node k).incoming.toList.map Prod.snd ++
        (P.node k).children.attach.toList.map (P.node k).site) :=
  (P.incoming_perm k).append (P.outgoing_perm k)

private def edgeWeight (d : ℕ) (K : ι → ι → ℝ) (o : Option (ι × ι)) : ℝ :=
  match o with
  | none => 1
  | some (x,y) => (d : ℝ)^2 * K x y

private theorem Numbering.edge_prod (d : ℕ) (K : ι → ι → ℝ) :
    (∏ k, edgeWeight d K (P.node k).incoming) =
      ∏ e : EuclidTreeEdge v, (d : ℝ)^2 * K (P.left e) (P.right e) := by
  classical
  calc
    _ = ∏ k ∈ univ.filter (fun k : Fin v => 0 < k.val),
          edgeWeight d K (P.node k).incoming := by
      symm
      apply prod_subset (filter_subset _ _)
      intro k _ hk
      have he : k.val = 0 := Nat.eq_zero_of_not_pos (fun h => hk (mem_filter.mpr
        ⟨mem_univ _,h⟩))
      rw [P.root_input k he]
      rfl
    _ = ∏ e : EuclidTreeEdge v, edgeWeight d K (P.node e.val).incoming :=
      prod_subtype _ (by simp) _
    _ = _ := by
      apply prod_congr rfl
      intro e _
      rw [P.input_eq]
      rfl

theorem Numbering.weight_eq [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (label : Fin n → κ) (d : ℕ) (K : ι → ι → ℝ) (A : List κ → List ι → ℝ)
    (hA : ∀ D D' C C', List.Perm D D' → List.Perm C C' → A D C = A D' C') :
    (∏ w ∈ T.nodes, w.weight label d K A) =
      (∏ e : EuclidTreeEdge v, (d : ℝ)^2 * K (P.left e) (P.right e)) *
        ∏ k, A (euclidTreeExternal P.loc label k) (euclidTreeInternal P.parent P.left P.right k) :=
    by
  classical
  rw [Finset.prod_subtype T.nodes (fun _ => Iff.rfl)]
  rw [← Fintype.prod_equiv P.enum _ _ (fun _ => rfl)]
  change (∏ k, edgeWeight d K (P.node k).incoming *
    A ((P.node k).direct.toList.map label) ((P.node k).incoming.toList.map Prod.snd ++
    (P.node k).children.attach.toList.map (P.node k).site)) = _
  rw [prod_mul_distrib, P.edge_prod]
  congr 1
  apply prod_congr rfl
  intro k _
  rw [P.direct_labels_eq]
  exact hA _ _ _ _ List.Perm.rfl (P.internal_perm k).symm

end

end SigmaModel.EuclidTreeExpansion
