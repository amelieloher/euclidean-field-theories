module

public import SigmaModel.Statements.Prob.Graph
public import SigmaModel.Proofs.Prob.Graph.CrossingEdge
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Rooted connected subsets of prescribed size

Proves `ProbConnectedSubset.Stmt` by growing the set from its root (P2:L5707–5709).
-/

public section

namespace SigmaModel

open SimpleGraph

theorem ProbConnectedSubset.proof : ProbConnectedSubset.Stmt := by
  classical
  intro V _ _ G S v a hv hS ha hcard
  cases a with
  | zero => omega
  | succ n =>
    clear ha
    induction n with
    | zero =>
      refine ⟨{v}, Finset.singleton_subset_iff.mpr hv, by simp, by simp, ?_⟩
      rw [Finset.coe_singleton]
      exact Connected.of_subsingleton
    | succ n ih =>
      obtain ⟨T, hTS, hvT, hTcard, hT⟩ := ih (by omega)
      have hlt : T.card < S.card := by omega
      have hproper : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr
        ⟨hTS, fun h => (ne_of_lt hlt) (congrArg Finset.card h)⟩
      obtain ⟨z, hzS, hzT⟩ := Finset.exists_of_ssubset hproper
      let U : Set (S : Set V) := {w | w.val ∈ T}
      obtain ⟨x, hx, y, hy, hxy⟩ := ProbGraph.exists_adj_crossing (s := U)
        (hS.preconnected ⟨v, hv⟩ ⟨z, hzS⟩) hvT hzT
      refine ⟨insert y.val T, Finset.insert_subset_iff.mpr ⟨y.property, hTS⟩,
        Finset.mem_insert_of_mem hvT, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hy, hTcard]
      · rw [Finset.coe_insert, ← Set.singleton_union]
        exact connected_induce_union Preconnected.of_subsingleton hT.preconnected
          (Set.mem_singleton y.val) hx (induce_adj.mp hxy).symm

end SigmaModel
