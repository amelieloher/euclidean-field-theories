module

public import SigmaModel.Proofs.Cluster.Chains.Distance
import SigmaModel.Proofs.Bg.Polymer.Count.Animals
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Counting screening chains and extracting them from connections

`ScreenChainCount` and `ScreenChainReach`, L6186–L6188.
A walk in the overlap graph records its centres in order. Passing to a simple
path removes repeated centres while keeping the first and last balls.
-/

public section

namespace SigmaModel

open ScreenChains SimpleGraph

private def overlapGraph {V U : Type*} (ball : V → Finset U) : SimpleGraph V where
  Adj v w := v ≠ w ∧ ∃ z, z ∈ ball v ∧ z ∈ ball w
  symm := ⟨fun _ _ ⟨hne, z, hv, hw⟩ => ⟨hne.symm, z, hw, hv⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem chain_walk {a b m : ℕ} [NeZero a] [NeZero b]
    {c : Fin m → Site a b} {J : Finset (Site a b)} {x y : Site a b}
    (hc : IsScreenChain screenUnitBall J c x y) :
    ∃ v ∈ screenUnitBall x, ∃ w, ∃ p : (overlapGraph screenUnitBall).Walk v w,
      p.length = m - 1 ∧ p.support = List.ofFn c := by
  obtain ⟨hm, hinj, _, hoverlap, hfirst, _⟩ := hc
  have hne : List.ofFn c ≠ [] := by
    intro he
    have hl := congrArg List.length he
    simp at hl
    omega
  have hadj : (List.ofFn c).IsChain (overlapGraph screenUnitBall).Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.getElem_ofFn]
    exact ⟨fun h => by have he := congrArg Fin.val (hinj h); simp at he,
      hoverlap _ _ rfl⟩
  refine ⟨_, ?_, _, Walk.ofSupport _ hne hadj, ?_, Walk.support_ofSupport hne hadj⟩
  · rw [List.head_ofFn, mem_unitBall_iff, maxDist_comm]
    exact (mem_unitBall_iff _ _).mp (hfirst ⟨0, hm⟩ rfl)
  · have hl := (Walk.ofSupport _ hne hadj).length_support
    rw [Walk.support_ofSupport hne hadj, List.length_ofFn] at hl
    omega

private theorem overlap_degree {a b : ℕ} [NeZero a] [NeZero b]
    {G : SimpleGraph (Site a b)} [G.LocallyFinite]
    (hG : G = overlapGraph screenUnitBall) (v : Site a b) : G.degree v ≤ 25 := by
  rw [← card_neighborFinset_eq_degree]
  refine (Finset.card_le_card ?_).trans (ball_card v 2)
  intro w hw
  have hadj := (mem_neighborFinset G v w).mp hw
  rw [hG] at hadj
  obtain ⟨_, z, hv, hw⟩ := hadj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, unitBall_overlap_dist hv hw⟩

theorem ScreenChainCount.proof : ScreenChainCount.Stmt := by
  classical
  intro a b _ _ _ _ x m _
  let G := overlapGraph (screenUnitBall (a := a) (b := b))
  let : G.LocallyFinite := fun _ => Fintype.ofFinite _
  obtain ⟨A, hA, hcard⟩ :=
    Bg.ChainCount.proof G 25 (overlap_degree rfl) (screenUnitBall x) (m - 1)
  let encode (c : {c : Fin m → Site a b //
      ∃ y, IsScreenChain screenUnitBall Finset.univ c x y}) : A :=
    ⟨List.ofFn c.val, by
      obtain ⟨y, hy⟩ := c.property
      exact (hA _).mpr (chain_walk hy)⟩
  have hinj : Function.Injective encode := by
    intro c d he
    exact Subtype.ext (List.ofFn_injective (congrArg Subtype.val he))
  rw [show 9 = (2 * 1 + 1 : ℕ) ^ 2 by decide]
  calc
    _ ≤ Nat.card (↥A) := Nat.card_le_card_of_injective encode hinj
    _ = A.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ (screenUnitBall x).card * 25 ^ (m - 1) := hcard
    _ ≤ _ := Nat.mul_le_mul_right _ (ball_card x 1)


private theorem connected_centres {V : Type*} (ball : V → Finset V)
    {J : Finset V} {x y : V} (h : screenConnected ball J x y) :
    x = y ∨ ∃ v w : ↥J, x ∈ ball v ∧ y ∈ ball w ∧
      (overlapGraph (fun u : ↥J => ball u)).Reachable v w := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail u y _ hstep ih =>
    obtain ⟨w, hw, hu, hy⟩ := hstep
    let w' : ↥J := ⟨w, hw⟩
    right
    rcases ih with rfl | ⟨v, z, hx, huz, hvz⟩
    · exact ⟨w', w', hu, hy, Reachable.refl _⟩
    · have hzw : (overlapGraph (fun j : ↥J => ball j)).Reachable z w' := by
        by_cases he : z = w'
        · rw [he]
        · exact Adj.reachable (G := overlapGraph (fun j : ↥J => ball j)) ⟨he, u, huz, hu⟩
      exact ⟨v, w', hx, hy, hvz.trans hzw⟩


private theorem chain_of_path {V : Type*} (ball : V → Finset V) {J : Finset V}
    {v w : ↥J} {x y : V} (hx : x ∈ ball v) (hy : y ∈ ball w)
    (p : (overlapGraph (fun j : ↥J => ball j)).Walk v w) (hp : p.IsPath) :
    ∃ (m : ℕ) (c : Fin m → V), IsScreenChain ball J c x y := by
  have hget (i : Fin (p.length + 1)) :
      p.support.get ⟨i.val, by rw [p.length_support]; exact i.isLt⟩ = p.getVert i := by
    exact (p.getVert_eq_support_getElem (Nat.le_of_lt_succ i.isLt)).symm
  refine ⟨p.length + 1, fun i => (p.getVert i).val, Nat.succ_pos _, ?_,
    fun i => (p.getVert i).property, ?_, ?_, ?_⟩
  · intro i j hij
    have he : p.getVert i = p.getVert j := Subtype.ext hij
    have hs := List.nodup_iff_injective_get.mp ((Walk.isPath_def p).mp hp)
      ((hget i).trans (he.trans (hget j).symm))
    exact Fin.ext (congrArg (fun k : Fin p.support.length => k.val) hs)
  · intro i j hij
    change i.val + 1 = j.val at hij
    have hi : i.val < p.length := by omega
    have ha := p.adj_getVert_succ hi
    rw [hij] at ha
    exact ha.2
  · intro i hi
    change x ∈ ball (p.getVert i.val).val
    rwa [hi, Walk.getVert_zero]
  · intro i hi
    have he : i.val = p.length := by omega
    change y ∈ ball (p.getVert i.val).val
    rwa [he, Walk.getVert_length]

private theorem chain_distance {a b m : ℕ} [NeZero a] [NeZero b]
    {J : Finset (Site a b)} {c : Fin m → Site a b} {x y : Site a b}
    (h : IsScreenChain screenUnitBall J c x y) : siteMaxDist x y ≤ 2 * m := by
  obtain ⟨hm, _, _, hoverlap, hfirst, hlast⟩ := h
  have hprefix (i : ℕ) (hi : i < m) : siteMaxDist x (c ⟨i, hi⟩) ≤ 2 * i + 1 := by
    induction i with
    | zero =>
        rw [maxDist_comm]
        exact (mem_unitBall_iff _ _).mp (hfirst ⟨0, hi⟩ rfl)
    | succ i ih =>
        have hi' : i < m := by omega
        obtain ⟨z, hz₁, hz₂⟩ := hoverlap ⟨i, hi'⟩ ⟨i + 1, hi⟩ rfl
        have hstep := unitBall_overlap_dist hz₁ hz₂
        have htri := maxDist_triangle x (c ⟨i, hi'⟩) (c ⟨i + 1, hi⟩)
        have hp := ih hi'
        omega
  let last : Fin m := ⟨m - 1, by omega⟩
  have hp := hprefix last.val last.isLt
  have hy := (mem_unitBall_iff _ _).mp (hlast last (by dsimp [last]; omega))
  have htri := maxDist_triangle x (c last) y
  change siteMaxDist x (c last) ≤ 2 * (m - 1) + 1 at hp
  omega

theorem ScreenChainReach.proof : ScreenChainReach.Stmt := by
  intro a b _ _ _ _ J x y
  refine ⟨?_, fun _ _ => chain_distance⟩
  intro hne hconn
  obtain hxy | ⟨v, w, hx, hy, hr⟩ := connected_centres screenUnitBall hconn
  · exact (hne hxy).elim
  · obtain ⟨p, hp⟩ := hr.exists_isPath
    exact chain_of_path screenUnitBall hx hy p hp

end SigmaModel
