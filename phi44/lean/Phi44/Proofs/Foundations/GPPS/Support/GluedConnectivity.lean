module

public import Phi44.Proofs.Foundations.GPPS.Support.VertexGlue
public import Phi44.Proofs.Foundations.GPPS.Support.JoinGraph

/-! # Connectivity and reconstruction of the joining vertex

For unrelabeled vertices, connectivity changes only by joining the two
components containing the selected vertices. The joining vertex can be
recovered from the two sets of marked-to-marked simple paths.
-/

@[expose] public section

namespace Phi44.Proofs.GPPSSupport

open GPPS

private theorem currentGraph_add {V : Type} (n m : Current V) :
    currentGraph (n + m) = currentGraph n ⊔ currentGraph m := by
  ext u v
  change (u ≠ v ∧ 0 < n s(u, v) + m s(u, v)) ↔
    (u ≠ v ∧ 0 < n s(u, v)) ∨ (u ≠ v ∧ 0 < m s(u, v))
  rw [Nat.add_pos_iff_pos_or_pos, and_or_left]

private theorem cutCurrent_adj {V : Type} (A : Finset V) (n : Current V) {u v : V}
    (h : (currentGraph (cutCurrent A n)).Adj u v) : u ∈ A ∧ v ∈ A := by
  have hh := h.2
  rw [cutCurrent_edge] at hh
  split at hh
  · assumption
  · exact (Nat.lt_irrefl _ hh).elim

private theorem swap_mem_compl_inter {V : Type} [Fintype V] [DecidableEq V]
    (A : Finset V) {x y : V} (hy : y ∉ A) {z : V}
    (hz : z ∈ A) (hz' : Equiv.swap x y z ∉ A) : z = x := by
  by_contra hn
  have hny : z ≠ y := fun h => hy (h ▸ hz)
  exact hz' ((Equiv.swap_apply_of_ne_of_ne hn hny).symm ▸ hz)

private theorem cut_reachable {V : Type} [Fintype V] (A : Finset V) (n : Current V)
    (hcut : ∀ a ∈ A, ∀ b ∉ A, n s(a, b) = 0) {u v : V} (hu : u ∈ A) :
    (currentGraph (cutCurrent A n)).Reachable u v ↔ IsingConnected Finset.univ n u v := by
  rw [reachable_currentGraph]
  exact ⟨cut_connected A n, fun h => (noCross_connected hcut hu h).2⟩

private theorem extend_perm_reachable {V : Type} [Fintype V] (p : Equiv.Perm V)
    (n : Current V) (u v : V) :
    (currentGraph (extendCurrent p.toEmbedding n)).Reachable u v ↔
      (currentGraph n).Reachable (p.symm u) (p.symm v) := by
  rw [reachable_currentGraph, reachable_currentGraph]
  simpa only [Equiv.coe_toEmbedding, Equiv.apply_symm_apply] using
    (extendCurrent_connected p.toEmbedding n (p.symm u) (p.symm v))

theorem gluedCurrent_connected {V : Type} [Fintype V] [DecidableEq V]
    (A : Finset V) (n : Current V) {x y : V} (hy : y ∉ A)
    (hcut : ∀ a ∈ A, ∀ b ∉ A, n s(a, b) = 0)
    {u v : V} (hu : u ≠ x) (hu' : u ≠ y) (hv : v ≠ x) (hv' : v ≠ y) :
    IsingConnected Finset.univ (gluedCurrent A x y n) u v ↔
      ((u ∈ A ↔ v ∈ A) ∧ IsingConnected Finset.univ n u v) ∨
      (u ∈ A ∧ v ∉ A ∧ IsingConnected Finset.univ n u x ∧ IsingConnected Finset.univ n y v) ∨
      (v ∈ A ∧ u ∉ A ∧ IsingConnected Finset.univ n v x ∧ IsingConnected Finset.univ n y u) := by
  let p := Equiv.swap x y
  let L : Set V := {z | z ∈ A}
  let R : Set V := {z | p z ∉ A}
  let G := currentGraph (cutCurrent A n)
  let H := currentGraph (extendCurrent p.toEmbedding (cutCurrent Aᶜ n))
  have hG ⦃a b : V⦄ (h : G.Adj a b) : a ∈ L ∧ b ∈ L := cutCurrent_adj A n h
  have hH ⦃a b : V⦄ (h : H.Adj a b) : a ∈ R ∧ b ∈ R := by
    have hh := h.2
    change 0 < extendCurrent p.toEmbedding (cutCurrent Aᶜ n) s(a, b) at hh
    rw [extendCurrent_perm_edge, show p.symm = p from Equiv.symm_swap x y, cutCurrent_edge] at hh
    split at hh
    · rename_i hmem
      exact ⟨Finset.mem_compl.mp hmem.1, Finset.mem_compl.mp hmem.2⟩
    · exact (Nat.lt_irrefl _ hh).elim
  have hInter z (hz : z ∈ L) (hz' : z ∈ R) : z = x := swap_mem_compl_inter A hy hz hz'
  have huR : u ∈ R ↔ u ∉ A := by
    change p u ∉ A ↔ _
    rw [Equiv.swap_apply_of_ne_of_ne hu hu']
  have hvR : v ∈ R ↔ v ∉ A := by
    change p v ∉ A ↔ _
    rw [Equiv.swap_apply_of_ne_of_ne hv hv']
  have hcut' (a : V) (ha : a ∈ Aᶜ) (b : V) (hb : b ∉ Aᶜ) : n s(a, b) = 0 := by
    rw [show (s(a, b) : Edge V) = s(b, a) from Sym2.eq_swap]
    exact hcut b (by simpa only [Finset.mem_compl, not_not] using hb) a (Finset.mem_compl.mp ha)
  have hG' (a b : V) (ha : a ∈ A) :
      G.Reachable a b ↔ IsingConnected Finset.univ n a b := cut_reachable A n hcut ha
  have hH' (a b : V) (ha : p a ∉ A) :
      H.Reachable a b ↔ IsingConnected Finset.univ n (p a) (p b) := by
    change (currentGraph (extendCurrent p.toEmbedding (cutCurrent Aᶜ n))).Reachable a b ↔ _
    rw [extend_perm_reachable, show p.symm = p from Equiv.symm_swap x y]
    exact cut_reachable Aᶜ n hcut' (Finset.mem_compl.mpr ha)
  have hp (a b : V) (ha : a ≠ x) (ha' : a ≠ y) (hb : b ≠ x) (hb' : b ≠ y) (haA : a ∉ A) :
      H.Reachable a b ↔ IsingConnected Finset.univ n a b := by
    have he := hH' a b (by simpa only [p, Equiv.swap_apply_of_ne_of_ne ha ha'] using haA)
    simpa only [p, Equiv.swap_apply_of_ne_of_ne ha ha', Equiv.swap_apply_of_ne_of_ne hb hb'] using he
  have hpx (a : V) (ha : a ≠ x) (ha' : a ≠ y) :
      H.Reachable x a ↔ IsingConnected Finset.univ n y a := by
    have he := hH' x a (by simpa only [p, Equiv.swap_apply_left] using hy)
    simpa only [p, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ha ha'] using he
  rw [← reachable_currentGraph]
  change (currentGraph (cutCurrent A n + extendCurrent p.toEmbedding (cutCurrent Aᶜ n))).Reachable u v ↔ _
  rw [currentGraph_add]
  change (G ⊔ H).Reachable u v ↔ _
  by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
  · rw [join_reachable_same L R x hG hH hInter huA hvA, hG' u v huA]
    simp [huA, hvA]
  · rw [join_reachable_across L R x hG hH hInter huA (fun h => (huR.mp h) huA)
      (hvR.mpr hvA) hvA, hG' u x huA, hpx v hv hv']
    simp [huA, hvA]
  · rw [SimpleGraph.reachable_comm, join_reachable_across L R x hG hH hInter hvA
      (fun h => (hvR.mp h) hvA) (huR.mpr huA) huA, hG' v x hvA, hpx u hu hu']
    simp [huA, hvA]
  · have hs : (G ⊔ H).Reachable u v ↔ H.Reachable u v := by
      rw [sup_comm, join_reachable_same R L x hH hG
        (fun z hz' hz => hInter z hz hz') (huR.mpr huA) (hvR.mpr hvA)]
    rw [hs, hp u v hu hu' hv hv' huA]
    simp [huA, hvA]

theorem gluedCurrent_unique_join {V : Type} [Fintype V] [DecidableEq V]
    (A : Finset V) (n : Current V) {x y : V} (hy : y ∉ A)
    (S T : Finset V) (hS : ∀ z ∈ S, z ∈ A)
    (hT : ∀ z ∈ T, z ∉ A ∧ z ≠ y) {z : V}
    (h₁ : onMarkedPath (currentGraph (gluedCurrent A x y n)) S z)
    (h₂ : onMarkedPath (currentGraph (gluedCurrent A x y n)) T z) : z = x := by
  let p := Equiv.swap x y
  let L : Set V := {z | z ∈ A}
  let R : Set V := {z | p z ∉ A}
  let G := currentGraph (cutCurrent A n)
  let H := currentGraph (extendCurrent p.toEmbedding (cutCurrent Aᶜ n))
  have hG ⦃a b : V⦄ (h : G.Adj a b) : a ∈ L ∧ b ∈ L := cutCurrent_adj A n h
  have hH ⦃a b : V⦄ (h : H.Adj a b) : a ∈ R ∧ b ∈ R := by
    have hh := h.2
    change 0 < extendCurrent p.toEmbedding (cutCurrent Aᶜ n) s(a, b) at hh
    rw [extendCurrent_perm_edge, show p.symm = p from Equiv.symm_swap x y, cutCurrent_edge] at hh
    split at hh
    · rename_i hmem
      exact ⟨Finset.mem_compl.mp hmem.1, Finset.mem_compl.mp hmem.2⟩
    · exact (Nat.lt_irrefl _ hh).elim
  have hInter w (hw : w ∈ L) (hw' : w ∈ R) : w = x := swap_mem_compl_inter A hy hw hw'
  have hEq : currentGraph (gluedCurrent A x y n) = G ⊔ H := currentGraph_add _ _
  rw [hEq] at h₁ h₂
  have hz : z ∈ L := onMarkedPath_join_mem L R x hG hH hInter hS h₁
  have hz' : z ∈ R := by
    rw [sup_comm] at h₂
    apply onMarkedPath_join_mem R L x hH hG (fun w hw' hw => hInter w hw hw') _ h₂
    intro w hw
    obtain ⟨hwo, hwy⟩ := hT w hw
    change p w ∉ A
    rcases eq_or_ne w x with rfl | hwx
    · simpa only [p, Equiv.swap_apply_left] using hy
    · simpa only [p, Equiv.swap_apply_of_ne_of_ne hwx hwy] using hwo
  exact hInter z hz hz'

end Phi44.Proofs.GPPSSupport
