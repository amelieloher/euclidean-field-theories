module

public import SigmaModel.Proofs.Screen.CommTwo.Chart
public import SigmaModel.Proofs.Cost.Separation.Partition
public import SigmaModel.Statements.Screen.Pair
import Mathlib.Tactic.Positivity

/-! Nested forward cells for the coefficient decomposition of L6034–L6041. -/

@[expose] public section

namespace SigmaModel.ScreenCommTwo

open Finset

structure Chart (t w : ℕ) where
  L : ℕ
  J : ℕ
  k : ℕ
  a : Site t w
  hL : 2 ≤ L
  hJk : J ≤ k
  hb : IsScreenBox t w (L ^ k)

namespace Chart

variable {t w : ℕ}

def X (c : Chart t w) := square c.a (c.L ^ c.k)

def cell (c : Chart t w) (j : ℕ) (x : Site t w) := costCell c.a (c.L ^ j) x

def tiles (c : Chart t w) (j : ℕ) := screenTiles c.X c.a (c.L ^ j)

def pairCell (c : Chart t w) (j : ℕ) (p : Site t w × Site t w) :=
  (c.cell j p.1, c.cell j p.2)

theorem pos (c : Chart t w) (j : ℕ) : 0 < c.L ^ j := by
  exact pow_pos (by have := c.hL; omega) _

theorem member_self (c : Chart t w) {j : ℕ} {x : Site t w} (hx : x ∈ c.X) :
    x ∈ c.cell j x :=
  tile_mem_self c.hb (c.pos j) hx

theorem cell_subset (c : Chart t w) {j : ℕ} (hj : j ≤ c.k)
    {x : Site t w} (hx : x ∈ c.X) :
    c.cell j x ⊆ c.X :=
  tile_sub c.hb (c.pos j) (pow_dvd_pow _ hj) hx

theorem ancestor_eq (c : Chart t w) {i j : ℕ} (hi : i ≤ c.k) (hij : i ≤ j)
    {x y : Site t w} (hx : x ∈ c.X) (hy : y ∈ c.cell i x) :
    c.cell j y = c.cell j x :=
  tile_eq_at_member c.hb (c.pos i) (pow_dvd_pow _ hi) (pow_dvd_pow _ hij) hx hy

theorem nested (c : Chart t w) {i j : ℕ} (hi : i ≤ c.k) (hij : i ≤ j)
    {x : Site t w} (hx : x ∈ c.X) : c.cell i x ⊆ c.cell j x := by
  intro y hy
  rw [← c.ancestor_eq hi hij hx hy]
  exact c.member_self (c.cell_subset hi hx hy)

theorem cell_dist (c : Chart t w) {j : ℕ} {x y : Site t w}
    (hx : x ∈ c.X) (hy : y ∈ c.cell j x) :
    siteMaxDist x y ≤ 2 * c.L ^ j := by
  have h := tile_dist c.hb (c.pos j) hx hy
  exact (show siteMaxDist x y ≤ siteDist x y by
    unfold siteMaxDist siteDist
    omega).trans h

theorem tile_mem (c : Chart t w) {j : ℕ} {x : Site t w} (hx : x ∈ c.X) :
    c.cell j x ∈ c.tiles j :=
  Finset.mem_image.mpr ⟨x, hx, rfl⟩

theorem tile_rep (c : Chart t w) {j : ℕ} {P : Finset (Site t w)}
    (hP : P ∈ c.tiles j) : ∃ x ∈ c.X, c.cell j x = P :=
  Finset.mem_image.mp hP

noncomputable def rep (c : Chart t w) (P : Finset (Site t w)) : Site t w :=
  if h : P.Nonempty then h.choose else c.a

theorem rep_mem (c : Chart t w) {j : ℕ} {P : Finset (Site t w)} (hP : P ∈ c.tiles j) :
    c.rep P ∈ P := by
  obtain ⟨x, hx, rfl⟩ := c.tile_rep hP
  have hn : (c.cell j x).Nonempty := ⟨x, c.member_self hx⟩
  rw [rep, dite_eq_left hn]
  exact hn.choose_spec

theorem tile_fiber (c : Chart t w) {j : ℕ} (hj : j ≤ c.k) {P : Finset (Site t w)}
    (hP : P ∈ c.tiles j) :
    c.X.filter (fun x => c.cell j x = P) = P := by
  obtain ⟨x, hx, rfl⟩ := c.tile_rep hP
  ext y
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hy, he⟩
    rw [← he]
    exact c.member_self hy
  · intro hy
    exact ⟨c.cell_subset hj hx hy, c.ancestor_eq hj le_rfl hx hy⟩

theorem pair_fiber (c : Chart t w) {j : ℕ} (hj : j ≤ c.k)
    {P : Finset (Site t w) × Finset (Site t w)} (hP : P ∈ c.tiles j ×ˢ c.tiles j) :
    (c.X ×ˢ c.X).filter (fun z => c.pairCell j z = P) = P.1 ×ˢ P.2 := by
  obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hP
  ext z
  constructor
  · intro hz
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp hz
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hm
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · rw [← c.tile_fiber hj h₁]
      exact Finset.mem_filter.mpr ⟨hx, congrArg Prod.fst he⟩
    · rw [← c.tile_fiber hj h₂]
      exact Finset.mem_filter.mpr ⟨hy, congrArg Prod.snd he⟩
  · intro hz
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hz
    rw [← c.tile_fiber hj h₁] at hx
    rw [← c.tile_fiber hj h₂] at hy
    obtain ⟨hx, hex⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy, hey⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, Prod.ext hex hey⟩

theorem sum_pairs {R : Type*} [AddCommMonoid R] (c : Chart t w)
    {j : ℕ} (hj : j ≤ c.k) (d : Finset (Site t w) × Finset (Site t w) → R)
    (G : Site t w × Site t w → R → R)
    :
    ∑ z ∈ c.X ×ˢ c.X, G z (d (c.pairCell j z)) =
      ∑ P ∈ c.tiles j ×ˢ c.tiles j, ∑ z ∈ P.1 ×ˢ P.2, G z (d P) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := c.pairCell j) (t := c.tiles j ×ˢ c.tiles j)
    (fun z hz => Finset.mem_product.mpr
      ⟨c.tile_mem (Finset.mem_product.mp hz).1, c.tile_mem (Finset.mem_product.mp hz).2⟩)]
  apply Finset.sum_congr rfl
  intro P hP
  rw [← c.pair_fiber hj hP]
  apply Finset.sum_congr rfl
  intro z hz
  rw [(Finset.mem_filter.mp hz).2]

end Chart

end SigmaModel.ScreenCommTwo
