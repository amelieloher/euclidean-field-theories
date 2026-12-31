module

public import Phi44Eps.Defs.Core.Kernels
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Superadditive functions of finite sets of sites

Paper `paper/phi44eps.tex`, line 4637 ("So the limit exists"). Let `f` be a translation invariant function of the finite subsets of `ℤ³` with `f(A) + f(B) ≤ f(A ∪ B)` for
disjoint `A` and `B`, and `f(A) ≤ K|A|`. Then `f(Q)/|Q|` converges for the boxes `Q = [-n,n]³`.

After subtraction of `f({0})|A|` the function is nonnegative and monotone. A box of side `2n+1` contains `k³` disjoint translates of the box of side `L = 2m+1`, with
`k = ⌊(2n+1)/L⌋`, and `kL/(2n+1) → 1`. So the limit is the supremum.

* `tendsto_box_of_superadditive`: the result.
-/

public section

open Finset Filter
open scoped Topology

namespace Phi44Eps.Proofs.Pressure

theorem card_box (n : ℕ) : (box n).card = (2 * n + 1) ^ 3 := by
  rw [box, Fintype.card_piFinset_const, Int.card_Icc]
  congr 1
  omega

private theorem mem_box {n : ℕ} {x : Site} : x ∈ box n ↔ ∀ i, -(n : ℤ) ≤ x i ∧ x i ≤ n := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]

/-- The centre of the subcube with the index `j`. -/
private def centre (n m : ℕ) (j : Fin 3 → ℕ) : Site := fun i => -(n : ℤ) + m + (2 * m + 1) * j i

private def tile (n m : ℕ) (j : Fin 3 → ℕ) : Finset Site := (box m).image (· + centre n m j)

private theorem mem_tile {n m : ℕ} {j : Fin 3 → ℕ} {x : Site} :
    x ∈ tile n m j ↔ ∀ i, -(n : ℤ) + (2 * m + 1) * j i ≤ x i ∧ x i ≤ -(n : ℤ) + 2 * m + (2 * m + 1) * j i := by
  simp only [tile, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    have := mem_box.1 hy i
    simp only [Pi.add_apply, centre]
    constructor <;> linarith [this.1, this.2]
  · intro h
    refine ⟨x - centre n m j, mem_box.2 fun i => ?_, sub_add_cancel _ _⟩
    have := h i
    simp only [Pi.sub_apply, centre]
    constructor <;> linarith [this.1, this.2]

private theorem tile_disjoint {n m : ℕ} {j j' : Fin 3 → ℕ} (h : j ≠ j') : Disjoint (tile n m j) (tile n m j') := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  refine h (funext fun i => ?_)
  obtain ⟨h1, h2⟩ := mem_tile.1 hx i
  obtain ⟨h3, h4⟩ := mem_tile.1 hx' i
  rcases lt_trichotomy (j i) (j' i) with hlt | heq | hlt
  · have : (j i : ℤ) + 1 ≤ j' i := by exact_mod_cast hlt
    nlinarith
  · exact heq
  · have : (j' i : ℤ) + 1 ≤ j i := by exact_mod_cast hlt
    nlinarith

private theorem tile_subset {n m k : ℕ} (hk : k * (2 * m + 1) ≤ 2 * n + 1) {j : Fin 3 → ℕ} (hj : ∀ i, j i < k) : tile n m j ⊆ box n := by
  intro x hx
  refine mem_box.2 fun i => ?_
  obtain ⟨h1, h2⟩ := mem_tile.1 hx i
  have h3 : (j i : ℤ) + 1 ≤ k := by exact_mod_cast hj i
  have h4 : (k : ℤ) * (2 * m + 1) ≤ 2 * n + 1 := by exact_mod_cast hk
  have h5 : (0 : ℤ) ≤ (2 * m + 1) * j i := by positivity
  constructor
  · linarith
  · nlinarith

section Superadditive

variable {f : Finset Site → ℝ}

private theorem nonneg_of_superadditive (h0 : f ∅ = 0) (h1 : ∀ x, 0 ≤ f {x}) (hadd : ∀ A B, Disjoint A B → f A + f B ≤ f (A ∪ B)) (A : Finset Site) :
    0 ≤ f A := by
  classical
  induction A using Finset.induction_on with
  | empty => exact h0.ge
  | insert x A hx ih =>
    have := hadd {x} A (Finset.disjoint_singleton_left.2 hx)
    rw [← Finset.insert_eq] at this
    linarith [h1 x]

private theorem sum_le_of_superadditive {ι : Type*} [DecidableEq ι] (h0 : f ∅ = 0) (hadd : ∀ A B, Disjoint A B → f A + f B ≤ f (A ∪ B)) (s : Finset ι)
    (T : ι → Finset Site) (hT : ∀ i j, i ≠ j → Disjoint (T i) (T j)) : ∑ i ∈ s, f (T i) ≤ f (s.biUnion T) := by
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.biUnion_insert]
    refine le_trans (by linarith) (hadd _ _ ?_)
    exact (Finset.disjoint_biUnion_right _ _ _).2 fun j hj => hT i j fun h => hi (h ▸ hj)

/-- A nonnegative superadditive invariant function: the box of side `2n+1` contains `k³` disjoint boxes of side `2m+1`. -/
private theorem tiling (h0 : f ∅ = 0) (hpos : ∀ A, 0 ≤ f A) (hadd : ∀ A B, Disjoint A B → f A + f B ≤ f (A ∪ B))
    (htr : ∀ (A : Finset Site) (a : Site), f (A.image (· + a)) = f A) {n m k : ℕ} (hk : k * (2 * m + 1) ≤ 2 * n + 1) :
    (k : ℝ) ^ 3 * f (box m) ≤ f (box n) := by
  classical
  set s : Finset (Fin 3 → ℕ) := Fintype.piFinset fun _ => Finset.range k with hs
  have h1 := sum_le_of_superadditive h0 hadd s (tile n m) fun _ _ => tile_disjoint
  have h2 : ∑ j ∈ s, f (tile n m j) = (k : ℝ) ^ 3 * f (box m) := by
    have h3 (j : Fin 3 → ℕ) : f (tile n m j) = f (box m) := htr (box m) (centre n m j)
    simp only [h3]
    rw [Finset.sum_const, hs, Fintype.card_piFinset_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow]
  have h3 : s.biUnion (tile n m) ⊆ box n := Finset.biUnion_subset.2 fun j hj =>
    tile_subset hk fun i => Finset.mem_range.1 (Fintype.mem_piFinset.1 hj i)
  have h4 := hadd _ _ (Finset.disjoint_sdiff (s := s.biUnion (tile n m)) (t := box n))
  rw [Finset.union_sdiff_of_subset h3] at h4
  linarith [hpos (box n \ s.biUnion (tile n m))]

private theorem tendsto_ratio (L : ℕ) (hL : 0 < L) : Tendsto (fun n : ℕ => (((2 * n + 1) / L : ℕ) : ℝ) * L / (2 * n + 1)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => 1 - (L : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 1) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (L : ℝ)).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun n => ?_) fun n => ?_
  · have h2 : (2 * n + 1 : ℝ) ≤ (((2 * n + 1) / L : ℕ) : ℝ) * L + L := by
      have h3 := Nat.div_add_mod (2 * n + 1) L
      have h4 := Nat.mod_lt (2 * n + 1) hL
      rw [mul_comm L] at h3
      have h5 : 2 * n + 1 ≤ (2 * n + 1) / L * L + L := by omega
      exact_mod_cast h5
    have hn : (0 : ℝ) < 2 * n + 1 := by positivity
    change 1 - (L : ℝ) * (1 / ((n : ℝ) + 1)) ≤ _
    rw [le_div_iff₀ hn]
    have h6 : 1 ≤ 1 / ((n : ℝ) + 1) * (2 * n + 1) := by
      rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hL' : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h6 hL']
  · have h2 : (((2 * n + 1) / L : ℕ) : ℝ) * L ≤ 2 * n + 1 := by exact_mod_cast Nat.div_mul_le_self (2 * n + 1) L
    exact div_le_one_of_le₀ h2 (by positivity)

private theorem tendsto_box_of_nonneg (h0 : f ∅ = 0) (hpos : ∀ A, 0 ≤ f A) (hadd : ∀ A B, Disjoint A B → f A + f B ≤ f (A ∪ B))
    (htr : ∀ (A : Finset Site) (a : Site), f (A.image (· + a)) = f A) {K : ℝ} (hK : ∀ A, f A ≤ K * A.card) :
    ∃ p, Tendsto (fun n => ((box n).card : ℝ)⁻¹ * f (box n)) atTop (𝓝 p) := by
  set u : ℕ → ℝ := fun n => ((box n).card : ℝ)⁻¹ * f (box n) with hu
  have hc (n : ℕ) : ((box n).card : ℝ) = (2 * n + 1) ^ 3 := by rw [card_box]; push_cast; ring
  have hcpos (n : ℕ) : (0 : ℝ) < (box n).card := by rw [hc]; positivity
  have hub (n : ℕ) : u n ≤ K := by
    rw [hu]
    dsimp only
    rw [inv_mul_le_iff₀ (hcpos n), mul_comm]
    exact hK _
  have hbdd : BddAbove (Set.range u) := ⟨K, by rintro _ ⟨n, rfl⟩; exact hub n⟩
  refine ⟨⨆ n, u n, tendsto_order.2 ⟨fun a ha => ?_, fun a ha => .of_forall fun n => (le_ciSup hbdd n).trans_lt ha⟩⟩
  obtain ⟨m, hm⟩ := exists_lt_of_lt_ciSup ha
  have h1 := ((tendsto_ratio (2 * m + 1) (by omega)).pow 3).mul_const (u m)
  rw [one_pow, one_mul] at h1
  filter_upwards [h1.eventually_const_lt hm] with n hn
  refine hn.trans_le ?_
  have h2 := tiling h0 hpos hadd htr (Nat.div_mul_le_self (2 * n + 1) (2 * m + 1))
  have e1 : u n = f (box n) / (2 * n + 1) ^ 3 := by rw [hu]; dsimp only; rw [hc, inv_mul_eq_div]
  have e2 : u m = f (box m) / (2 * m + 1) ^ 3 := by rw [hu]; dsimp only; rw [hc, inv_mul_eq_div]
  rw [e1, e2, le_div_iff₀ (by positivity)]
  refine le_of_eq_of_le ?_ h2
  push_cast
  have hn0 : (2 * n + 1 : ℝ) ≠ 0 := by positivity
  have hm0 : (2 * m + 1 : ℝ) ≠ 0 := by positivity
  field_simp

/-- A translation invariant superadditive function of finite sets of sites, at most `K|A|`, has a limit per site along the boxes. -/
theorem tendsto_box_of_superadditive (h0 : f ∅ = 0) (hadd : ∀ A B, Disjoint A B → f A + f B ≤ f (A ∪ B))
    (htr : ∀ (A : Finset Site) (a : Site), f (A.image (· + a)) = f A) {K : ℝ} (hK : ∀ A, f A ≤ K * A.card) :
    ∃ p, Tendsto (fun n => ((box n).card : ℝ)⁻¹ * f (box n)) atTop (𝓝 p) := by
  classical
  have hadd' : ∀ A B : Finset Site, Disjoint A B → (f A - f {0} * A.card) + (f B - f {0} * B.card) ≤ f (A ∪ B) - f {0} * (A ∪ B).card := fun A B h => by
    rw [Finset.card_union_of_disjoint h]
    push_cast
    linarith [hadd A B h]
  have h0' : f ∅ - f {0} * (∅ : Finset Site).card = 0 := by simp [h0]
  have h1' (x : Site) : 0 ≤ f {x} - f {0} * ({x} : Finset Site).card := by
    have := htr {0} x
    rw [Finset.image_singleton, zero_add] at this
    simp [this]
  obtain ⟨p, hp⟩ := tendsto_box_of_nonneg (f := fun A => f A - f {0} * A.card) (K := K - f {0}) h0' (nonneg_of_superadditive h0' h1' hadd') hadd'
    (fun A a => by rw [htr, Finset.card_image_of_injective _ (add_left_injective a)]) fun A => by linarith [hK A]
  refine ⟨p + f {0}, (hp.add_const (f {0})).congr fun n => ?_⟩
  have hc : ((box n).card : ℝ) ≠ 0 := by rw [card_box]; positivity
  field_simp
  ring

end Superadditive

end Phi44Eps.Proofs.Pressure
