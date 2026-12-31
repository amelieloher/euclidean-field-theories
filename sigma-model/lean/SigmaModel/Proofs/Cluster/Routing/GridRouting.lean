module

public import SigmaModel.Statements.Cluster.Local
public import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths
import Mathlib.Tactic.FinCases

/-!
# ScreenGridRouting
The full periodic grid and the factor-two detour bound of L6155.
-/

public section

namespace SigmaModel

namespace ScreenRouting

open Bg.PathGeometry

variable {t w S : ℕ}

theorem grid_mem [NeZero t] [NeZero w] {o x : Site t w} :
    x ∈ screenGrid o S Finset.univ ↔ onScreenGrid o S x := by
  simp [screenGrid]

theorem valMinAbs_mod_zero_iff [NeZero t] {z : ZMod t} (h : S ∣ t) :
    z.valMinAbs % (S : ℤ) = 0 ↔ z.val % S = 0 := by
  have hd : (S : ℤ) ∣ (t : ℤ) := Int.natCast_dvd_natCast.mpr h
  have he : ((z.val : ℤ) - (t : ℤ)) % S = (z.val : ℤ) % S := by
    rw [Int.sub_emod, Int.emod_eq_zero_of_dvd hd, sub_zero, Int.emod_emod]
  rw [ZMod.valMinAbs_def_pos]
  split_ifs <;> simp only [he, ← Int.natCast_mod, Int.natCast_eq_zero]

private def gap {n : ℕ} (x y : ZMod n) : ℕ := (x - y).valMinAbs.natAbs

private theorem gap_comm {n : ℕ} (x y : ZMod n) : gap x y = gap y x := by
  rw [gap, gap, ← ZMod.natAbs_valMinAbs_neg, neg_sub]

private theorem gap_tri {n : ℕ} (x y z : ZMod n) : gap x z ≤ gap x y + gap y z := by
  unfold gap
  rw [← sub_add_sub_cancel x y z]
  exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)

private theorem gap_cast_le {n : ℕ} [NeZero n] (x y : ZMod n) (j : ℤ)
    (h : (j : ZMod n) = x - y) : gap x y ≤ j.natAbs :=
  ZMod.natAbs_min_of_le_div_two n _ j (by rw [ZMod.coe_valMinAbs, h])
    (ZMod.natAbs_valMinAbs_le _)

private theorem gap_one {n : ℕ} [NeZero n] (hn : 1 < n) (x : ZMod n) :
    gap x (x + 1) = 1 := by
  rw [gap_comm, gap, add_sub_cancel_left]
  have h := Bg.PathGeometry.centered_cast (n := n) 1 (Or.inr ⟨by omega, by omega⟩)
  simpa using congrArg Int.natAbs h

private theorem nearest_line {n : ℕ} [NeZero n] (hS : 0 < S) (hd : S ∣ n) (x o : ZMod n) :
    ∃ z : ZMod n, (z - o).valMinAbs % (S : ℤ) = 0 ∧ 2 * gap x z ≤ S := by
  let : NeZero S := ⟨hS.ne'⟩
  let r := ((↑(x - o).val : ZMod S)).valMinAbs
  let z := x - (r : ZMod n)
  have hr : (r : ZMod S) = (↑(x - o).val : ZMod S) := ZMod.coe_valMinAbs _
  refine ⟨z, ?_, ?_⟩
  · apply Int.emod_eq_zero_of_dvd
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    let k : ℤ := (x - o).val - r
    have hk : (k : ZMod n) = z - o := by
      simp only [k, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, z]
      abel
    have hdn : (n : ℤ) ∣ (z - o).valMinAbs - k := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, ZMod.coe_valMinAbs, hk, sub_self]
    have hdk := (Int.natCast_dvd_natCast.mpr hd).trans hdn
    have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hdk
    rw [Int.cast_sub, sub_eq_zero] at he
    rw [he]
    simp [k, hr]
  · have hr' := ZMod.natAbs_valMinAbs_le (↑(x - o).val : ZMod S)
    have hg := gap_cast_le x z r (by simp [z])
    omega

private theorem distinct_lines {n : ℕ} [NeZero n] (hd : S ∣ n)
    {x y o : ZMod n} (hx : (x - o).valMinAbs % (S : ℤ) = 0)
    (hy : (y - o).valMinAbs % (S : ℤ) = 0) (hne : x ≠ y) : S ≤ gap x y := by
  have hg : 0 < gap x y := by
    by_contra! h
    apply hne
    simpa [gap, Int.natAbs_eq_zero, ZMod.valMinAbs_eq_zero, sub_eq_zero] using
      (show gap x y = 0 by omega)
  apply Nat.le_of_dvd hg
  rw [gap, ← Int.natAbs_natCast S, Int.natAbs_dvd_natAbs]
  have he : (n : ℤ) ∣ (x - y).valMinAbs - ((x - o).valMinAbs - (y - o).valMinAbs) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    abel
  have hs := (Int.natCast_dvd_natCast.mpr hd).trans he
  have ha := dvd_add hs
    (dvd_sub (Int.dvd_of_emod_eq_zero hx) (Int.dvd_of_emod_eq_zero hy))
  simpa using ha

private structure GridPath (o : Site t w) (S : ℕ) (x y : Site t w) where
  length : ℕ
  vertex : ℕ → Site t w
  first : vertex 0 = x
  last : vertex length = y
  onGrid : ∀ j ≤ length, onScreenGrid o S (vertex j)
  next : ∀ j < length, siteDist (vertex j) (vertex (j + 1)) = 1

private def GridPath.append {o : Site t w} {x y z : Site t w}
    (p : GridPath o S x y) (q : GridPath o S y z) : GridPath o S x z where
  length := p.length + q.length
  vertex j := if j ≤ p.length then p.vertex j else q.vertex (j - p.length)
  first := by simp [p.first]
  last := by
    split_ifs with h
    · have hq : q.length = 0 := by omega
      have hp : p.length + q.length = p.length := by omega
      rw [hp, p.last, ← q.last, hq, q.first]
    · simpa using q.last
  onGrid j hj := by
    split_ifs with h
    · exact p.onGrid j h
    · exact q.onGrid _ (by omega)
  next j hj := by
    by_cases h : j < p.length
    · simpa [Nat.le_of_lt h, h] using p.next j h
    · have hj' : j - p.length < q.length := by omega
      have hsub : j + 1 - p.length = j - p.length + 1 := by omega
      by_cases he : j = p.length
      · subst j
        simpa [p.last, q.first, hsub] using q.next 0 (by omega)
      · simpa [show ¬j ≤ p.length by omega, show ¬j + 1 ≤ p.length by omega, hsub]
          using q.next _ hj'

private def GridPath.swap {o : Site t w} {x y : Site t w}
    (p : GridPath o S x y) : GridPath o.swap S x.swap y.swap where
  length := p.length
  vertex j := (p.vertex j).swap
  first := congrArg Prod.swap p.first
  last := congrArg Prod.swap p.last
  onGrid j hj := (p.onGrid j hj).symm
  next j hj := by simpa [siteDist, Nat.add_comm] using p.next j hj

private def GridPath.reverse {o : Site t w} {x y : Site t w}
    (p : GridPath o S x y) : GridPath o S y x where
  length := p.length
  vertex j := p.vertex (p.length - j)
  first := by simpa using p.last
  last := by simpa using p.first
  onGrid j _ := p.onGrid _ (Nat.sub_le ..)
  next j hj := by
    rw [dist_comm, show p.length - j = p.length - (j + 1) + 1 by omega]
    exact p.next _ (by omega)

private def directedOffset (d : ℤ) (j : ℕ) : ℤ := if 0 ≤ d then j else -(j : ℤ)

private theorem directedOffset_end (d : ℤ) : directedOffset d d.natAbs = d := by
  unfold directedOffset
  split <;> omega

private def horizontal [NeZero t] (ht : 1 < t) (o : Site t w) (x y : ZMod t)
    (c : ZMod w) (hc : (c - o.2).valMinAbs % (S : ℤ) = 0) :
    GridPath o S (x, c) (y, c) where
  length := gap x y
  vertex j := (x + (directedOffset (y - x).valMinAbs j : ZMod t), c)
  first := by simp [directedOffset]
  last := by
    rw [gap_comm, gap, directedOffset_end, ZMod.coe_valMinAbs]
    simp
  onGrid _ _ := Or.inr hc
  next j _ := by
    change gap _ _ + (c - c).valMinAbs.natAbs = 1
    simp only [sub_self, ZMod.valMinAbs_zero, Int.natAbs_zero, add_zero]
    unfold directedOffset
    split_ifs with h
    · push_cast
      rw [← add_assoc, gap_one ht]
    · push_cast
      rw [gap_comm]
      convert gap_one ht (x + -((j : ZMod t) + 1)) using 2; abel

private def vertical [NeZero w] (hw : 1 < w) (o : Site t w) (c : ZMod t)
    (x y : ZMod w) (hc : (c - o.1).valMinAbs % (S : ℤ) = 0) :
    GridPath o S (c, x) (c, y) :=
  (horizontal hw o.swap x y c hc).swap

private theorem parallel [NeZero t] [NeZero w] (hS : 0 < S) (ht : 1 < t) (hw : 1 < w)
    (hd : S ∣ t) (he : S ∣ w) (o x y : Site t w)
    (hx : (x.2 - o.2).valMinAbs % (S : ℤ) = 0)
    (hy : (y.2 - o.2).valMinAbs % (S : ℤ) = 0) :
    ∃ p : GridPath o S x y, p.length ≤ 2 * siteDist x y := by
  rcases x with ⟨x₁, x₂⟩
  rcases y with ⟨y₁, y₂⟩
  change (x₂ - o.2).valMinAbs % (S : ℤ) = 0 at hx
  change (y₂ - o.2).valMinAbs % (S : ℤ) = 0 at hy
  by_cases h : x₂ = y₂
  · subst y₂
    refine ⟨horizontal ht o x₁ y₁ x₂ hx, ?_⟩
    change gap x₁ y₁ ≤ 2 * (gap x₁ y₁ + gap x₂ x₂)
    omega
  obtain ⟨z, hz, hnear⟩ := nearest_line hS hd x₁ o.1
  refine ⟨((horizontal ht o x₁ z x₂ hx).append (vertical hw o z x₂ y₂ hz)).append
    (horizontal ht o z y₁ y₂ hy), ?_⟩
  change gap x₁ z + gap x₂ y₂ + gap z y₁ ≤ 2 * (gap x₁ y₁ + gap x₂ y₂)
  have hfar := distinct_lines he hx hy h
  have htri := gap_tri z x₁ y₁
  rw [gap_comm z x₁] at htri
  omega

private theorem perpendicular [NeZero t] [NeZero w] (ht : 1 < t) (hw : 1 < w)
    (o x y : Site t w) (hx : (x.2 - o.2).valMinAbs % (S : ℤ) = 0)
    (hy : (y.1 - o.1).valMinAbs % (S : ℤ) = 0) :
    ∃ p : GridPath o S x y, p.length ≤ 2 * siteDist x y := by
  refine ⟨(horizontal ht o x.1 y.1 x.2 hx).append (vertical hw o y.1 x.2 y.2 hy), ?_⟩
  change gap x.1 y.1 + gap x.2 y.2 ≤ 2 * (gap x.1 y.1 + gap x.2 y.2)
  omega

end ScreenRouting

open ScreenRouting in
theorem ScreenGridRouting.proof : ScreenGridRouting.Stmt := by
  intro a b t w S _ _ hT o
  dsimp only
  intro x hx y hy
  rw [grid_mem] at hx hy
  obtain ⟨hS, ha, hb, rfl, rfl⟩ := hT
  have ht : 1 < a * S := by nlinarith
  have hw : 1 < b * S := by nlinarith
  have hd : S ∣ a * S := dvd_mul_left ..
  have he : S ∣ b * S := dvd_mul_left ..
  have hpath : ∃ p : GridPath o S x y, p.length ≤ 2 * siteDist x y := by
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · obtain ⟨p, hp⟩ := parallel hS hw ht he hd o.swap x.swap y.swap hx hy
      refine ⟨p.swap, ?_⟩
      change p.length ≤ _
      simpa [siteDist, add_comm] using hp
    · obtain ⟨p, hp⟩ := perpendicular ht hw o y x hy hx
      refine ⟨p.reverse, ?_⟩
      change p.length ≤ _
      rwa [Bg.PathGeometry.dist_comm]
    · exact perpendicular ht hw o x y hx hy
    · exact parallel hS ht hw hd he o x y hx hy
  obtain ⟨p, hp⟩ := hpath
  exact ⟨p.length, fun j => p.vertex j, hp, p.first, p.last,
    fun j => grid_mem.mpr (p.onGrid j (Nat.le_of_lt_succ j.isLt)),
    fun j => p.next j j.isLt⟩

end SigmaModel
