module

public import SigmaModel.Statements.Del.RefinementPieces
import SigmaModel.Proofs.Stiff.GridStrip.BlockWeight
import SigmaModel.Proofs.Del.PairedReverse.Tools
import SigmaModel.Proofs.Del.ChildFaces.Faces

/-!
# DelRefinementEstimates: buffer geometry across a reverse step
The lifted coordinate of a parent stays near the fine point after rescaling, P2:L4408
and P2:L4467. The parent of the fine square of radius L*r lies in the parent square of radius r.
-/

public section

namespace SigmaModel.DelRefinementEstimates

open Compact Del GridStrip

private theorem start_excess_mono {g : Grid} (hg : g.Legal) :
    Monotone (fun m : ℤ => start g m - (g.L : ℤ)*m) := by
  apply monotone_int_of_le_succ
  intro m
  have hw := wd_eq g m
  simp only [start_add_one hg, mul_add, mul_one]
  omega

private theorem liftAxis_near {g : Grid} (hg : g.Legal) (p : ℤ) (r : ℕ) (s : ℤ)
    (hs₀ : -(g.L : ℤ)*r ≤ s) (hs₁ : s ≤ (g.L : ℤ)*r) :
    p-(r : ℤ) ≤ g.liftAxis (start g p+s) ∧ g.liftAxis (start g p+s) ≤ p+r := by
  let x := start g p+s
  let y := g.liftAxis x
  have h := liftAxis_start hg x
  change start g y ≤ x ∧ x < start g y + wd g y at h
  rw [← start_add_one hg] at h
  have hl : start g (p-r) ≤ x := by
    have hh := start_excess_mono hg (show p-(r : ℤ) ≤ p by omega)
    dsimp only at hh
    dsimp only [x]
    linarith [mul_sub (g.L : ℤ) p (r : ℤ)]
  have hu : x < start g (p+r+1) := by
    have hh := start_excess_mono hg (show p ≤ p+(r : ℤ)+1 by omega)
    have hL : (0 : ℤ) < g.L := by exact_mod_cast (show 0 < g.L by have := hg.2.1; omega)
    dsimp only at hh x ⊢
    linarith [mul_add (g.L : ℤ) p (r : ℤ), mul_add (g.L : ℤ) (p+(r : ℤ)) 1]
  have hl' := (start_strictMono hg).lt_iff_lt.mp (hl.trans_lt h.2)
  have hu' := (start_strictMono hg).lt_iff_lt.mp (h.1.trans_lt hu)
  change p-(r : ℤ) ≤ y ∧ y ≤ p+r
  omega

private theorem liftAxis_cast (g : Grid) (x : ℤ) :
    (g.liftAxis x : ZMod g.coarse) =
      (axisIndex g.L g.remainder (x : ZMod g.fine).val : ℕ) := by
  have hmod : (x % (g.fine : ℤ)).toNat = (x : ZMod g.fine).val := by
    rw [← ZMod.val_intCast, Int.toNat_natCast]
  simp [Grid.liftAxis, hmod]

private theorem start_val (g : Grid) (p : ZMod g.coarse) :
    start g (p.val : ℤ) = axisStart g.L g.remainder p.val := by
  have hp : (p.val : ℤ) < g.coarse := by exact_mod_cast p.val_lt
  rw [start, Int.ediv_eq_zero_of_lt (by positivity) hp,
    Int.emod_eq_of_lt (by positivity) hp, Int.toNat_natCast, zero_mul, zero_add]

private theorem parent_coord {g : Grid} (hg : g.Legal) (p : ZMod g.coarse) (r : ℕ)
    (x : ZMod g.fine)
    (hx : ∃ j < 2*(g.L*r)+1,
      x = (axisStart g.L g.remainder p.val : ZMod g.fine)-(g.L*r : ℕ)+j) :
    ∃ j < 2*r+1, (axisIndex g.L g.remainder x.val : ZMod g.coarse) = p-r+j := by
  obtain ⟨j, hj, hx⟩ := hx
  let s := (j : ℤ)-(g.L : ℤ)*r
  let z := start g (p.val : ℤ)+s
  have hz : (z : ZMod g.fine) = x := by
    simp only [z, s, start_val, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, hx,
      Nat.cast_mul]
    ring
  have hs₁ : s ≤ (g.L : ℤ)*r := by
    have hj' : (j : ℤ) ≤ 2*((g.L : ℤ)*r) := by
      exact_mod_cast (show j ≤ 2*(g.L*r) by omega)
    dsimp [s]
    omega
  have hs₀ : -(g.L : ℤ)*r ≤ s := by rw [neg_mul]; dsimp [s]; omega
  have h := liftAxis_near hg (p.val : ℤ) r s hs₀ hs₁
  let t := g.liftAxis z - (p.val : ℤ) + r
  have ht₀ : 0 ≤ t := by dsimp [t, z]; omega
  have ht₁ : t.toNat < 2*r+1 := by dsimp [t, z]; omega
  refine ⟨t.toNat, ht₁, ?_⟩
  have he : (t.toNat : ZMod g.coarse) = (t : ZMod g.coarse) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg ht₀]
  rw [← hz, ← liftAxis_cast, he]
  simp [t, Int.cast_add, Int.cast_sub]

/-- The parent map sends the fine square rescaled by L into the original parent square. -/
theorem parent_mem_ball {g : Grid} (hg : g.Legal) (o : g.Y) (r : ℕ)
    {x : g.X} (hx : x ∈ ball (refineCorner g o) (g.L*r)) :
    g.index x ∈ ball o r := by
  obtain ⟨h₀, h₁⟩ := DelPairedReverse.mem_ball_iff.mp hx
  rw [DelPairedReverse.mem_ball_iff]
  exact ⟨parent_coord hg o.1 r x.1 h₀, parent_coord hg o.2 r x.2 h₁⟩

/-- In physical coordinates the parent of a fine node differs from its scaled
position by a bounded number of coarse cells, even across the cut. -/
theorem parent_coord_near_point {g : Grid} (hg : g.Legal) (o : ZMod g.coarse)
    {h z : ℝ} (hh : 0 < h) {a : ℕ} (ha : a ≤ 1)
    (hroom : |z/h|+2 ≤ g.L*g.coarse) :
    let x := (axisStart g.L g.remainder o.val : ZMod g.fine)+((⌊z/h⌋ : ℤ) : ZMod g.fine)+a
    let y := (axisIndex g.L g.remainder x.val : ZMod g.coarse)
    ∃ p : ℤ, o+(p : ZMod g.coarse) = y ∧ |(p : ℝ)-z/(h*g.L)| ≤ 4 := by
  let m := ⌊z/h⌋+(a : ℤ)
  let x := start g (o.val : ℤ)+m
  let p := g.liftAxis x-(o.val : ℤ)
  have hL : 1 ≤ (g.L : ℝ) := by exact_mod_cast (show 1 ≤ g.L by have := hg.2.1; omega)
  have hzlo := Int.floor_le (z/h)
  have hzhi := Int.lt_floor_add_one (z/h)
  have ha' : (a : ℝ) ≤ 1 := by exact_mod_cast ha
  have herr : |(m : ℝ)-z/h| ≤ 1 := by
    rw [abs_le]
    dsimp [m]
    push_cast
    constructor <;> linarith only [hzlo, hzhi, ha', Nat.cast_nonneg (α := ℝ) a]
  have hm : |m| ≤ (g.L : ℤ)*g.coarse := by
    have ht := (abs_sub_abs_le_abs_sub (m : ℝ) (z/h)).trans herr
    exact_mod_cast (show |(m : ℝ)| ≤ (g.L : ℝ)*g.coarse by linarith only [ht, hroom])
  rw [abs_le] at hm
  have hm₀ : -(g.L : ℤ)*(g.coarse : ℤ) ≤ m := by rw [neg_mul]; exact hm.1
  obtain ⟨hl, hu⟩ := liftAxis_near hg (o.val : ℤ) g.coarse m hm₀ hm.2
  have hpc : |p| ≤ (g.coarse : ℤ) := by
    rw [abs_le]
    dsimp only [p, x]
    omega
  have hdist := (DelChildFaces.proof g hg).2.2 o.val x hpc
  change |x-start g o.val-g.L * p| ≤ 3*g.L at hdist
  have hdist' : |(m : ℝ)-(g.L : ℝ)*p| ≤ 3*g.L := by
    have h : x-start g o.val = m := by dsimp [x]; ring
    rw [h] at hdist
    exact_mod_cast hdist
  refine ⟨p, ?_, ?_⟩
  · have hy : (x : ZMod g.fine) =
        (axisStart g.L g.remainder o.val : ZMod g.fine)+((⌊z/h⌋ : ℤ) : ZMod g.fine)+a := by
      dsimp only [x, m]
      rw [start_val g o]
      push_cast
      ring
    rw [← hy, ← liftAxis_cast]
    dsimp [p]
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  · have hLpos : 0 < (g.L : ℝ) := by linarith
    have he : (p : ℝ)-z/(h*g.L) = ((g.L : ℝ)*p-z/h)/g.L := by
      field_simp [hLpos.ne']
    rw [he, abs_div, abs_of_pos hLpos, div_le_iff₀ hLpos]
    rw [abs_le] at herr hdist' ⊢
    constructor <;> linarith only [herr.1, herr.2, hdist'.1, hdist'.2, hL]

end SigmaModel.DelRefinementEstimates
