module

public import SigmaModel.Statements.Pred.Prediction
import SigmaModel.Proofs.Compact.GridFacts.Intervals
import SigmaModel.Proofs.Obs.Loads.Distance
import Mathlib.Tactic.FinCases

/-! Cut-grid geometry used for prediction columns, P2:L2355–2369, L2433. -/

public section

namespace SigmaModel.Pred.Prediction

open Compact CompactGridFacts

private theorem axis_error (g : Grid) (hg : g.Legal) (x : ℤ) :
    let q := x / (g.fine : ℤ)
    let i := axisIndex g.L g.remainder (x % (g.fine : ℤ)).toNat
    let e := x - (g.L : ℤ) * g.liftAxis x - q * g.remainder
    (min i g.remainder : ℤ) ≤ e ∧
      e < (min (i + 1) g.remainder : ℤ) + g.L := by
  dsimp only
  have hf : (0 : ℤ) < g.fine := by exact_mod_cast NeZero.pos g.fine
  have hmod := Int.emod_nonneg x hf.ne'
  have hi := axisIndex_interval (L := g.L) (r := g.remainder)
    (x := (x % (g.fine : ℤ)).toNat) (by have := hg.2.1; omega)
  have he : (g.fine : ℤ) = (g.L : ℤ) * g.coarse + g.remainder := by
    have h := hg.2.2.1
    unfold Grid.remainder
    omega
  have h₁ : (axisStart g.L g.remainder
      (axisIndex g.L g.remainder (x % (g.fine : ℤ)).toNat) : ℤ) ≤
      x % (g.fine : ℤ) := by
    have h : (↑(axisStart g.L g.remainder (axisIndex g.L g.remainder
      (x % (g.fine : ℤ)).toNat)) : ℤ) ≤ ↑((x % (g.fine : ℤ)).toNat) := by exact_mod_cast hi.1
    rwa [Int.toNat_of_nonneg hmod] at h
  have h₂ : x % (g.fine : ℤ) < (axisStart g.L g.remainder
      (axisIndex g.L g.remainder (x % (g.fine : ℤ)).toNat + 1) : ℤ) := by
    have h : (↑((x % (g.fine : ℤ)).toNat) : ℤ) < ↑(axisStart g.L g.remainder
      (axisIndex g.L g.remainder (x % (g.fine : ℤ)).toNat + 1)) := by exact_mod_cast hi.2
    rwa [Int.toNat_of_nonneg hmod] at h
  rw [Grid.liftAxis]
  simp only [axisStart, Nat.cast_add, Nat.cast_mul] at h₁ h₂
  have hd : x / (g.fine : ℤ) * ((g.L : ℤ)*g.coarse+g.remainder) +
      x % (g.fine : ℤ) = x := by
    rw [← he]
    exact Int.ediv_mul_add_emod x (g.fine : ℤ)
  push_cast at h₁ h₂
  constructor <;> nlinarith only [h₁,h₂,hd]

private theorem axis_ordered (g : Grid) (hg : g.Legal) (x y : ℤ) (h : y ≤ x) :
    (g.L : ℤ) * (g.liftAxis x - g.liftAxis y) ≤ x - y + g.L := by
  have hf : (0 : ℤ) < g.fine := by exact_mod_cast NeZero.pos g.fine
  have hq := Int.ediv_le_ediv hf h
  have hx := axis_error g hg x
  have hy := axis_error g hg y
  dsimp only at hx hy
  by_cases he : x / (g.fine : ℤ) = y / (g.fine : ℤ)
  · have hm : y % (g.fine : ℤ) ≤ x % (g.fine : ℤ) := by
      have hx := Int.ediv_mul_add_emod x (g.fine : ℤ)
      have hy := Int.ediv_mul_add_emod y (g.fine : ℤ)
      rw [he] at hx
      omega
    have hi : axisIndex g.L g.remainder (y % (g.fine : ℤ)).toNat ≤
        axisIndex g.L g.remainder (x % (g.fine : ℤ)).toNat := by
      by_contra hn
      have hx := axisIndex_interval (L := g.L) (r := g.remainder)
        (x := (x % (g.fine : ℤ)).toNat) (by have := hg.2.1; omega)
      have hy := axisIndex_interval (L := g.L) (r := g.remainder)
        (x := (y % (g.fine : ℤ)).toNat) (by have := hg.2.1; omega)
      have hs := (start_strict (L := g.L) (r := g.remainder)
        (by have := hg.2.1; omega)).monotone (show
          axisIndex g.L g.remainder (x % (g.fine : ℤ)).toNat + 1 ≤
          axisIndex g.L g.remainder (y % (g.fine : ℤ)).toNat by omega)
      omega
    have hm' : min (axisIndex g.L g.remainder (y % (g.fine : ℤ)).toNat + 1) g.remainder ≤
        min (axisIndex g.L g.remainder (x % (g.fine : ℤ)).toNat) g.remainder + 1 := by
      omega
    have hm'' : (min (axisIndex g.L g.remainder (y % (g.fine : ℤ)).toNat + 1)
        g.remainder : ℤ) ≤
        (min (axisIndex g.L g.remainder (x % (g.fine : ℤ)).toNat) g.remainder : ℤ) + 1 := by
      exact_mod_cast hm'
    rw [he] at hx
    nlinarith only [hx.1,hy.2,hm'']
  · have hq' : y / (g.fine : ℤ) + 1 ≤ x / (g.fine : ℤ) := by omega
    have hr := mul_le_mul_of_nonneg_right hq' (show (0 : ℤ) ≤ g.remainder by positivity)
    have hm : (min (axisIndex g.L g.remainder (y % (g.fine : ℤ)).toNat + 1)
        g.remainder : ℤ) ≤ g.remainder := by exact_mod_cast min_le_right _ _
    have hn : (0 : ℤ) ≤ min (axisIndex g.L g.remainder (x % (g.fine : ℤ)).toNat)
        g.remainder := by positivity
    have hn' : (0 : ℤ) ≤ min (axisIndex g.L g.remainder (x % (g.fine : ℤ)).toNat : ℤ)
        (g.remainder : ℤ) := le_min (by positivity) (by positivity)
    nlinarith only [hx.1,hy.2,hr,hm,hn']

/-- The coarse index is Lipschitz up to one interval per coordinate. -/
theorem liftIndex_distance (g : Grid) (hg : g.Legal) (x y : Lattice) :
    (g.L : ℝ) * stepNorm (g.liftIndex x - g.liftIndex y) ≤
      stepNorm (x - y) + 2 * g.L := by
  have H (u v : ℤ) : (g.L : ℤ) * |g.liftAxis u - g.liftAxis v| ≤
      |u - v| + g.L := by
    -- The lower estimate follows from monotonicity of the lifted index.
    have mono : Monotone g.liftAxis := by
      intro a b hab
      have hf : (0 : ℤ) < g.fine := by exact_mod_cast NeZero.pos g.fine
      have hd := Int.ediv_le_ediv hf hab
      have hidx (z : ℤ) : axisIndex g.L g.remainder (z % (g.fine : ℤ)).toNat <
          g.coarse := by
        apply axisIndex_lt hg
        have := Int.emod_lt_of_pos z hf
        omega
      by_cases he : a / (g.fine : ℤ) = b / (g.fine : ℤ)
      · have ha := Int.ediv_mul_add_emod a (g.fine : ℤ)
        have hb := Int.ediv_mul_add_emod b (g.fine : ℤ)
        have hm : (a % (g.fine : ℤ)).toNat ≤ (b % (g.fine : ℤ)).toNat := by
          rw [he] at ha
          omega
        have hi : Monotone (axisIndex g.L g.remainder) := by
          intro s t hst
          by_contra hn
          have hs := axisIndex_interval (L := g.L) (r := g.remainder) (x := s)
            (by have := hg.2.1; omega)
          have ht := axisIndex_interval (L := g.L) (r := g.remainder) (x := t)
            (by have := hg.2.1; omega)
          have hst' := (start_strict (L := g.L) (r := g.remainder)
            (by have := hg.2.1; omega)).monotone (show axisIndex g.L g.remainder t + 1 ≤
              axisIndex g.L g.remainder s by omega)
          omega
        unfold Grid.liftAxis
        rw [he]
        have hh : (axisIndex g.L g.remainder (a % (g.fine : ℤ)).toNat : ℤ) ≤
            axisIndex g.L g.remainder (b % (g.fine : ℤ)).toNat := by exact_mod_cast hi hm
        omega
      · have hh : a / (g.fine : ℤ) + 1 ≤ b / (g.fine : ℤ) := by omega
        have hmul := mul_le_mul_of_nonneg_right hh (show (0 : ℤ) ≤ g.coarse by positivity)
        have ha : (axisIndex g.L g.remainder (a % (g.fine : ℤ)).toNat : ℤ) < g.coarse :=
          by exact_mod_cast hidx a
        unfold Grid.liftAxis
        nlinarith only [hmul,ha, Nat.cast_nonneg (α := ℤ)
          (axisIndex g.L g.remainder (b % (g.fine : ℤ)).toNat)]
    rcases le_total v u with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr (mono h)), abs_of_nonneg (sub_nonneg.mpr h)]
      exact axis_ordered g hg u v h
    · rw [abs_of_nonpos (sub_nonpos.mpr (mono h)), abs_of_nonpos (sub_nonpos.mpr h),
        neg_sub, neg_sub]
      exact axis_ordered g hg v u h
  have h₀ := H (x 0) (y 0)
  have h₁ := H (x 1) (y 1)
  have h : (g.L : ℤ) * (|(g.liftIndex x - g.liftIndex y) 0| +
      |(g.liftIndex x - g.liftIndex y) 1|) ≤
      |(x-y) 0| + |(x-y) 1| + 2 * g.L := by
    simp only [Grid.liftIndex, Pi.sub_apply]
    linarith
  simp only [← Int.natCast_natAbs] at h
  have hn : g.L * stepNorm (g.liftIndex x - g.liftIndex y) ≤
      stepNorm (x-y) + 2*g.L := by
    unfold stepNorm
    exact_mod_cast h
  exact_mod_cast hn

/-- Each lifted block has step diameter at most four times its base width. -/
theorem liftIndex_diameter (g : Grid) (hg : g.Legal) (x y : Lattice)
    (hxy : g.liftIndex x = g.liftIndex y) :
    (stepNorm (x-y) : ℝ) ≤ 4 * g.L := by
  have hL := hg.2.1
  have H (u v : ℤ) (h : g.liftAxis u = g.liftAxis v) :
      |u-v| ≤ 2 * (g.L : ℤ) := by
    have hf : (0 : ℤ) < g.fine := by exact_mod_cast NeZero.pos g.fine
    have hc : (0 : ℤ) < g.coarse := by exact_mod_cast NeZero.pos g.coarse
    have hidx (z : ℤ) : axisIndex g.L g.remainder (z % (g.fine : ℤ)).toNat <
        g.coarse := by
      apply axisIndex_lt hg
      have := Int.emod_lt_of_pos z hf
      omega
    have hq (z : ℤ) : g.liftAxis z / (g.coarse : ℤ) = z / (g.fine : ℤ) := by
      have hz : (axisIndex g.L g.remainder (z % (g.fine : ℤ)).toNat : ℤ) /
          (g.coarse : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast hidx z)
      rw [Grid.liftAxis,mul_comm (z / (g.fine : ℤ)),Int.mul_add_ediv_left _ _ hc.ne',hz,add_zero]
    have he : u / (g.fine : ℤ) = v / (g.fine : ℤ) := by rw [← hq, h, hq]
    have hu := axis_error g hg u
    have hv := axis_error g hg v
    dsimp only at hu hv
    have hi : axisIndex g.L g.remainder (u % (g.fine : ℤ)).toNat =
        axisIndex g.L g.remainder (v % (g.fine : ℤ)).toNat := by
      unfold Grid.liftAxis at h
      rw [he,add_right_inj] at h
      exact_mod_cast h
    rw [he,h,hi] at hu
    have hm : min (axisIndex g.L g.remainder (v % (g.fine : ℤ)).toNat + 1) g.remainder ≤
        min (axisIndex g.L g.remainder (v % (g.fine : ℤ)).toNat) g.remainder + 1 := by omega
    have hm' : (min (axisIndex g.L g.remainder (v % (g.fine : ℤ)).toNat + 1)
        g.remainder : ℤ) ≤
        (min (axisIndex g.L g.remainder (v % (g.fine : ℤ)).toNat) g.remainder : ℤ) + 1 := by
      exact_mod_cast hm
    rw [abs_le]
    constructor <;> omega
  have h₀ := H (x 0) (y 0) (congrFun hxy 0)
  have h₁ := H (x 1) (y 1) (congrFun hxy 1)
  have h : |x 0-y 0| + |x 1-y 1| ≤ 4 * (g.L : ℤ) := by omega
  simp only [← Int.natCast_natAbs] at h
  have hn : stepNorm (x-y) ≤ 4*g.L := by
    unfold stepNorm
    exact_mod_cast h
  exact_mod_cast hn

end SigmaModel.Pred.Prediction



