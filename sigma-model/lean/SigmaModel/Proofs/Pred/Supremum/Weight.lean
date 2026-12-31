module

public import SigmaModel.Statements.Pred.Inverse
public import SigmaModel.Proofs.Obs.Loads.Distance
public import SigmaModel.Proofs.Compact.GridFacts.Intervals

/-! Weight comparison for CutSupremum, P2:L2411–2418. -/

public section

namespace SigmaModel.PredSup

open SigmaModel.Pred SigmaModel.Compact
open ObsLoads

theorem weight_pos (L : ℕ) (a : ℝ) (z : Lattice) (H : ℝ) (x : Lattice) :
    0 < weight L a z H x := Real.exp_pos _

theorem weight_ge_one {L : ℕ} {a H : ℝ} (ha : 0 ≤ a) (hH : 0 ≤ H)
    (z x : Lattice) : 1 ≤ weight L a z H x := by
  unfold weight
  exact Real.one_le_exp (le_min hH (by positivity))

theorem weight_ratio {L : ℕ} {a : ℝ} (ha : 0 ≤ a) (z : Lattice) (H : ℝ)
    (x y : Lattice) :
    weight L a z H x / weight L a z H y ≤
      Real.exp (a * stepNorm (x-y) / L) := by
  have hn : (stepNorm (x-z) : ℝ) ≤ stepNorm (y-z) + stepNorm (x-y) := by
    have h := stepNorm_add_le (y-z) (x-y)
    rw [show y-z+(x-y) = x-z by abel] at h
    exact_mod_cast h
  have hp : 0 ≤ a * stepNorm (x-y) / L := by positivity
  have hm : a * stepNorm (x-z) / L ≤
      a * stepNorm (y-z) / L + a * stepNorm (x-y) / L := by
    rw [← add_div, ← mul_add]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn ha) (by positivity)
  unfold weight
  rw [← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  by_cases h : H ≤ a * stepNorm (y-z) / L
  · rw [min_eq_left h]
    linarith [min_le_left H (a * stepNorm (x-z) / L)]
  · rw [min_eq_right (le_of_not_ge h)]
    linarith [min_le_right H (a * stepNorm (x-z) / L)]

theorem liftIndex_diameter (g : Grid) (hg : g.Legal) (x y : Lattice)
    (h : g.liftIndex x = g.liftIndex y) : stepNorm (x-y) ≤ 2 * (g.L + 1) := by
  have hcoord (a b : ℤ) (he : g.liftAxis a = g.liftAxis b) :
      (a-b).natAbs ≤ g.L + 1 := by
    have hf : (0 : ℤ) < g.fine := by exact_mod_cast NeZero.pos g.fine
    have hc : (0 : ℤ) < g.coarse := by exact_mod_cast NeZero.pos g.coarse
    have hidx (t : ℤ) :
        axisIndex g.L g.remainder (t % (g.fine : ℤ)).toNat < g.coarse :=
      CompactGridFacts.axisIndex_lt hg (by
        have := Int.emod_nonneg t hf.ne'
        have := Int.emod_lt_of_pos t hf
        omega)
    have hdiv (t : ℤ) : g.liftAxis t / (g.coarse : ℤ) = t / (g.fine : ℤ) := by
      have ht : (axisIndex g.L g.remainder (t % (g.fine : ℤ)).toNat : ℤ) /
          (g.coarse : ℤ) = 0 :=
        Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast hidx t)
      rw [Grid.liftAxis, mul_comm (t / (g.fine : ℤ)), Int.mul_add_ediv_left _ _ hc.ne',
        ht, add_zero]
    have hq : a / (g.fine : ℤ) = b / (g.fine : ℤ) := by rw [← hdiv, he, hdiv]
    unfold Grid.liftAxis at he
    rw [hq, add_right_inj] at he
    have hi : axisIndex g.L g.remainder (a % (g.fine : ℤ)).toNat =
        axisIndex g.L g.remainder (b % (g.fine : ℤ)).toNat := by exact_mod_cast he
    have hL : 0 < g.L := by have := hg.2.1; omega
    have ha := CompactGridFacts.axisIndex_interval (r := g.remainder)
      (x := (a % (g.fine : ℤ)).toNat) hL
    have hb := CompactGridFacts.axisIndex_interval (r := g.remainder)
      (x := (b % (g.fine : ℤ)).toNat) hL
    rw [hi] at ha
    rw [CompactGridFacts.start_succ g] at ha hb
    have hw : g.width (axisIndex g.L g.remainder (b % (g.fine : ℤ)).toNat) ≤ g.L + 1 := by
      unfold Grid.width
      split <;> omega
    have hdiff : a - b = a % (g.fine : ℤ) - b % (g.fine : ℤ) := by
      have ht := Int.ediv_mul_add_emod a (g.fine : ℤ)
      have hu := Int.ediv_mul_add_emod b (g.fine : ℤ)
      rw [hq] at ht
      omega
    rw [hdiff]
    have := Int.emod_nonneg a hf.ne'
    have := Int.emod_nonneg b hf.ne'
    omega
  have h₀ := hcoord (x 0) (y 0) (congrFun h 0)
  have h₁ := hcoord (x 1) (y 1) (congrFun h 1)
  unfold stepNorm
  simp only [Pi.sub_apply]
  omega

end SigmaModel.PredSup
