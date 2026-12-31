module

public import SigmaModel.Statements.Pred.Lift
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
public import SigmaModel.Proofs.Obs.Classes.SquareTorus
public import SigmaModel.Proofs.Obs.Loads.Distance

/-! # Strip transport for CutDivergence (P2:L2384–2390). -/

public section

namespace SigmaModel.CutDiv

open Compact SigmaModel.Pred Bg.PathGeometry ObsLoads

theorem cutDistance_le {R : ℕ} (x y : Site R R) :
    cutDistance x ≤ cutDistance y + siteDist x y := by
  have coord {a b : ZMod R} :
      a.valMinAbs.natAbs ≤ b.valMinAbs.natAbs + (a - b).valMinAbs.natAbs := by
    have h := (ZMod.natAbs_valMinAbs_add_le b (a - b)).trans (Int.natAbs_add_le _ _)
    rw [show b + (a - b) = a by abel] at h
    simpa [Nat.add_comm] using h
  unfold cutDistance
  simp only [siteDist, sub_zero, sub_self, ZMod.valMinAbs_zero, Int.natAbs_zero,
    add_zero, zero_add]
  have h₀ := coord (a := x.1) (b := y.1)
  have h₁ := coord (a := x.2) (b := y.2)
  omega

theorem stripWeight_nonneg {R L : ℕ} {α D : ℝ} (hD : 0 ≤ D) (x : Site R R) :
    0 ≤ stripWeight L α D x := by
  unfold stripWeight
  positivity

theorem stripWeight_le {R L : ℕ} {α D : ℝ} (hα : 0 ≤ α) (hD : 0 ≤ D)
    (hL : 1 ≤ L) (x y : Site R R) :
    stripWeight L α D x ≤ stripWeight L α D y *
      Real.exp (α * siteDist x y) := by
  have ht := cutDistance_le y x
  rw [dist_comm y x] at ht
  have hc : (cutDistance y : ℝ) ≤ cutDistance x + siteDist x y := by exact_mod_cast ht
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < L := by linarith
  have h₁ : -α * cutDistance x / L ≤ -α * cutDistance y / L + α * siteDist x y := by
    rw [div_le_iff₀ hLpos]
    have ha := mul_le_mul_of_nonneg_left hc hα
    have hb := mul_le_mul_of_nonneg_left hL' (show 0 ≤ α * siteDist x y by positivity)
    field_simp
    nlinarith
  have h₂ : -α * cutDistance x ≤ -α * cutDistance y + α * siteDist x y := by
    nlinarith [mul_le_mul_of_nonneg_left hc hα]
  unfold stripWeight
  rw [add_mul, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  exact add_le_add (Real.exp_le_exp.mpr h₁)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₂) hD)

theorem stripWeight_le_one_add {R L : ℕ} {α D : ℝ} (hα : 0 ≤ α) (hD : 0 ≤ D)
    (x : Site R R) : stripWeight L α D x ≤ 1 + D := by
  unfold stripWeight
  have h₁ : Real.exp (-α * cutDistance x / L) ≤ 1 := Real.exp_le_one_iff.mpr (by
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  have h₂ : Real.exp (-α * cutDistance x) ≤ 1 := Real.exp_le_one_iff.mpr (by
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))
  linarith [mul_le_mul_of_nonneg_left h₂ hD]

theorem proj_distance (R : ℕ) (x y : Lattice) :
    siteDist ((Periods.square R R).proj x) ((Periods.square R R).proj y) ≤
      stepNorm (y - x) := by
  rw [← SquareTorus.graphDist_eq]
  exact graphDist_le _ (map_sub _ _ _)

theorem lifted_strip_bound (g : Grid) (α A D rate : ℝ) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (K : Matrix g.X g.X ℝ) (hK : StripBound g.L α A D rate K 0) (x y : Lattice) :
    |shortestLift g.fine K x y| ≤
      A / g.L * stripWeight g.L α D ((Periods.square g.fine g.fine).proj x) *
        Real.exp (-rate * stepNorm (y - x)) := by
  let T := Periods.square g.fine g.fine
  have hdist : siteDist 0 (T.proj (y - x)) = siteDist (T.proj x) (T.proj y) := by
    rw [map_sub, dist_centered, dist_centered, sub_zero]
  unfold shortestLift
  change |if stepNorm (y-x) = siteDist 0 (T.proj (y-x)) then
    K (T.proj x) (T.proj y) / shortestCount g.fine (T.proj (y-x)) else 0| ≤ _
  split
  · rename_i he
    rw [hdist] at he
    rw [abs_div, he, abs_of_nonneg (Nat.cast_nonneg (α := ℝ)
      (shortestCount g.fine (T.proj (y - x))))]
    by_cases hc : shortestCount g.fine (T.proj (y-x)) = 0
    · rw [hc, Nat.cast_zero, div_zero]
      have := stripWeight_nonneg (L := g.L) (α := α) hD (T.proj x)
      positivity
    · have hc' : (1 : ℝ) ≤ shortestCount g.fine (T.proj (y-x)) := by
        exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hc)
      refine (div_le_self (abs_nonneg _) hc').trans ?_
      simpa only [Matrix.zero_apply, sub_zero] using hK (T.proj x) (T.proj y)
  · rw [abs_zero]
    have := stripWeight_nonneg (L := g.L) (α := α) hD (T.proj x)
    positivity

end SigmaModel.CutDiv
