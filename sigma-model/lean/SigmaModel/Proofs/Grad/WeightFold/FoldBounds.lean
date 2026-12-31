module

public import SigmaModel.Statements.Grad.Weights
import SigmaModel.Proofs.Tools.Kernels.Folding
import SigmaModel.Proofs.Pred.ShortestLift.Bounds
import SigmaModel.Proofs.Obs.Loads.Distance
import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry

/-!
# `GradWeightFoldBounds` (P2:L3219–3220, L3297)
A plane kernel close to a kernel with unit row sums and an exponential row bound has,
after folding, a weighted absolute row bound and row mass between `3/4` and `5/4`.
-/

public section

open SigmaModel.Compact SigmaModel.Grad SigmaModel.Pred

namespace SigmaModel

namespace GradWeightFoldBounds

private theorem cutWeight_le_one (R : ℕ) (x : Lattice) : gradCutWeight R x ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos
    (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by norm_num)

/-- The exponential mass of the lattice, seen from any point. -/
private theorem hasSum_shifted {a : ℝ} (ha : 0 < a) (x : Lattice) :
    HasSum (fun y : Lattice => Real.exp (-a * stepNorm (x - y)))
      (∑' z : Lattice, Real.exp (-a * stepNorm z)) :=
  (Equiv.subLeft x).hasSum_iff.mpr (Pred.ShortestLift.summable_stepNorm_exp ha).hasSum

/-- The smallness of the factor `L ^ (-1/4)` for large `L`. -/
private theorem small_factor {M : ℝ} (hM : 0 ≤ M) {L : ℕ} (hL : 1 ≤ L)
    (h : (4 * M) ^ 4 ≤ (L : ℝ)) : (L : ℝ) ^ (-(1 / 4 : ℝ)) * M ≤ 1 / 4 := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hr : 4 * M ≤ (L : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) h (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    have h2 : ((4 * M) ^ 4) ^ (1 / 4 : ℝ) = 4 * M := by
      have h3 := Real.pow_rpow_inv_natCast (show (0 : ℝ) ≤ 4 * M by positivity)
        (show 4 ≠ 0 by norm_num)
      simpa only [Nat.cast_ofNat, one_div] using h3
    rwa [h2] at h1
  have hp : 0 < (L : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hL0 _
  rw [Real.rpow_neg hL0.le, inv_mul_le_iff₀ hp]
  linarith

/-- The estimates for one row of the plane kernel. -/
private theorem plane_row {s B ε : ℝ} (hs : 0 < s) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (x : Lattice) (w v c : Lattice → ℝ)
    (hc1 : ∀ y, c y ≤ 1)
    (hv1 : HasSum v 1)
    (hvs : Summable (fun y => Real.exp (s * stepNorm (x - y)) * |v y|))
    (hvB : (∑' y, Real.exp (s * stepNorm (x - y)) * |v y|) ≤ B)
    (hd : ∀ y, |w y - v y| ≤ ε * c y * Real.exp (-s * stepNorm (x - y))) :
    (Summable (fun y => Real.exp (s / 2 * stepNorm (x - y)) * ‖w y‖) ∧
      (∑' y, Real.exp (s / 2 * stepNorm (x - y)) * ‖w y‖) ≤
        B + ∑' z : Lattice, Real.exp (-(s / 2) * stepNorm z)) ∧
    Summable (fun y => ‖w y‖) ∧
    |(∑' y, w y) - 1| ≤ ε * ∑' z : Lattice, Real.exp (-(s / 2) * stepNorm z) := by
  have hs2 : 0 < s / 2 := by positivity
  have hm := hasSum_shifted hs2 x
  have hdiff (y : Lattice) : |w y - v y| ≤ ε * Real.exp (-s * stepNorm (x - y)) := by
    refine (hd y).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
    exact mul_le_of_le_one_right hε (hc1 y)
  have hle (y : Lattice) : Real.exp (s / 2 * stepNorm (x - y)) * ‖w y‖ ≤
      Real.exp (s * stepNorm (x - y)) * |v y| + Real.exp (-(s / 2) * stepNorm (x - y)) := by
    have hn : (0 : ℝ) ≤ stepNorm (x - y) := Nat.cast_nonneg _
    have hw : |w y| ≤ |v y| + Real.exp (-s * stepNorm (x - y)) := by
      have h1 := abs_add_le (v y) (w y - v y)
      rw [add_sub_cancel] at h1
      have h2 : ε * Real.exp (-s * stepNorm (x - y)) ≤ Real.exp (-s * stepNorm (x - y)) :=
        mul_le_of_le_one_left (Real.exp_nonneg _) hε1
      linarith [hdiff y]
    rw [Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left hw (Real.exp_nonneg _)).trans ?_
    rw [mul_add, ← Real.exp_add]
    refine add_le_add (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) (le_of_eq ?_)
    · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hn)
    · congr 1
      ring
  have hsum := hvs.add hm.summable
  have hws := hsum.of_nonneg_of_le (fun y => by positivity) hle
  have hw : Summable (fun y => ‖w y‖) :=
    hws.of_nonneg_of_le (fun _ => norm_nonneg _) fun y =>
      le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))
  refine ⟨⟨hws, (hws.tsum_le_tsum hle hsum).trans ?_⟩, hw, ?_⟩
  · rw [hvs.tsum_add hm.summable, hm.tsum_eq]
    exact add_le_add hvB le_rfl
  · have h := hw.of_norm.hasSum.sub hv1
    have hb (y : Lattice) : ‖w y - v y‖ ≤ ε * Real.exp (-(s / 2) * stepNorm (x - y)) := by
      refine (hdiff y).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hε)
      exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    rw [← h.tsum_eq, ← Real.norm_eq_abs]
    exact tsum_of_norm_bounded (hm.mul_left ε) hb

private theorem torus_dist (R : ℕ) [NeZero R] (x : Site R R) (y : Lattice) :
    siteDist x ((Periods.square R R).proj y) ≤
      stepNorm ((Periods.square R R).lift x - y) := by
  have h : siteDist x ((Periods.square R R).proj y) ≤
      stepNorm (y - (Periods.square R R).lift x) :=
    Bg.PathGeometry.dist_le_of_reduce x ((Periods.square R R).proj y)
      (y - (Periods.square R R).lift x)
      (show (Periods.square R R).proj (y - (Periods.square R R).lift x) =
          (Periods.square R R).proj y - x by rw [map_sub, (Periods.square R R).proj_lift])
  rwa [← ObsLoads.stepNorm_neg, neg_sub] at h

end GradWeightFoldBounds

open GradWeightFoldBounds in
theorem GradWeightFoldBounds.proof : GradWeightFoldBounds.Stmt := by
  intro s B hs hB
  let M := ∑' z : Lattice, Real.exp (-(s / 2) * stepNorm z)
  have hM : 0 ≤ M := tsum_nonneg fun _ => Real.exp_nonneg _
  refine ⟨s / 2, B + M, by positivity, by positivity,
    max 2 ⌈(4 * M) ^ 4⌉₊, le_max_left _ _, ?_⟩
  intro L hL R hR W Wb hWb hd
  have : NeZero R := ⟨by omega⟩
  intro x
  have hL1 : 1 ≤ L := le_trans (by omega) (le_trans (le_max_left _ _) hL)
  have hLM : (4 * M) ^ 4 ≤ (L : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hL)
  have hε : 0 ≤ (L : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hε1 : (L : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hL1) (by norm_num)
  let x' := (Periods.square R R).lift x
  obtain ⟨hrow, hsum, hmass⟩ := plane_row hs hε hε1 x' (W x') (Wb x')
    (fun _ => gradCutWeight R x') (fun _ => cutWeight_le_one R x')
    (hWb x').1 (hWb x').2.1 (hWb x').2.2 (hd x')
  constructor
  · have h := (Tools.fold_weighted_row_bound (a := s / 2) (Periods.square R R).lift
      (Periods.square R R).proj W (fun a b => (stepNorm (a - b) : ℝ))
      (fun a b => (siteDist a b : ℝ)) x
      (fun y => mul_le_mul_of_nonneg_left (by exact_mod_cast torus_dist R x y)
        (by positivity)) hrow).2
    rw [tsum_fintype] at h
    exact h
  · have h := Tools.fold_row_hasSum (Periods.square R R).lift (Periods.square R R).proj
      W x hsum
    have he : rowMass (planeFold R W) x = ∑' y, W x' y := (hasSum_fintype _).unique h
    have hsmall := small_factor hM hL1 hLM
    have hb := abs_le.mp (hmass.trans hsmall)
    rw [he]
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

end SigmaModel
