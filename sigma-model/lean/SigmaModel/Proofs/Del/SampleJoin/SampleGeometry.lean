module

public import SigmaModel.Defs.Del.Refinement
public import SigmaModel.Proofs.Join.Cutoff.BoxShells
public import SigmaModel.Proofs.Moves.InitialSelectors.MixtureGeometry

/-!
# Local sample geometry for DelSampleJoin

The spatial coordinates and the nodal values of the affine interpolant are used
when transferring the paths in P2:L4482–4488 and P2:L4500–4519.
-/

public section

namespace SigmaModel.DelSampleJoin

open Compact Del

variable {R : ℕ} [NeZero R]

theorem affineField_nodePoint {h : ℝ} (hh : h ≠ 0) (o x : Site R R) (q : Spins R 3) :
    affineField h o q (nodePoint h o x) = (q x : Amb 3) := by
  have hx : nodePoint h o x 0 / h = ((x.1 - o.1).valMinAbs : ℝ) := by
    simp only [nodePoint, PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul]
    exact mul_div_cancel_left₀ _ hh
  have hy : nodePoint h o x 1 / h = ((x.2 - o.2).valMinAbs : ℝ) := by
    simp only [nodePoint, PiLp.smul_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, smul_eq_mul]
    exact mul_div_cancel_left₀ _ hh
  simp only [affineField, hx, hy, Int.floor_intCast, sub_self, add_zero, zero_le_one,
    ite_true, one_smul, zero_smul, sub_zero, ZMod.coe_valMinAbs]
  simpa only [Prod.fst_add, Prod.snd_add, add_sub_cancel_left, add_zero] using
    congrArg (fun z : Site R R => (q z : Amb 3)) (show o + (x.1 - o.1, x.2 - o.2) = x by
      ext <;> simp)

theorem norm_nodePoint_le_of_mem_ball {h : ℝ} (hh : 0 ≤ h) {o x : Site R R} {r : ℕ}
    (hx : x ∈ ball o r) : ‖nodePoint h o x‖ ≤ 2 * h * r := by
  have hcoord := (JoinCutoff.mem_ball_iff o x r).mp hx
  change max (x.1 - o.1).valMinAbs.natAbs (x.2 - o.2).valMinAbs.natAbs ≤ r at hcoord
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hcoord
  rw [nodePoint, norm_smul, Real.norm_of_nonneg hh]
  have h₁' : |((x.1 - o.1).valMinAbs : ℝ)| ≤ r := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast h₁
  have h₂' : |((x.2 - o.2).valMinAbs : ℝ)| ≤ r := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast h₂
  have hinner : ‖WithLp.toLp 2 (![((x.1 - o.1).valMinAbs : ℝ),
      ((x.2 - o.2).valMinAbs : ℝ)] : Fin 2 → ℝ)‖ ≤ 2 * (r : ℝ) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
    have h₁'' := (sq_le_sq₀ (abs_nonneg _) (Nat.cast_nonneg r)).mpr h₁'
    have h₂'' := (sq_le_sq₀ (abs_nonneg _) (Nat.cast_nonneg r)).mpr h₂'
    nlinarith only [h₁'', h₂'', sq_nonneg (r : ℝ)]
  calc
    _ ≤ h * (2 * (r : ℝ)) := mul_le_mul_of_nonneg_left hinner hh
    _ = _ := by ring

theorem mem_ball_of_norm_nodePoint_le {h a : ℝ} (hh : 0 < h) {o x : Site R R}
    (hx : ‖nodePoint h o x‖ ≤ a) : x ∈ ball o (Nat.ceil (a / h)) := by
  rw [JoinCutoff.mem_ball_iff]
  change max (x.1 - o.1).valMinAbs.natAbs (x.2 - o.2).valMinAbs.natAbs ≤ _
  rw [max_le_iff]
  have hc (i : Fin 2) : |nodePoint h o x i| ≤ a := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ i).trans hx
  have h₁ := hc 0
  have h₂ := hc 1
  simp only [nodePoint, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
    abs_mul, abs_of_pos hh] at h₁ h₂
  constructor
  · have h := ((le_div_iff₀ hh).mpr (by simpa only [mul_comm] using h₁)).trans (Nat.le_ceil _)
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at h
    exact_mod_cast h
  · have h := ((le_div_iff₀ hh).mpr (by simpa only [mul_comm] using h₂)).trans (Nat.le_ceil _)
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at h
    exact_mod_cast h

private theorem valMinAbs_step {x : ZMod R} {r : ℕ}
    (hx : x.valMinAbs.natAbs ≤ r) (hR : 2 * (r + 1) < R) :
    (x + 1).valMinAbs = x.valMinAbs + 1 := by
  have h : 2 * (x.valMinAbs + 1).natAbs < R := by omega
  simpa only [Int.cast_add, Int.cast_one, ZMod.coe_valMinAbs] using
    MovesMixture.valMinAbs_cast_of_small h

theorem nodePoint_step {h : ℝ} {o x : Site R R} {r : ℕ}
    (hx : x ∈ ball o r) (hR : 2 * (r + 1) < R) (i : Fin 2) :
    nodePoint h o (x + step R R i) - nodePoint h o x =
      h • EuclideanSpace.single i 1 := by
  have hc := (JoinCutoff.mem_ball_iff o x r).mp hx
  change max (x.1 - o.1).valMinAbs.natAbs (x.2 - o.2).valMinAbs.natAbs ≤ r at hc
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hc
  have h₁' := valMinAbs_step h₁ hR
  have h₂' := valMinAbs_step h₂ hR
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [nodePoint, step, add_sub_right_comm, h₁', h₂'] <;> ring

end SigmaModel.DelSampleJoin



