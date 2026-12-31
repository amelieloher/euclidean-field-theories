module

public import SigmaModel.Proofs.Grad.StripColumns.Geometry
public import SigmaModel.Proofs.Grad.StripColumns.Blocks
public import SigmaModel.Proofs.Pred.Distance.StripAverages
public import SigmaModel.Proofs.Pred.ShortestLift.Bounds
public import SigmaModel.Proofs.Compact.Margins.Grid

/-!
# The two column sums of `GradStripColumns` (P2:L3253–3256, L3267)
The exponential decay in the block index sums to the volume of one block. With the inverse square
root strip average this gives the column sum of the incoming error.
-/

public section

namespace SigmaModel.GradStripColumns

open Compact SigmaModel.Pred SigmaModel.Stiff SigmaModel.Grad

/-- The exponential lattice sum with a quadratic weight. -/
@[expose] noncomputable def latticeSum (c : ℝ) : ℝ :=
  ∑' z : Lattice, (1 + (stepNorm z : ℝ)) ^ 2 * Real.exp (-c * stepNorm z)

theorem latticeSum_nonneg (c : ℝ) : 0 ≤ latticeSum c :=
  tsum_nonneg fun _ => by positivity

private theorem centred_sum {c : ℝ} (hc : 0 < c) (Y : Lattice) :
    HasSum (fun X : Lattice => (1 + (stepNorm (X - Y) : ℝ)) ^ 2 *
      Real.exp (-c * stepNorm (X - Y))) (latticeSum c) :=
  (Equiv.subRight Y).hasSum_iff.mpr
    (Pred.ShortestLift.summable_stepNorm_poly_exp hc).hasSum

/-- Exponential decay in the block index costs one block of volume. -/
theorem sum_index {g : Grid} (hg : g.Legal) {c : ℝ} (hc : 0 < c) (Y : Lattice) :
    Summable (fun x => Real.exp (-c * stepNorm (g.liftIndex x - Y))) ∧
      (∑' x, Real.exp (-c * stepNorm (g.liftIndex x - Y))) ≤
        4 * latticeSum c * (g.L : ℝ) ^ 2 := by
  have hL : (2 : ℝ) ≤ g.L := by exact_mod_cast hg.2.1
  have hmaj := (centred_sum hc Y).mul_left (4 * (g.L : ℝ) ^ 2)
  have hcard (X : Lattice) :
      (∑ _u ∈ g.block ((Periods.square g.coarse g.coarse).proj X), (1 : ℝ)) ≤
        4 * (g.L : ℝ) ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have h : ((g.block ((Periods.square g.coarse g.coarse).proj X)).card : ℝ) ≤
        (g.L + 1 : ℝ) ^ 2 := by
      exact_mod_cast CompactMargins.block_card g hg _
    exact h.trans (by nlinarith)
  have hle (X : Lattice) : Real.exp (-c * stepNorm (X - Y)) * (4 * (g.L : ℝ) ^ 2) ≤
      4 * (g.L : ℝ) ^ 2 * ((1 + (stepNorm (X - Y) : ℝ)) ^ 2 *
        Real.exp (-c * stepNorm (X - Y))) := by
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.exp_pos _).le ?_)
      (by positivity)
    exact one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hs : Summable (fun X => Real.exp (-c * stepNorm (X - Y)) * (4 * (g.L : ℝ) ^ 2)) :=
    hmaj.summable.of_nonneg_of_le (fun _ => by positivity) hle
  have h := sum_by_blocks hg (fun _ => 1) (fun _ => zero_le_one)
    (fun X => Real.exp (-c * stepNorm (X - Y))) (fun _ => 4 * (g.L : ℝ) ^ 2)
    (fun _ => (Real.exp_pos _).le) hcard hs
  simp only [mul_one] at h
  refine ⟨h.1, h.2.trans ?_⟩
  refine (hs.tsum_le_tsum hle hmaj.summable).trans_eq ?_
  rw [hmaj.tsum_eq]
  ring

/-- The column sum of the incoming error: the strip weight gains `L^(-1/2)` over the volume. -/
theorem sum_index_cut {g : Grid} (hg : g.Legal) {c : ℝ} (hc : 0 < c) (Y : Lattice) :
    Summable (fun x => Real.exp (-c * stepNorm (g.liftIndex x - Y)) * gradCutWeight g.fine x) ∧
      (∑' x, Real.exp (-c * stepNorm (g.liftIndex x - Y)) * gradCutWeight g.fine x) ≤
        64 * latticeSum c * (g.L : ℝ) ^ (3/2 : ℝ) * gradCutWeight g.coarse Y := by
  let F (u : g.X) : ℝ := (Real.sqrt (1 + cutDistance u))⁻¹
  let A : ℝ := 64 * (g.L : ℝ) ^ (3/2 : ℝ)
  have hA : 0 ≤ A := by positivity
  have hF (x : Lattice) : gradCutWeight g.fine x = F ((Periods.square g.fine g.fine).proj x) :=
    cutWeight_eq _ _
  have hblock (X : Lattice) :
      (∑ u ∈ g.block ((Periods.square g.coarse g.coarse).proj X), F u) ≤
        A * gradCutWeight g.coarse X := by
    rw [cutWeight_eq]
    exact Pred.Distance.sqrt_average g hg _
  have hmaj := (centred_sum hc Y).mul_left (A * gradCutWeight g.coarse Y)
  have hle (X : Lattice) : Real.exp (-c * stepNorm (X - Y)) * (A * gradCutWeight g.coarse X) ≤
      A * gradCutWeight g.coarse Y * ((1 + (stepNorm (X - Y) : ℝ)) ^ 2 *
        Real.exp (-c * stepNorm (X - Y))) := by
    have h1 := cutWeight_shift g.coarse Y X
    have h2 : stepNorm (Y - X) = stepNorm (X - Y) := by
      rw [← neg_sub, ObsLoads.stepNorm_neg]
    rw [h2] at h1
    have h3 : Real.sqrt (1 + stepNorm (X - Y)) ≤ (1 + (stepNorm (X - Y) : ℝ)) ^ 2 := by
      have h4 : (1 : ℝ) ≤ 1 + stepNorm (X - Y) := le_add_of_nonneg_right (Nat.cast_nonneg _)
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [← pow_mul]
      exact le_self_pow₀ h4 (by norm_num)
    have h5 := h1.trans (mul_le_mul_of_nonneg_right h3 (cutWeight_pos _ _).le)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hA)
      (Real.exp_pos _).le).trans_eq ?_
    ring
  have hs : Summable (fun X => Real.exp (-c * stepNorm (X - Y)) * (A * gradCutWeight g.coarse X)) :=
    hmaj.summable.of_nonneg_of_le
      (fun X => mul_nonneg (Real.exp_pos _).le (mul_nonneg hA (cutWeight_pos _ _).le)) hle
  have h := sum_by_blocks hg F (fun u => by positivity)
    (fun X => Real.exp (-c * stepNorm (X - Y))) (fun X => A * gradCutWeight g.coarse X)
    (fun _ => (Real.exp_pos _).le) hblock hs
  simp only [← hF] at h
  refine ⟨h.1, h.2.trans ?_⟩
  refine (hs.tsum_le_tsum hle hmaj.summable).trans_eq ?_
  rw [hmaj.tsum_eq]
  ring

end SigmaModel.GradStripColumns

end
