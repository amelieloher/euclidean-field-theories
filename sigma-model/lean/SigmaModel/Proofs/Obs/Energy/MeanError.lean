module

public import SigmaModel.Statements.Obs.Energy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! `MeanError` (L1281–L1287, L6861–L6865). -/

public section

namespace SigmaModel

private theorem norm_sq {n : ℕ} (v : Amb n) : ‖v‖ ^ 2 = inner ℝ v v :=
  (real_inner_self_eq_norm_sq v).symm

private theorem weight_nonneg {g : StepGrid} {A : ℕ → ℝ} (h : g.IsRegular A)
    (x : Lattice) : 0 ≤ g.weight x := by
  refine div_nonneg ?_ h.mass_pos.le
  unfold StepGrid.rawWeight
  split_ifs
  · exact mul_nonneg (h.bump.nonneg _) (h.bump.nonneg _)
  · exact le_rfl

private theorem weight_sum {g : StepGrid} {A : ℕ → ℝ} (h : g.IsRegular A) :
    ∑ x ∈ g.block, g.weight x = 1 := by
  simp only [StepGrid.weight, ← Finset.sum_div]
  exact div_self h.mass_pos.ne'

/-- The deviation of the chosen direction and the weighted variance formula. -/
theorem MeanError.proof : MeanError.Stmt := by
  intro n g A s u hg hu
  have h0 := weight_nonneg hg
  have h1 := weight_sum hg
  set m := g.mean fun k => (s k : Amb n) with hm
  have hs : ∀ k, inner ℝ (s k : Amb n) (s k : Amb n) = (1 : ℝ) := fun k => by
    rw [real_inner_self_eq_norm_sq]
    simp
  have hmm : ‖m‖ ^ 2 =
      ∑ k ∈ g.block, ∑ k' ∈ g.block,
        g.weight k * g.weight k' * inner ℝ (s k : Amb n) (s k' : Amb n) := by
    rw [norm_sq, hm, StepGrid.mean]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => by ring
  have hone : ∑ k ∈ g.block, ∑ k' ∈ g.block, g.weight k * g.weight k' = 1 := by
    simp only [← Finset.mul_sum, h1, mul_one]
  have key : 1 - ‖m‖ ^ 2 =
      (∑ k ∈ g.block, ∑ k' ∈ g.block,
        g.weight k * g.weight k' * ‖(s k : Amb n) - s k'‖ ^ 2) / 2 := by
    have : ∀ k k', g.weight k * g.weight k' * ‖(s k : Amb n) - s k'‖ ^ 2 =
        2 * (g.weight k * g.weight k') -
          2 * (g.weight k * g.weight k' * inner ℝ (s k : Amb n) (s k' : Amb n)) := by
      intro k k'
      rw [norm_sq, inner_sub_left, inner_sub_right, inner_sub_right, hs, hs,
        real_inner_comm (s k : Amb n) (s k' : Amb n)]
      ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum] at hone hmm ⊢
    rw [hone, ← hmm]; ring
  refine ⟨?_, key⟩
  have hρ0 := norm_nonneg m
  have hρ1 : ‖m‖ ≤ 1 := by
    have : 0 ≤ 1 - ‖m‖ ^ 2 := by
      rw [key]
      exact div_nonneg (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun k' _ =>
        mul_nonneg (mul_nonneg (h0 k) (h0 k')) (sq_nonneg _)) (by norm_num)
    nlinarith
  rcases hu with ⟨h, rfl⟩ | ⟨h, k, -, -, rfl⟩
  · have hpos : 0 < ‖m‖ := by linarith
    have : m - ‖m‖⁻¹ • m = (1 - ‖m‖⁻¹) • m := by rw [sub_smul, one_smul]
    have e : |1 - ‖m‖⁻¹| * ‖m‖ = 1 - ‖m‖ := by
      rw [← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos, sub_mul, inv_mul_cancel₀ hpos.ne',
        one_mul, abs_sub_comm, abs_of_nonneg (by linarith)]
    rw [this, norm_smul, Real.norm_eq_abs, e]
    nlinarith
  · have : ‖m - (s k : Amb n)‖ ≤ ‖m‖ + 1 := (norm_sub_le _ _).trans (by simp)
    nlinarith

end SigmaModel
