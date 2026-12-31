module

public import SigmaModel.Proofs.Obs.FreeStep.Grid
public import SigmaModel.Defs.Step.Prefix

/-! Initial exponential summability of the output kernel of `FreeStep` (L780–L782).
The initial rate and bound may depend on the covariance. -/

public section

open scoped Matrix

namespace SigmaModel.FreeStep

private theorem euclNorm_eq_complex (x : Lattice) :
    euclNorm x = ‖(⟨(x 0 : ℝ), (x 1 : ℝ)⟩ : ℂ)‖ := by
  rw [Complex.norm_def, Complex.normSq_apply, euclNorm]
  congr 1
  ring

private theorem euclNorm_add_le (x y : Lattice) :
    euclNorm (x + y) ≤ euclNorm x + euclNorm y := by
  simp only [euclNorm_eq_complex, Pi.add_apply, Int.cast_add]
  exact norm_add_le (⟨(x 0 : ℝ), (x 1 : ℝ)⟩ : ℂ) ⟨(y 0 : ℝ), (y 1 : ℝ)⟩

private theorem euclNorm_neg (x : Lattice) : euclNorm (-x) = euclNorm x := by
  simp [euclNorm]

variable {g : StepGrid} {A : ℕ → ℝ} {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}

private theorem mat_vec_inj (hg : g.IsLawful) :
    Function.Injective (fun Z : Lattice => g.mat *ᵥ Z) :=
  Matrix.mulVec_injective_of_det_ne_zero (grid_det_ne hg)

private theorem weighted_row_subset {a B : ℝ}
    (hB : KernelLe (fun x y => euclNorm (x - y)) a C B B)
    (hg : g.IsLawful) (S : Finset Lattice) (k u : Lattice) :
    ∑ Z ∈ S, Real.exp (a * euclNorm (k - (g.mat *ᵥ Z + u))) *
      ‖C k (g.mat *ᵥ Z + u)‖ ≤ B := by
  classical
  let e : Lattice ↪ Lattice := ⟨fun Z => g.mat *ᵥ Z + u,
    fun x y h => mat_vec_inj hg (add_right_cancel h)⟩
  let f y := Real.exp (a * euclNorm (k - y)) * ‖C k y‖
  have h := hB.1 k
  change ∑ Z ∈ S, f (e Z) ≤ B
  rw [← Finset.sum_map]
  exact (h.1.sum_le_tsum (S.map e)
    (fun x _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg (C k x)))).trans h.2

theorem nextForm_initial_decay (hg : g.IsRegular A) (hC : g.IsCovariance κ C) :
    ∃ a B : ℝ, 0 < a ∧ ∀ S : Finset Lattice,
      ∑ Z ∈ S, Real.exp (a * euclNorm Z) * |g.nextForm C Z| ≤ B := by
  classical
  obtain ⟨a, B, ha, hB⟩ := hC.decay
  let s := a * (g.side : ℝ)
  let edge k u := g.weight k * g.weight u * Real.exp (a * euclNorm (u - k))
  refine ⟨s, 1 + ∑ k ∈ g.block, ∑ u ∈ g.block, edge k u * B, ?_, ?_⟩
  · have hs : (0 : ℝ) < g.side := by exact_mod_cast hg.lawful.side_pos
    exact mul_pos ha hs
  intro S
  have hi : (∑ Z ∈ S, Real.exp (s * euclNorm Z) * (if Z = 0 then 1 else 0)) ≤ 1 := by
    by_cases h : (0 : Lattice) ∈ S
    · rw [Finset.sum_eq_single (0 : Lattice)]
      · simp [euclNorm]
      · intro Z _ hZ
        simp [hZ]
      · exact fun hn => (hn h).elim
    · exact (Finset.sum_nonpos fun Z hZ => by
        simp [show Z ≠ 0 from fun hZ' => h (hZ' ▸ hZ)]).trans zero_le_one
  have ht (Z k u : Lattice) :
      Real.exp (s * euclNorm Z) * (g.weight k * (‖C k (g.mat *ᵥ Z + u)‖ * g.weight u)) ≤
      edge k u * (Real.exp (a * euclNorm (k - (g.mat *ᵥ Z + u))) *
        ‖C k (g.mat *ᵥ Z + u)‖) := by
    have hd : g.mat *ᵥ Z = (g.mat *ᵥ Z + u - k) + -(u - k) := by abel
    have hn := euclNorm_add_le (g.mat *ᵥ Z + u - k) (-(u - k))
    rw [← hd, hg.lawful.euclNorm_mat, euclNorm_neg,
      show g.mat *ᵥ Z + u - k = -(k - (g.mat *ᵥ Z + u)) by abel, euclNorm_neg] at hn
    have he : Real.exp (s * euclNorm Z) ≤
        Real.exp (a * euclNorm (u - k)) *
          Real.exp (a * euclNorm (k - (g.mat *ᵥ Z + u))) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      dsimp [s]
      linarith only [mul_le_mul_of_nonneg_left hn ha.le]
    unfold edge
    calc
      _ ≤ _ * (g.weight k * (‖C k (g.mat *ᵥ Z + u)‖ * g.weight u)) :=
        mul_le_mul_of_nonneg_right he (mul_nonneg (weight_nonneg hg k)
          (mul_nonneg (norm_nonneg _) (weight_nonneg hg u)))
      _ = _ := by ring
  have hp (Z : Lattice) :
      |g.nextForm C Z| ≤ (if Z = 0 then 1 else 0) +
        ∑ k ∈ g.block, g.weight k * ∑ u ∈ g.block, ‖C k (g.mat *ᵥ Z + u)‖ * g.weight u := by
    unfold StepGrid.nextForm StepGrid.pred
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by split <;> norm_num)]
    gcongr
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro k _
    rw [abs_mul, abs_of_nonneg (weight_nonneg hg k)]
    apply mul_le_mul_of_nonneg_left _ (weight_nonneg hg k)
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    simp only [abs_mul, abs_of_nonneg (weight_nonneg hg _), Real.norm_eq_abs]
  calc
    _ ≤ ∑ Z ∈ S, Real.exp (s * euclNorm Z) * ((if Z = 0 then 1 else 0) +
        ∑ k ∈ g.block, g.weight k * ∑ u ∈ g.block, ‖C k (g.mat *ᵥ Z + u)‖ * g.weight u) :=
      Finset.sum_le_sum fun Z _ => mul_le_mul_of_nonneg_left (hp Z) (Real.exp_pos _).le
    _ ≤ _ := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      apply add_le_add hi
      refine (Finset.sum_le_sum fun Z _ =>
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun u _ => ht Z k u).trans ?_
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro k _
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro u _
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (weighted_row_subset hB hg.lawful S k u)
        (mul_nonneg (mul_nonneg (weight_nonneg hg k) (weight_nonneg hg u)) (Real.exp_pos _).le)

end SigmaModel.FreeStep
