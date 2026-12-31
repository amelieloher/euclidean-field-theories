module

public import SigmaModel.Proofs.Drift.MapRegularity.ScalarKernels

/-!
# Coarse Schur time derivatives

L2317–L2325 and L2430. A second block average preserves the prediction
derivative bound, since its nonnegative weights sum to one.
-/

public section

open Finset
open scoped Matrix

namespace SigmaModel.DriftMapFold

open SigmaModel.DriftMapRegularity

private theorem average_prediction_block_sum {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype X] [Fintype Y] [DecidableEq X] {g : StepGrid}
    (hg : g.IsLawful) (P : Periods X) (Q : Periods Y) (hPQ : P.IsCoarse g Q)
    (R : Matrix X Y ℝ) (x y : Y) :
    (driftAverageMatrix g P Q * R) x y =
      ∑ k : g.block, g.weight k * R (ObsEnergy.blockSiteEquiv hg hPQ (x,k)) y := by
  classical
  simp only [Matrix.mul_apply, driftAverageMatrix_block_sum hg P Q hPQ, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_eq_single (ObsEnergy.blockSiteEquiv hg hPQ (x,k))]
  · simp
  · intro z _ hz
    simp [Ne.symm hz]
  · simp

theorem schur_time_jet_bound {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {g : StepGrid} {Ag : ℕ → ℝ} (hg : g.IsRegular Ag)
    (P : Periods X) (Q : Periods Y) (hPQ : P.IsCoarse g Q)
    (R : ℝ → Matrix X Y ℝ) (u : ℝ) (n : ℕ) {a M : ℝ} (_hM : 0 ≤ M)
    (hs : ∀ x y, ContDiffAt ℝ n (fun t => R t x y) u)
    (hb : ∀ j ≤ n, ∀ x y k,
      |iteratedDeriv j (fun t => R t (ObsEnergy.blockSiteEquiv hg.lawful hPQ (x,k)) y) u| ≤
        M * Real.exp (-a * Q.dist x y)) :
    let S (t : ℝ) : Matrix Y Y ℝ := 1 - driftAverageMatrix g P Q * R t
    (∀ x y, ContDiffAt ℝ n (fun t => S t x y) u) ∧
      ∀ j ≤ n, ∀ x y, |iteratedDeriv j (fun t => S t x y) u| ≤
        (1 + M) * Real.exp (-a * Q.dist x y) := by
  classical
  intro S
  let A (t : ℝ) (x y : Y) := ∑ k : g.block,
    g.weight k * R t (ObsEnergy.blockSiteEquiv hg.lawful hPQ (x,k)) y
  have hA (x y : Y) : ContDiffAt ℝ n (fun t => A t x y) u :=
    ContDiffAt.sum fun k _ => contDiffAt_const.mul (hs _ _)
  have hA' (j : ℕ) (hj : j ≤ n) (x y : Y) :
      |iteratedDeriv j (fun t => A t x y) u| ≤ M * Real.exp (-a * Q.dist x y) := by
    unfold A
    rw [iteratedDeriv_fun_sum fun k _ => contDiffAt_const.mul
      ((hs _ _).of_le (by exact_mod_cast hj))]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp_rw [show ∀ k : g.block,
      (fun t => g.weight k * R t (ObsEnergy.blockSiteEquiv hg.lawful hPQ (x,k)) y) =
      (fun t => g.weight k • R t (ObsEnergy.blockSiteEquiv hg.lawful hPQ (x,k)) y)
      from fun _ => rfl, iteratedDeriv_fun_const_smul_field, smul_eq_mul, abs_mul,
      abs_of_nonneg (ObsEnergy.grid_weight_nonneg hg _)]
    calc
      _ ≤ ∑ k : g.block, g.weight k * (M * Real.exp (-a * Q.dist x y)) :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hb j hj x y k)
          (ObsEnergy.grid_weight_nonneg hg _)
      _ = _ := by rw [← sum_mul, ObsEnergy.grid_weight_sum hg, one_mul]
  have he (x y : Y) : (fun t => S t x y) = fun t => (if x = y then 1 else 0) - A t x y := by
    funext t
    unfold S A
    rw [Matrix.sub_apply, Matrix.one_apply, average_prediction_block_sum hg.lawful P Q hPQ]
  refine ⟨fun x y => by rw [he]; exact contDiffAt_const.sub (hA x y), ?_⟩
  intro j hj x y
  rw [he, iteratedDeriv_fun_sub contDiffAt_const ((hA x y).of_le (by exact_mod_cast hj)),
    iteratedDeriv_const]
  have hd : |(if j = 0 then if x = y then (1 : ℝ) else 0 else 0)| ≤
      Real.exp (-a * Q.dist x y) := by
    split_ifs with h₁ h₂
    · subst y
      obtain ⟨_, _, hm⟩ := TorusSiteDist.proof
      rw [(hm Y Q).self x]
      simp
    all_goals simp [Real.exp_nonneg]
  exact (abs_sub _ _).trans ((add_le_add hd (hA' j hj x y)).trans_eq (by ring))

end SigmaModel.DriftMapFold
