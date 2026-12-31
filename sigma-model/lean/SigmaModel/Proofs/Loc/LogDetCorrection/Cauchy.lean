module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import SigmaModel.Proofs.Bg.Gauss.Charts.LocalBounds

/-! Local holomorphic derivative bounds for `LocLogDetCorrection.Stmt` (L3136). -/

public section

namespace SigmaModel.LocLogDetCorrectionAnalysis

open Metric Set

theorem norm_iteratedFDeriv_complex_ball {E V : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {f : E → V} {x : E} {R B : ℝ} (hR : 0 < R)
    (hf : ContDiffOn ℂ (↑(⊤ : ℕ∞)) f (ball x R)) (hbound : ∀ y ∈ ball x R, ‖f y‖ ≤ B)
    (n : ℕ) :
    ‖iteratedFDeriv ℂ n f x‖ ≤ B * (4 ^ n / R) ^ n := by
  induction n generalizing x R with
  | zero => simpa using hbound x (mem_ball_self hR)
  | succ n ih =>
    have hB : 0 ≤ B := (norm_nonneg _).trans (hbound x (mem_ball_self hR))
    have hd : DifferentiableOn ℂ (iteratedFDeriv ℂ n f) (ball x (R / 2)) := by
      apply DifferentiableOn.mono _ (ball_subset_ball (by linarith : R / 2 ≤ R))
      intro y hy
      exact ((hf.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt_iteratedFDeriv
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n))).differentiableWithinAt
    let D := B * (4 ^ (n + 1) / R) ^ n
    have hb (y : E) (hy : y ∈ ball x (R / 2)) :
        ‖iteratedFDeriv ℂ n f y‖ ≤ D := by
      have hsub : ball y (R / 2) ⊆ ball x R := by
        intro z hz
        exact mem_ball.mpr ((dist_triangle z y x).trans_lt (by
          linarith [mem_ball.mp hz, mem_ball.mp hy]))
      refine (ih (by positivity) (hf.mono hsub) (fun z hz => hbound z (hsub hz))).trans ?_
      dsimp [D]
      rw [div_div_eq_mul_div, pow_succ (4 : ℝ) n]
      gcongr
      norm_num
    have hmap : MapsTo (iteratedFDeriv ℂ n f) (ball x (R / 2))
        (closedBall (iteratedFDeriv ℂ n f x) (2 * D)) := by
      intro y hy
      rw [mem_closedBall, dist_eq_norm, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hb y hy) (hb x (mem_ball_self (by positivity))))
    rw [← norm_fderiv_iteratedFDeriv]
    refine (Complex.norm_fderiv_le_div_of_mapsTo_ball hd hmap (by positivity)).trans ?_
    rw [pow_succ (4 ^ (n + 1) / R) n]
    have h : (4 : ℝ) ≤ 4 ^ (n + 1) := by
      have hn : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
      rw [pow_succ]
      linarith
    calc
      _ = D * (4 / R) := by rw [div_div_eq_mul_div]; ring
      _ ≤ D * (4 ^ (n + 1) / R) := by dsimp [D]; gcongr
      _ = _ := by dsimp [D]; ring

theorem norm_iteratedFDeriv_real_comp {E V W : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {L : W →L[ℝ] E} (hL : ‖L‖ ≤ 1) {f : E → V} {x : W} {n : ℕ}
    (hf : ContDiffAt ℂ n f (L x)) :
    ‖iteratedFDeriv ℝ n (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℂ n f (L x)‖ := by
  have h := Bg.ChartEstimates.normLinearCompAt L (hf.restrict_scalars ℝ)
  have hres := hf.restrictScalars_iteratedFDeriv (𝕜 := ℝ)
  rw [← hres, Function.comp_apply, ContinuousMultilinearMap.norm_restrictScalars] at h
  exact h.trans (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) hL))

end SigmaModel.LocLogDetCorrectionAnalysis
