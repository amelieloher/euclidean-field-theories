module

public import SigmaModel.Proofs.Exp.FarPrediction.TailPrediction
public import SigmaModel.Proofs.Exp.FarPrediction.SeriesJets
import Mathlib.Analysis.Calculus.SmoothSeries
import SigmaModel.Proofs.Loc.Score.Contraction

/-! Passing from the retained spin extension to the full predictor jets (L1395–L1402). -/

public section

namespace SigmaModel.FarPrediction

open LiftFlatProof ObsFold
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G') (s : StepState n G G') (o : G')

open Classical in
theorem exterior_jet {m : ℕ} (A : Fin m → G' → Skew n) (hm : m ≤ 8)
    (hu : 0 ≤ X.u') (hu' : X.u' ≤ 1)
    (hA : ∀ j Y v, ‖Matrix.toEuclideanLin (A j Y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      X.u' * (1 + (X.T'.graphDist Y o : ℝ)) ^ 8 * ‖v‖)
    {C : ℝ} (hC : 1 ≤ C)
    (hspin : ∀ i : G', ContDiff ℝ 8 (fun z => (rotateSpins A z s.V i : Amb n)) ∧
      ∀ w : ℝ, 0 ≤ w →
        (∀ j v, ‖Matrix.toEuclideanLin (A j i : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ w * ‖v‖) →
        ∀ z (j : ℕ), j ≤ 8 →
          ‖iteratedFDeriv ℝ j (fun z => (rotateSpins A z s.V i : Amb n)) z‖ ≤ (C * m * w) ^ j)
    (x : G) (hP : AbsBound X.ker.pred) {B : ℝ}
    (hrow : Summable fun Y => |X.ker.pred x Y| *
      (if keepBlock X o Y then 0 else (1 + (X.T'.graphDist Y o : ℝ)) ^ 64))
    (hB : (∑' Y, |X.ker.pred x Y| *
      (if keepBlock X o Y then 0 else (1 + (X.T'.graphDist Y o : ℝ)) ^ 64)) ≤ B) :
    PointJets 8 (0 : Fin m → ℝ) (2 * (8 * C) ^ 8 * B)
      (fun z => act X.ker.pred (fun Y => (rotateSpins A z s.V Y : Amb n)) x -
        act X.ker.pred
          (fun Y => (localField X o (F := Sph n) (rotateSpins A z s.V) Y : Amb n)) x) := by
  let f (Y : G') (z : Fin m → ℝ) := (rotateSpins A z s.V Y : Amb n) -
    (localField X o (F := Sph n) (rotateSpins A z s.V) Y : Amb n)
  let w (Y : G') : ℝ := if keepBlock X o Y then 0 else (1 + (X.T'.graphDist Y o : ℝ)) ^ 64
  let K := 2 * (8 * C) ^ 8
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hs (Y : G') : ContDiff ℝ 8 (f Y) := by
    by_cases hY : keepBlock X o Y
    · simpa only [f, localField, ite_eq_left hY] using
        (hspin Y).1.sub (hspin Y).1
    · simpa only [f, localField, ite_eq_right hY] using (hspin Y).1.sub (hspin o).1
  have hbound (Y : G') (z : Fin m → ℝ) (j : ℕ) (hj : j ≤ 8) :
      ‖iteratedFDeriv ℝ j (fun z => (rotateSpins A z s.V Y : Amb n)) z‖ ≤
        (8 * C) ^ 8 * (1 + (X.T'.graphDist Y o : ℝ)) ^ 64 := by
    let b := 1 + (X.T'.graphDist Y o : ℝ)
    have hb : 1 ≤ b := by
      dsimp [b]
      linarith [Nat.cast_nonneg (α := ℝ) (X.T'.graphDist Y o)]
    have hmc : (m : ℝ) ≤ 8 := by exact_mod_cast hm
    have h := (hspin Y).2 (X.u' * b ^ 8) (by positivity) (fun i v => hA i Y v) z j hj
    refine h.trans ?_
    have hk : C * m * (X.u' * b ^ 8) ≤ 8 * C * b ^ 8 := by
      calc
        _ ≤ C * 8 * (1 * b ^ 8) := by gcongr
        _ = _ := by ring
    calc
      _ ≤ (8 * C * b ^ 8) ^ j := pow_le_pow_left₀ (by positivity) hk _
      _ ≤ (8 * C * b ^ 8) ^ 8 := pow_le_pow_right₀
        (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hb)) hj
      _ = _ := by dsimp [b]; rw [mul_pow, ← pow_mul]
  have hf (Y : G') (z : Fin m → ℝ) (j : ℕ) (hj : j ≤ 8) :
      ‖iteratedFDeriv ℝ j (f Y) z‖ ≤ K * w Y := by
    by_cases hY : keepBlock X o Y
    · have heq : f Y = fun _ => 0 := by funext z; simp [f, localField, hY]
      rw [heq]
      simp only [w, ite_eq_left hY, mul_zero]
      cases j <;> simp
    · have hj' : (j : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hj
      have heq : f Y = (fun z => (rotateSpins A z s.V Y : Amb n)) -
          (fun z => (rotateSpins A z s.V o : Amb n)) := by funext z; simp [f, localField, hY]
      rw [heq, iteratedFDeriv_sub_apply ((hspin Y).1.contDiffAt.of_le hj')
        ((hspin o).1.contDiffAt.of_le hj')]
      have ho := LocScore.graphDist_le_two_eucl X.T' (X.T'.lift o) (X.T'.lift o)
      rw [X.T'.proj_lift, sub_self] at ho
      have hz : euclNorm 0 = 0 := by simp [euclNorm]
      rw [hz, mul_zero] at ho
      have hdist : (X.T'.graphDist o o : ℝ) ≤ X.T'.graphDist Y o := ho.trans (by positivity)
      have hbo : (8 * C) ^ 8 * (1 + (X.T'.graphDist o o : ℝ)) ^ 64 ≤
          (8 * C) ^ 8 * (1 + (X.T'.graphDist Y o : ℝ)) ^ 64 := by gcongr
      refine (norm_sub_le _ _).trans ((add_le_add (hbound Y z j hj)
        ((hbound o z j hj).trans hbo)).trans ?_)
      simp only [K, w, ite_eq_right hY]
      rw [← two_mul, mul_assoc]
  let g (Y : G') (z : Fin m → ℝ) := X.ker.pred x Y • f Y z
  have hgs (Y : G') : ContDiff ℝ 8 (g Y) := (hs Y).const_smul _
  have hJ (j : ℕ) (Y : G') (z : Fin m → ℝ) (hj : (j : ℕ∞) ≤ 8) :
      ‖iteratedFDeriv ℝ j (g Y) z‖ ≤ K * (|X.ker.pred x Y| * w Y) := by
    have hj' : j ≤ 8 := by exact_mod_cast hj
    rw [show g Y = X.ker.pred x Y • f Y from rfl,
      iteratedFDeriv_const_smul_apply ((hs Y).contDiffAt.of_le (by exact_mod_cast hj')),
      norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hf Y z j hj') (abs_nonneg _)).trans_eq (by ring)
  have hmajor : Summable (fun Y => K * (|X.ker.pred x Y| * w Y)) := hrow.mul_left K
  have heq : (fun z => act X.ker.pred (fun Y => (rotateSpins A z s.V Y : Amb n)) x -
        act X.ker.pred
          (fun Y => (localField X o (F := Sph n) (rotateSpins A z s.V) Y : Amb n)) x) =
      fun z => ∑' Y, g Y z := by
    funext z
    exact (congrFun (act_sub hP (B := 1) (C := 1) (by intro; simp)
      (by intro; simp)) x).symm
  rw [heq]
  refine ⟨(contDiff_tsum (v := fun _ Y => K * (|X.ker.pred x Y| * w Y))
    hgs (fun _ _ => hmajor) hJ).contDiffAt, fun j hj => ?_⟩
  have hj' : (j : ℕ∞) ≤ 8 := by exact_mod_cast hj
  rw [iteratedFDeriv_tsum_apply hgs (fun _ _ => hmajor) hJ hj']
  have hsum := hmajor.of_nonneg_of_le (fun _ => norm_nonneg _) (fun Y => hJ j Y 0 hj')
  refine (norm_tsum_le_tsum_norm hsum).trans
    ((hsum.tsum_le_tsum (fun Y => hJ j Y 0 hj') hmajor).trans ?_)
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hB hK

end SigmaModel.FarPrediction
