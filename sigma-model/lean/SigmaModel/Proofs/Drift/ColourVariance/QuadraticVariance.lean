module

public import SigmaModel.Proofs.Drift.ColourVariance.Polynomials
import Mathlib.Tactic.Ring

/-!
# DriftQuadraticVariance

Cross contractions and the trace of the square of the quadratic coefficient matrix
times the Green matrix, L2542–2545.
-/

public section

open Finset Matrix MeasureTheory MvPolynomial
open SigmaModel.Bg SigmaModel.DriftColourVariance

namespace SigmaModel

noncomputable section

namespace DriftColourVariance

private theorem trace_contractions {ι : Type*} [Fintype ι]
    (B G : Matrix ι ι ℝ) (hB : B.IsSymm) (hG : G.IsSymm) :
    (∑ x, ∑ y, ∑ u, ∑ v, B x y * B u v *
      (G x u * G y v + G x v * G y u)) = 2 * ((B * G) * (B * G)).trace := by
  have h (x y : ι) :
      (∑ u, ∑ v, B x y * B u v * (G x u * G y v)) =
        ∑ u, ∑ v, B x y * B u v * (G x v * G y u) := by
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [hB.apply u v]
  have ht : ((B * G) * (B * G)).trace =
      ∑ x, ∑ y, ∑ u, ∑ v, B x y * B u v * (G x v * G y u) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sum_mul, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    calc
      _ = ∑ u, ∑ y, ∑ v, B x y * G y u * (B u v * G v x) := by
        refine sum_congr rfl fun u _ => ?_
        rw [sum_comm]
      _ = ∑ y, ∑ u, ∑ v, B x y * G y u * (B u v * G v x) := sum_comm
      _ = _ := by
        refine sum_congr rfl fun y _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
        rw [hG.apply x v]
        ring
  simp_rw [mul_add, sum_add_distrib (s := (univ : Finset ι)), h, ← ht]
  ring

private theorem colour_contraction {d s : ℕ} [NeZero s] (hs : 3 ≤ s)
    (x y u v : Site s s) (a b : Fin d) :
    let S := driftMicroscopicCov d s
    expectation S (quadratic S (x, a) (y, a) * quadratic S (u, b) (v, b)) =
      if a = b then green s x u * green s y v + green s x v * green s y u else 0 := by
  dsimp only
  rw [expectation_quadratic_pair _ (microscopicCov_posSemidef d hs)]
  by_cases h : a = b <;> simp [driftMicroscopicCov, green, h]

private theorem variance_expectation {d s : ℕ} [NeZero s] (hs : 3 ≤ s) :
    let B := quadraticMatrix d s
    let G := green s
    expectation (driftMicroscopicCov d s) ((chaosTwo d s) ^ 2) =
      (d : ℝ) / 2 * ((B * G) * (B * G)).trace := by
  intro B G
  have hG : G.IsSymm := (TorusGreen.proof s s hs hs).2.2.1
  have he : expectation (driftMicroscopicCov d s) ((chaosTwo d s) ^ 2) =
      ∑ x, ∑ y, ∑ _a : Fin d, ∑ u, ∑ v,
        ((-1 / 2 : ℝ) * B x y) * ((-1 / 2 : ℝ) * B u v) *
          (G x u * G y v + G x v * G y u) := by
    rw [pow_two, chaosTwo, expectation_sum_mul_sum]
    simp only [sum_sites_colours, colour_contraction hs, mul_ite, mul_zero,
      sum_ite_eq, mem_univ, ite_true, B, G]
  rw [he]
  have hcount :
      (∑ x, ∑ y, ∑ _a : Fin d, ∑ u, ∑ v,
        ((-1 / 2 : ℝ) * B x y) * ((-1 / 2 : ℝ) * B u v) *
          (G x u * G y v + G x v * G y u)) =
      (d : ℝ) / 4 * (∑ x, ∑ y, ∑ u, ∑ v, B x y * B u v *
        (G x u * G y v + G x v * G y u)) := by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
      sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  rw [hcount, trace_contractions B G (quadraticMatrix_symm d) hG]
  ring

end DriftColourVariance

theorem DriftQuadraticVariance.proof : DriftQuadraticVariance.Stmt := by
  intro d s _ _ hs
  dsimp only
  have h := variance_expectation (d := d) hs
  dsimp only at h
  rw [quadraticMatrix_trace d hs] at h
  have he : (∫ z, (driftMicroChaos₂ z) ^ 2 ∂driftMicroscopicGaussian d s) =
      expectation (driftMicroscopicCov d s) ((chaosTwo d s) ^ 2) := by
    simp only [expectation_apply, eval_pow, eval_chaosTwo hs, driftMicroscopicGaussian]
  rw [he, h]
  ring

end

end SigmaModel
