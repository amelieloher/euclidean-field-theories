module

public import SigmaModel.Proofs.Bg.Lattice.Green.Inverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Trace

/-!
# The torus Green inverse and edge projection

Proves `TorusGreen` for the bond convention at L200, with the Green equation
and square symmetry at L2513, the traces at L2542, and the edge projection
identities at L2571–L2575.
-/

public section

open scoped BigOperators Matrix
open Finset Matrix

namespace SigmaModel.Bg

open TorusGreenLemmas

namespace TorusGreenLemmas

variable {t w : ℕ} [NeZero t] [NeZero w]

private theorem greenMatrix_posSemidef : (greenMatrix (t := t) (w := w)).PosSemidef := by
  let S := univ.erase (0 : Site t w)
  let re (k : Site t w) := fun x => (rectWave k x).re
  let im (k : Site t w) := fun x => (rectWave k x).im
  let H (k : Site t w) := vecMulVec (re k) (star (re k)) + vecMulVec (im k) (star (im k))
  have hH (k : Site t w) : (H k).PosSemidef :=
    (posSemidef_vecMulVec_self_star _).add (posSemidef_vecMulVec_self_star _)
  have he : greenMatrix = ((t : ℝ) * w)⁻¹ •
      ∑ k ∈ S, (latticeOmega (torusMomentum k))⁻¹ • H k := by
    ext x y
    simp only [greenMatrix, torusGreen, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, S]
    congr 1
    apply sum_congr rfl
    intro k _
    simp only [wave_sub, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      H, re, im, Matrix.add_apply, vecMulVec_apply, star_trivial]
    ring
  rw [he]
  apply PosSemidef.smul _ (by positivity)
  exact posSemidef_sum S fun k hk => (hH k).smul (inv_nonneg.mpr (omega_pos k
    (mem_erase.mp hk).1).le)

private theorem trace_greenMatrix :
    (greenMatrix (t := t) (w := w)).trace = (t : ℝ) * w * torusGreen (0 : Site t w) := by
  simp [Matrix.trace, Matrix.diag, greenMatrix]

private theorem trace_greenMatrix_sq :
    (greenMatrix (t := t) (w := w) * greenMatrix).trace =
      (t : ℝ) * w * ∑ x : Site t w, torusGreen x ^ 2 := by
  have h (x : Site t w) : (∑ y : Site t w, torusGreen (y - x) ^ 2) =
      ∑ y : Site t w, torusGreen y ^ 2 :=
    (Equiv.subRight x).sum_comp (fun y => torusGreen y ^ 2)
  have hentry (x y : Site t w) : (greenMatrix : Matrix (Site t w) (Site t w) ℝ) x y *
      greenMatrix y x = torusGreen (y - x) ^ 2 := by
    change torusGreen (y - x) * torusGreen (x - y) = _
    rw [← neg_sub y x, green_even, pow_two]
  simp only [Matrix.trace, Matrix.diag, mul_apply, hentry, h, sum_const, card_univ,
    nsmul_eq_mul, site_card]

private theorem trace_eq_rank_of_idempotent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : M * M = M) : M.trace = M.rank := by
  have h : IsIdempotentElem M.toLin' := by
    change M.toLin'.comp M.toLin' = M.toLin'
    rw [← toLin'_mul, hM]
  have hh := ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr h).trace
  rw [Matrix.trace_toLin'_eq] at hh
  exact hh

private theorem edge_diag (x : Site t w) (i : Fin 2) :
    let D := siteGradient t w
    let G : Matrix (Site t w) (Site t w) ℝ := greenMatrix
    (D * G * Dᵀ) (x, i) (x, i) =
      2 * (torusGreen (0 : Site t w) - torusGreen (step t w i)) := by
  intro D G
  have he (y : Site t w) : (D * G) (x, i) y =
      torusGreen (y - (x + step t w i)) - torusGreen (y - x) :=
    gradient_apply (fun z => torusGreen (y - z)) (x, i)
  have hdiag : (D * G * Dᵀ) (x, i) (x, i) =
      (D *ᵥ (fun y => (D * G) (x, i) y)) (x, i) := by
    rw [Matrix.mul_apply]
    simp only [transpose_apply, mulVec_apply, dotProduct]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [hdiag, gradient_apply, he, he, sub_self, sub_self, add_sub_cancel_left,
    show x - (x + step t w i) = -step t w i by abel, green_even]
  ring

private theorem edge_sq_sum {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ)
    (hs : Mᵀ = M) (hi : M * M = M) : (∑ e, ∑ f, M e f ^ 2) = M.trace := by
  calc
    _ = (M * M).trace := by
      unfold Matrix.trace
      apply sum_congr rfl
      intro e _
      rw [Matrix.diag_apply, mul_apply]
      apply sum_congr rfl
      intro f _
      have h : M f e = M e f := congrFun (congrFun hs e) f
      rw [h, pow_two]
    _ = _ := congrArg Matrix.trace hi

private theorem constant_trace :
    (Matrix.of (fun _ _ : Site t w => (((t : ℝ) * w)⁻¹))).trace = 1 := by
  have hv : ((t : ℝ) * w) ≠ 0 := mul_ne_zero (by exact_mod_cast NeZero.ne t)
    (by exact_mod_cast NeZero.ne w)
  simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, sum_const, card_univ, nsmul_eq_mul,
    site_card, mul_inv_cancel₀ hv]

end TorusGreenLemmas

theorem TorusGreen.proof : TorusGreen.Stmt := by
  intro t w _ _ _ _
  dsimp only
  let v : ℝ := (t : ℝ) * w
  let G : Matrix (Site t w) (Site t w) ℝ := greenMatrix
  let D := siteGradient t w
  let A := Dᵀ * D
  let J : Matrix (Site t w) (Site t w) ℝ := Matrix.of (fun _ _ => v⁻¹)
  let P := D * G * Dᵀ
  have hAG : A * G = 1 - J := laplacian_greenMatrix
  have hGA : G * A = 1 - J := greenMatrix_laplacian
  have hGT : Gᵀ = G := greenMatrix_transpose
  have hPT : Pᵀ = P := by
    simp only [P, transpose_mul, transpose_transpose, hGT, Matrix.mul_assoc]
  have hG : G.PosSemidef := greenMatrix_posSemidef
  have hP : P.PosSemidef := by
    simpa only [P, conjTranspose_eq_transpose_of_trivial] using hG.mul_mul_conjTranspose_same D
  have hDJ : D * J = 0 := by
    ext e y
    change (siteGradient t w *ᵥ fun _ => v⁻¹) e = 0
    rw [gradient_apply, sub_self]
  have hp : P * P = P := by
    calc
      P * P = D * (G * A) * G * Dᵀ := by simp only [P, A, Matrix.mul_assoc]
      _ = P := by rw [hGA, Matrix.mul_sub, hDJ, Matrix.mul_one, sub_zero]
  have ht : P.trace = v - 1 := by
    calc
      P.trace = (A * G).trace := trace_mul_cycle D G Dᵀ
      _ = v - 1 := by rw [hAG, trace_sub, trace_one, site_card, constant_trace]
  have hr : P.rank = t * w - 1 := by
    have ht' : (P.rank : ℝ) = v - 1 := (trace_eq_rank_of_idempotent P hp).symm.trans ht
    have hn : 1 ≤ t * w := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (NeZero.ne t) (NeZero.ne w))
    exact_mod_cast (show (P.rank : ℝ) = ((t * w - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub hn, Nat.cast_one, Nat.cast_mul, ht'])
  refine ⟨omega_pos, green_mean, hGT, hG, hAG, hGA, fun x => ?_, trace_greenMatrix,
    trace_greenMatrix_sq, hPT, hP, hp, hr, (edge_sq_sum P hPT hp).trans ht, ?_⟩
  · rw [laplacian_apply, laplacian_green]
  · rintro rfl
    refine ⟨fun ⟨x, i⟩ => ?_, fun ⟨i, b⟩ => ?_⟩
    · change (siteGradient t t * G * (siteGradient t t)ᵀ) (x, i) (x, i) = _
      rw [edge_diag, square_step_value]
      ring
    · rw [reduce_signed]
      cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, green_even] <;>
        exact square_step_value i

end SigmaModel.Bg
