module

public import Phi44.Statements.S7.BlockAveragePlaneWave
public import Phi44.Statements.Foundations.Fnd.Fourier
import Phi44.Proofs.Foundations.S7.RefMat.BlockAverage
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Squared alias weights

The estimate needed in paper lines 645 and 656 follows from Parseval on the
fine torus applied to the adjoint of the block average on one coarse wave.
-/

open scoped Matrix ComplexConjugate
open Complex

namespace Phi44.Proofs

private noncomputable def refWave {N : ℕ} (j x : TorusSite N) : ℂ :=
  exp (wavePhase j x * I)

private theorem refWave_norm {N : ℕ} (j x : TorusSite N) : ‖refWave j x‖ = 1 :=
  norm_exp_ofReal_mul_I _

private def refAliasIndex {s N : ℕ} (j : TorusSite N) (k : Fin 4 → Fin s) :
    TorusSite (s * N) := fun c => (((j c).val + N * (k c).val : ℕ) : ZMod (s * N))

private theorem refAliasIndex_val {s N : ℕ} [NeZero s] [NeZero N]
    (j : TorusSite N) (k : Fin 4 → Fin s) (c : Fin 4) :
    (refAliasIndex j k c).val = (j c).val + N * (k c).val := by
  rw [refAliasIndex, ZMod.val_natCast]
  apply Nat.mod_eq_of_lt
  calc
    _ < N + N * (k c).val := Nat.add_lt_add_right (ZMod.val_lt (j c)) _
    _ = N * ((k c).val + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    _ ≤ s * N := by rw [Nat.mul_comm s N]; exact Nat.mul_le_mul_left N (k c).isLt

private theorem refAliasIndex_injective {s N : ℕ} [NeZero s] [NeZero N] (j : TorusSite N) :
    Function.Injective (refAliasIndex (s := s) j) := by
  intro k k' h
  funext c
  apply Fin.ext
  have hc := congrArg (fun x : TorusSite (s * N) => (x c).val) h
  simp only [refAliasIndex_val, Nat.add_left_cancel_iff] at hc
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos N) hc

private noncomputable def adjWave {s N : ℕ} [NeZero N] (j : TorusSite N) (x : TorusSite (s * N)) : ℂ :=
  ∑ y, (blockAvg s N y x : ℂ) * refWave j y

private theorem adjWave_coeff {s N : ℕ} [NeZero s] [NeZero N]
    (h : GaussianReference.planeWave.Stmt) (hs : Odd s) (j : TorusSite N) (k : Fin 4 → Fin s) :
    torusFourier (adjWave (s := s) j) (refAliasIndex j k) =
      ((s : ℝ) * aliasF s (torusMomentum j) k : ℂ) * (N : ℂ) ^ 4 := by
  have hw (y : TorusSite N) :
      ∑ x, (blockAvg s N y x : ℂ) * conj (refWave (refAliasIndex j k) x) =
        ((s : ℝ) * aliasF s (torusMomentum j) k : ℂ) * conj (refWave j y) := by
    have hh := congrArg (starRingEnd ℂ) (h s hs N j k y)
    simpa only [refWave, wavePhase, refAliasIndex_val, Nat.cast_mul, ofReal_natCast,
      map_sum, map_mul, conj_ofReal, conj_natCast] using hh
  have hc (z : TorusSite (s * N)) :
      exp (-(wavePhase (refAliasIndex j k) z * I)) = conj (refWave (refAliasIndex j k) z) := by
    simp only [refWave, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]
  simp only [torusFourier, hc, adjWave, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ y, refWave j y * ∑ x, (blockAvg s N y x : ℂ) * conj (refWave (refAliasIndex j k) x) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ _ : TorusSite N, ((s : ℝ) * aliasF s (torusMomentum j) k : ℂ) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [hw, mul_left_comm, mul_conj', refWave_norm, ofReal_one, one_pow, mul_one]
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        show Fintype.card (TorusSite N) = N ^ 4 by simp [TorusSite, ZMod.card]]
      push_cast
      ring

private theorem adjWave_norm_sum {s N : ℕ} [NeZero s] [NeZero N]
    (hs : Odd s) (j : TorusSite N) :
    ∑ x : TorusSite (s * N), ‖adjWave j x‖ ^ 2 = ((s : ℝ) ^ 2)⁻¹ * (N : ℝ) ^ 4 := by
  have hTT := blockAvgMulTranspose s hs N
  have hcoef (y z : TorusSite N) :
      ∑ x, (blockAvg s N y x : ℂ) * (blockAvg s N z x : ℂ) =
        if y = z then ((s : ℂ) ^ 2)⁻¹ else 0 := by
    have h := congrArg (fun M : Matrix (TorusSite N) (TorusSite N) ℝ => (M y z : ℂ)) hTT
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, ofReal_sum, ofReal_mul,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, apply_ite Complex.ofReal,
      ofReal_inv, ofReal_pow, ofReal_natCast, ofReal_zero, ofReal_one,
      mul_ite, mul_one, mul_zero] using h
  apply ofReal_injective
  push_cast
  calc
    _ = ∑ x : TorusSite (s * N), adjWave j x * conj (adjWave j x) := by
      simp only [mul_conj']
    _ = ∑ y : TorusSite N, ∑ z : TorusSite N, (refWave j z * conj (refWave j y)) *
          ∑ x : TorusSite (s * N), (blockAvg s N y x : ℂ) * (blockAvg s N z x : ℂ) := by
      simp only [adjWave, map_sum, map_mul, conj_ofReal, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => by ring
    _ = _ := by
      simp only [hcoef, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        mul_conj', refWave_norm, one_pow, ofReal_one, one_mul, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, show Fintype.card (TorusSite N) = N ^ 4 by
          simp [TorusSite, ZMod.card]]
      push_cast
      ring

/-- The nonnegative squared alias weights have total mass at most one. -/
public theorem aliasF_sq_sum_le_one (hp : GaussianReference.planeWave.Stmt)
    (hf : TorusFourier.Stmt) {s N : ℕ} [NeZero s] [NeZero N] (hs : Odd s) (j : TorusSite N) :
    ∑ k : Fin 4 → Fin s, aliasF s (torusMomentum j) k ^ 2 ≤ 1 := by
  classical
  have hn := (hf (s * N)).2.2.1 (adjWave (s := s) j)
  rw [adjWave_norm_sum hs] at hn
  have hs0 : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hscale : ∑ l : TorusSite (s * N), ‖torusFourier (adjWave (s := s) j) l‖ ^ 2 =
      (s : ℝ) ^ 2 * (N : ℝ) ^ 8 := by
    have hmul := congrArg (((↑(s * N) : ℝ) ^ 4) * ·) hn
    have hside : ((↑(s * N) : ℝ) ^ 4) ≠ 0 := by
      rw [Nat.cast_mul]
      exact pow_ne_zero _ (mul_ne_zero hs0.ne' hN0.ne')
    rw [← mul_assoc ((↑(s * N) : ℝ) ^ 4) (((↑(s * N) : ℝ) ^ 4)⁻¹),
      mul_inv_cancel₀ hside, one_mul] at hmul
    rw [← hmul, Nat.cast_mul]
    field_simp [hs0.ne']
  have hb : (∑ k : Fin 4 → Fin s,
        ‖torusFourier (adjWave (s := s) j) (refAliasIndex j k)‖ ^ 2) ≤
      ∑ l : TorusSite (s * N), ‖torusFourier (adjWave (s := s) j) l‖ ^ 2 := by
    let F (l : TorusSite (s * N)) := ‖torusFourier (adjWave (s := s) j) l‖ ^ 2
    change (∑ k, F (refAliasIndex j k)) ≤ ∑ l, F l
    rw [← Finset.sum_image (f := F) (s := Finset.univ)
      (fun a _ b _ hab => refAliasIndex_injective j hab)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  simp_rw [adjWave_coeff hp hs, norm_mul, norm_real, Real.norm_eq_abs, norm_pow,
    Complex.norm_natCast, mul_pow, sq_abs] at hb
  rw [hscale] at hb
  have he (k : Fin 4 → Fin s) :
      ((s : ℝ) ^ 2 * aliasF s (torusMomentum j) k ^ 2) * ((N : ℝ) ^ 4) ^ 2 =
        ((s : ℝ) ^ 2 * (N : ℝ) ^ 8) * aliasF s (torusMomentum j) k ^ 2 := by ring
  simp_rw [he, ← Finset.mul_sum] at hb
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < (s : ℝ) ^ 2 * (N : ℝ) ^ 8)).mp
    (hb.trans_eq (mul_one _).symm)

end Phi44.Proofs
