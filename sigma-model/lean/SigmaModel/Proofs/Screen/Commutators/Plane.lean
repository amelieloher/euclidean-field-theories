module

public import SigmaModel.Statements.Screen.Bracket
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# ScreenPlaneCommutators

The invariant trace pairing and the coordinate-plane Casimir sum at L6029–L6032.
-/

public section

open Finset Matrix

namespace SigmaModel
namespace ScreenCommutators

private theorem plane_transpose {n : ℕ} (i j : Fin n) :
    (planeGen i j).transpose = -planeGen i j := by
  simp [planeGen, transpose_sub, transpose_single, neg_sub]

private theorem comm_transpose {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.transpose = -A) (hB : B.transpose = -B) :
    (screenComm A B).transpose = -screenComm A B := by
  simp [screenComm, transpose_sub, transpose_mul, hA, hB, neg_sub]

private theorem trace_plane {n : ℕ} (i j : Fin n) (D : Matrix (Fin n) (Fin n) ℝ) :
    ((planeGen i j).transpose * D).trace / 2 = (D i j - D j i) / 2 := by
  simp [planeGen, transpose_sub, transpose_single, sub_mul, trace_sub, trace_single_mul]

private theorem trace_comm {n : ℕ} (A C : Matrix (Fin n) (Fin n) ℝ)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.transpose = -B) :
    (A.transpose * screenComm B C).trace =
      (C.transpose * screenComm A B).trace := by
  rw [← trace_transpose (C.transpose * screenComm A B), transpose_mul, transpose_transpose]
  simp only [screenComm, transpose_sub, transpose_mul, hB, neg_mul, mul_neg,
    mul_sub, sub_mul, trace_sub]
  rw [← mul_assoc, ← mul_assoc, trace_mul_cycle A.transpose C B]
  rw [trace_neg, trace_neg]
  ring

private theorem plane_entry {n : ℕ} (p : Fin n × Fin n) (i j : Fin n) :
    planeGen p.1 p.2 i j =
      (if p = (i, j) then 1 else 0) - (if p = (j, i) then 1 else 0) := by
  simp [planeGen, Matrix.single_apply, Prod.ext_iff, and_comm]

private theorem sum_plane_entry {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (∑ p ∈ planes n, D p.1 p.2 * planeGen p.1 p.2 i j) =
      (if i < j then D i j else 0) - (if j < i then D j i else 0) := by
  simp only [plane_entry, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero]
  simp [planes]

private theorem plane_expansion {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : D.transpose = -D) :
    (∑ p ∈ planes n, (D p.1 p.2) • planeGen p.1 p.2) = D := by
  have h (i j : Fin n) : D j i = -D i j :=
    congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hD
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [sum_plane_entry]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, lt_asymm hij]
  · simp only [lt_irrefl, ite_false, sub_zero]
    linarith [h i i]
  · simp [hji, lt_asymm hji, h i j]

private theorem sum_comm_coeff {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) (hB : B.transpose = -B) :
    (∑ p ∈ planes n, let C := planeGen p.1 p.2
      ((A.transpose * screenComm B C).trace / 2) • C) = screenComm A B := by
  let D := screenComm A B
  have hD : D.transpose = -D := comm_transpose hA hB
  have h (i j : Fin n) : D j i = -D i j :=
    congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hD
  change _ = D
  refine Eq.trans (sum_congr rfl ?_) (plane_expansion D hD)
  rintro ⟨i, j⟩ -
  dsimp only
  rw [trace_comm A _ hB, trace_plane]
  change ((D i j - D j i) / 2) • planeGen i j = _
  rw [h i j]
  congr 1
  ring

private theorem plane_covariance {n : ℕ} (i j k l : Fin n) :
    (∑ p ∈ planes n, planeGen p.1 p.2 k l * planeGen p.1 p.2 i j) =
      (if k = i ∧ l = j then 1 else 0) - (if l = i ∧ k = j then 1 else 0) := by
  have h (p : Fin n × Fin n) :
      planeGen p.1 p.2 k l = planeGen k l p.1 p.2 := by
    simp only [planeGen, Matrix.sub_apply, Matrix.single_apply]
    congr 1 <;> congr 1 <;> exact propext (by aesop)
  rw [sum_congr rfl (fun p _ => congrArg (· * planeGen p.1 p.2 i j) (h p))]
  have he := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j)
    (plane_expansion (planeGen k l) (plane_transpose k l))
  simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, planeGen,
    Matrix.sub_apply, Matrix.single_apply] using he

private theorem sum_sandwich {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (∑ p ∈ planes n, planeGen p.1 p.2 * M * planeGen p.1 p.2) =
      M.transpose - M.trace • 1 := by
  ext i j
  let K := fun p : Fin n × Fin n => planeGen p.1 p.2
  change (∑ p ∈ planes n, K p * M * K p) i j = _
  simp only [Matrix.sum_apply, Matrix.mul_apply, sum_mul]
  calc
    _ = ∑ k, ∑ l, M l k * ∑ p ∈ planes n, K p i l * K p k j := by
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun l _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by
      simp only [K, plane_covariance, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero,
        Matrix.sub_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      congr 1
      · simp [ite_and, sum_ite_eq]
      · simp [ite_and, Matrix.trace, Matrix.diag]

private theorem sum_double_comm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) :
    (∑ p ∈ planes n, let B := planeGen p.1 p.2
      screenComm B (screenComm A B)) = (2 * ((n : ℝ) - 2)) • A := by
  have ht : A.trace = 0 := by
    have h := congrArg Matrix.trace hA
    simp only [trace_transpose, trace_neg] at h
    linarith
  have hh := sum_sandwich (1 : Matrix (Fin n) (Fin n) ℝ)
  simp only [mul_one, transpose_one, trace_one, Fintype.card_fin] at hh
  calc
    _ = (∑ p ∈ planes n, (2 : ℝ) • (planeGen p.1 p.2 * A * planeGen p.1 p.2)) -
        (∑ p ∈ planes n, planeGen p.1 p.2 * planeGen p.1 p.2) * A -
        A * (∑ p ∈ planes n, planeGen p.1 p.2 * planeGen p.1 p.2) := by
      rw [Matrix.sum_mul, Matrix.mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun p _ => ?_
      simp only [screenComm, mul_sub, sub_mul, ← mul_assoc, two_smul]
      abel
    _ = _ := by
      rw [← smul_sum, sum_sandwich, hh, hA, ht]
      simp only [zero_smul, sub_zero, sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul,
        Matrix.mul_smul, smul_neg]
      module

end ScreenCommutators

open ScreenCommutators

theorem ScreenPlaneCommutators.proof : ScreenPlaneCommutators.Stmt := by
  intro n _ a _
  let A := planeGen a.1 a.2
  have hA := plane_transpose a.1 a.2
  constructor
  · intro b _
    exact sum_comm_coeff A _ hA (plane_transpose b.1 b.2)
  · change (∑ b ∈ planes n, ∑ p ∈ planes n, let B := planeGen b.1 b.2
      let C := screenComm B (planeGen p.1 p.2)
      ((A.transpose * C).trace / 2) • C) = _
    rw [← sum_double_comm A hA]
    refine sum_congr rfl fun b _ => ?_
    let B := planeGen b.1 b.2
    have hB := plane_transpose b.1 b.2
    have h := congrArg (screenComm B) (sum_comm_coeff A B hA hB)
    simpa only [screenComm, Matrix.mul_sum, Matrix.sum_mul, ← sum_sub_distrib,
      Matrix.mul_smul, Matrix.smul_mul, ← smul_sub] using h
end SigmaModel
