module

public import YMFlow.M456.Statements.Common

/-!
# Reduction to real fields (x.linearsolution, step 1 of the notes)

All the fields of the statement are `a • ξ` for a real field `a` and a fixed `ξ` of the Lie algebra: the test
field, its images under kernels and polynomials of kernels (`act_smul_const`, `polyApply_smul_const`), its
restriction (`restrictBox_smul_const`); the inner product splits (`lieInner_smul_const`).
-/

@[expose] public section

noncomputable section

open Polynomial

namespace YMFlow.M456.Proofs.LinearSolution

open M456

variable {N : ℕ}

/-- The field `a • ξ`. -/
def sF (a : Field ℤ ℝ) (ξ : Lie N) : Field ℤ (Lie N) := fun e => a e • ξ

theorem testField_eq (q : Plaq ℤ) (ξ : Lie N) : testField q ξ = sF (curlTest q) ξ := rfl

theorem act_smul_const (Kk : Kern) (a : Field ℤ ℝ) (ξ : Lie N)
    (hs : ∀ e, Summable fun f => Kk e f * a f) : Kk.act (sF a ξ) = sF (Kk.act a) ξ := by
  funext e
  simp only [Kern.act, sF, smul_smul, smul_eq_mul]
  exact (hs e).tsum_smul_const ξ

theorem sF_sub (a b : Field ℤ ℝ) (ξ : Lie N) : sF a ξ - sF b ξ = sF (a - b) ξ := by
  funext e; simp [sF, sub_smul]

theorem restrictBox_smul_const (r : ℕ) (a : Field ℤ ℝ) (ξ : Lie N) :
    restrictBox r (sF a ξ) = sF (restrictBox r a) ξ := by
  funext e; by_cases h : InBox r e <;> simp [restrictBox, sF, h]

theorem lieInner_smul_const (a b : Field ℤ ℝ) (ξ ξ' : Lie N) :
    lieInner (sF a ξ) (sF b ξ') = l2inner a b * inner ℝ ξ ξ' := by
  unfold lieInner l2inner sF
  rw [← tsum_mul_right]
  refine tsum_congr fun e => ?_
  rw [real_inner_smul_left, real_inner_smul_right]; ring

/-- A class of real fields stable under the kernel, on which its rows are summable. -/
theorem iterate_smul_const (Kk : Kern) (S : Set (Field ℤ ℝ)) (hS : ∀ b ∈ S, Kk.act b ∈ S)
    (hrow : ∀ b ∈ S, ∀ e, Summable fun f => Kk e f * b f) (a : Field ℤ ℝ) (ha : a ∈ S) (ξ : Lie N) (n : ℕ) :
    (Kk.act (M := Lie N))^[n] (sF a ξ) = sF ((Kk.act (M := ℝ))^[n] a) ξ ∧
      (Kk.act (M := ℝ))^[n] a ∈ S := by
  induction n with
  | zero => exact ⟨rfl, ha⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1]
    exact ⟨act_smul_const Kk _ ξ (hrow _ ih.2), hS _ ih.2⟩

theorem polyApply_smul_const (Kk : Kern) (S : Set (Field ℤ ℝ)) (hS : ∀ b ∈ S, Kk.act b ∈ S)
    (hrow : ∀ b ∈ S, ∀ e, Summable fun f => Kk e f * b f) (a : Field ℤ ℝ) (ha : a ∈ S) (ξ : Lie N)
    (P : ℝ[X]) : polyKern Kk P (sF a ξ) = sF (polyApply P (Kk.act (M := ℝ)) a) ξ := by
  unfold polyKern polyApply
  funext e
  simp only [sF, Finset.sum_apply, Pi.smul_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(iterate_smul_const Kk S hS hrow a ha ξ i).1]
  simp [sF, smul_smul]

end YMFlow.M456.Proofs.LinearSolution
