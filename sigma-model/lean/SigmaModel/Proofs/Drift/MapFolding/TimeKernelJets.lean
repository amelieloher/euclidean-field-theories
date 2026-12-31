module

public import SigmaModel.Proofs.Drift.MapFolding.TimeInverse
import SigmaModel.Proofs.Bg.Kernels.Algebra.KernelAlgebra

/-!
# Uniform row and column bounds for inverse time jets

L2317–L2325, L2348 and L2430. The inverse recurrence uses only
matrix products and finite sums, so it preserves the weighted kernel norm.
-/

public section

open Finset Filter SigmaModel.Bg
open scoped Matrix Matrix.Norms.Operator Topology

namespace SigmaModel.DriftMapFold

abbrev MatrixKernelBound {X : Type} (dist : X → X → ℝ) (a : ℝ)
    (C : Matrix X X ℝ) (r c : ℝ) : Prop := KernelBound dist a C r c

private theorem kernel_matrix_mul {X : Type} [Fintype X] {dist : X → X → ℝ}
    {a r s : ℝ} (ha : 0 ≤ a) (hd : ∀ x y, 0 ≤ dist x y)
    (ht : ∀ x y z, dist x z ≤ dist x y + dist y z) (hr : 0 ≤ r) (hs : 0 ≤ s)
    {C D : Matrix X X ℝ} (hC : MatrixKernelBound dist a C r r)
    (hD : MatrixKernelBound dist a D s s) :
    MatrixKernelBound dist a (C * D) (r * s) (r * s) := by
  have h := (KernelProduct.proof X X X ℝ dist dist dist a C D r r s s
    ha hr hr hs hs hd hd ht hC hD).2
  have hm : (fun x z => ∑' y, C x y * D y z) = (C * D : Matrix X X ℝ) := by
    funext x z
    exact tsum_fintype _
  rwa [hm] at h

private theorem kernel_matrix_smul {X : Type} [Fintype X] {dist : X → X → ℝ}
    {a B : ℝ} (r : ℝ) {C : Matrix X X ℝ} (hC : MatrixKernelBound dist a C B B) :
    MatrixKernelBound dist a (r • C) (|r| * B) (|r| * B) := by
  constructor
  · intro x
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    rw [tsum_fintype]
    calc
      _ = |r| * ∑ y, Real.exp (a * dist x y) * ‖C x y‖ := by
        rw [mul_sum]
        refine sum_congr rfl fun y _ => ?_
        simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [tsum_fintype] using (hC.1 x).2)
        (abs_nonneg _)
  · intro y
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    rw [tsum_fintype]
    calc
      _ = |r| * ∑ x, Real.exp (a * dist x y) * ‖C x y‖ := by
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [tsum_fintype] using (hC.2 y).2)
        (abs_nonneg _)

private theorem kernel_matrix_sum {X Z : Type} [Fintype X] {dist : X → X → ℝ}
    {a : ℝ} (s : Finset Z) (C : Z → Matrix X X ℝ) (B : Z → ℝ)
    (h : ∀ z ∈ s, MatrixKernelBound dist a (C z) (B z) (B z)) :
    MatrixKernelBound dist a (∑ z ∈ s, C z : Matrix X X ℝ) (∑ z ∈ s, B z) (∑ z ∈ s, B z) := by
  constructor
  · intro x
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    simp only [tsum_fintype] at *
    calc
      _ ≤ ∑ y, ∑ z ∈ s, Real.exp (a * dist x y) * ‖C z x y‖ := by
        apply sum_le_sum
        intro y _
        have he : ‖(∑ z ∈ s, C z : Matrix X X ℝ) x y‖ ≤ ∑ z ∈ s, ‖C z x y‖ := by
          rw [Matrix.sum_apply]
          exact norm_sum_le _ _
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
      _ = ∑ z ∈ s, ∑ y, Real.exp (a * dist x y) * ‖C z x y‖ := sum_comm
      _ ≤ _ := sum_le_sum fun z hz => by simpa only [tsum_fintype] using ((h z hz).1 x).2
  · intro y
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    simp only [tsum_fintype] at *
    calc
      _ ≤ ∑ x, ∑ z ∈ s, Real.exp (a * dist x y) * ‖C z x y‖ := by
        apply sum_le_sum
        intro x _
        have he : ‖(∑ z ∈ s, C z : Matrix X X ℝ) x y‖ ≤ ∑ z ∈ s, ‖C z x y‖ := by
          rw [Matrix.sum_apply]
          exact norm_sum_le _ _
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
      _ = ∑ z ∈ s, ∑ x, Real.exp (a * dist x y) * ‖C z x y‖ := sum_comm
      _ ≤ _ := sum_le_sum fun z hz => by simpa only [tsum_fintype] using ((h z hz).2 y).2

private theorem kernel_bound_enlarge {X : Type} {dist : X → X → ℝ}
    {a B D : ℝ} {C : Matrix X X ℝ} (hC : MatrixKernelBound dist a C B B) (h : B ≤ D) :
    MatrixKernelBound dist a C D D :=
  ⟨fun x => ⟨(hC.1 x).1, (hC.1 x).2.trans h⟩, fun y => ⟨(hC.2 y).1, (hC.2 y).2.trans h⟩⟩

theorem time_inverse_kernel_bound {M D : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {X : Type} [Fintype X] [DecidableEq X] (dist : X → X → ℝ)
        {a : ℝ} (_ha : 0 ≤ a) (_hd : ∀ x y, 0 ≤ dist x y)
        (_ht : ∀ x y z, dist x z ≤ dist x y + dist y z)
        (H : ℝ → Matrix X X ℝ) (u : ℝ),
        ContDiffAt ℝ n H u → (∀ᶠ t in 𝓝 u, IsUnit (H t)) →
        MatrixKernelBound dist a ((H u)⁻¹ : Matrix X X ℝ) M M →
        (∀ j, 0 < j → j ≤ n → MatrixKernelBound dist a (iteratedDeriv j H u) D D) →
        ∀ j ≤ n, MatrixKernelBound dist a
          (iteratedDeriv j (fun t => ((H t)⁻¹ : Matrix X X ℝ)) u) K K := by
  induction n with
  | zero =>
    refine ⟨M, hM, ?_⟩
    intro X _ _ dist a ha hd ht H u hHu hUnit hC hJ j hj
    have hj' : j = 0 := Nat.eq_zero_of_le_zero hj
    simpa only [hj', iteratedDeriv_zero] using hC
  | succ n ih =>
    obtain ⟨K, hK, hk⟩ := ih
    let B := ∑ k ∈ range (n + 1), ((n + 1).choose (k + 1) : ℝ) * (D * K)
    have hB : 0 ≤ B := sum_nonneg fun _ _ => by positivity
    refine ⟨K + M * B, by positivity, ?_⟩
    intro X _ _ dist a ha hd ht H u hHu hUnit hC hJ j hj
    have hkn := hk dist ha hd ht H u (hHu.of_le (by exact_mod_cast n.le_succ)) hUnit hC
      (fun k hk' hkₙ => hJ k hk' (hkₙ.trans n.le_succ))
    by_cases hle : j ≤ n
    · exact kernel_bound_enlarge (hkn j hle) (le_add_of_nonneg_right (mul_nonneg hM hB))
    have hje : j = n + 1 := by omega
    subst j
    let C := fun t => (H t)⁻¹
    let S (k : ℕ) : Matrix X X ℝ := ((n + 1).choose (k + 1) : ℝ) •
      (iteratedDeriv (k + 1) H u * iteratedDeriv (n - k) C u)
    have hs (k : ℕ) (hk' : k ∈ range (n + 1)) :
        MatrixKernelBound dist a (S k) (((n + 1).choose (k + 1) : ℝ) * (D * K))
          (((n + 1).choose (k + 1) : ℝ) * (D * K)) := by
      have hmul := kernel_matrix_mul ha hd ht hD hK
        (hJ (k + 1) (by omega) (by have := mem_range.mp hk'; omega))
        (hkn (n - k) (Nat.sub_le _ _))
      have hcast : (0 : ℝ) ≤ (n + 1).choose (k + 1) := Nat.cast_nonneg _
      simpa only [S, abs_of_nonneg hcast] using
        kernel_matrix_smul ((n + 1).choose (k + 1) : ℝ) hmul
    have hsum := kernel_matrix_sum (range (n + 1)) S _ hs
    have hmul := kernel_matrix_mul ha hd ht hM hB hC hsum
    have hneg := kernel_matrix_smul (-1) hmul
    have he := time_inverse_recurrence H u n hHu hUnit
    change iteratedDeriv (n + 1) C u = _ at he
    change MatrixKernelBound dist a (iteratedDeriv (n + 1) C u) _ _
    rw [he]
    have hEq : (∑ k ∈ range (n + 1), (n + 1).choose (k + 1) *
        iteratedDeriv (k + 1) H u * iteratedDeriv (n-k) C u) = ∑ k ∈ range (n + 1), S k := by
      refine sum_congr rfl fun k _ => ?_
      simp only [S, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, Matrix.mul_assoc]
    rw [hEq]
    have hh : MatrixKernelBound dist a (-C u * ∑ k ∈ range (n + 1), S k) (M * B) (M * B) := by
      simpa only [neg_smul, one_smul, abs_neg, abs_one, one_mul, neg_mul] using hneg
    exact kernel_bound_enlarge hh (le_add_of_nonneg_left hK)

theorem time_precision_smooth {X : Type} [Fintype X] [DecidableEq X]
    (H₀ H₁ H₂ : Matrix X X ℝ) (u : ℝ) (n : ℕ) :
    ContDiffAt ℝ n (fun t : ℝ => H₀ + t • H₁ + t ^ 2 • H₂) u :=
  (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)).add
    ((contDiffAt_id.pow 2).smul contDiffAt_const)

theorem time_precision_jet_bound {X : Type} [Fintype X] [DecidableEq X]
    (dist : X → X → ℝ) {a B : ℝ} (hB : 0 ≤ B)
    (H₀ H₁ H₂ : Matrix X X ℝ) (h₁ : MatrixKernelBound dist a H₁ B B)
    (h₂ : MatrixKernelBound dist a H₂ B B) {u : ℝ} (hu : |u| ≤ 1) (j : ℕ) (hj : 0 < j) :
    MatrixKernelBound dist a
      (iteratedDeriv j (fun t : ℝ => (H₀ + t • H₁ + t ^ 2 • H₂ : Matrix X X ℝ)) u)
      (3 * B) (3 * B) := by
  let f (t : ℝ) := t
  let g (t : ℝ) := t ^ 2
  have hf : ContDiffAt ℝ j f u := contDiffAt_id
  have hg : ContDiffAt ℝ j g u := contDiffAt_id.pow 2
  have he : iteratedDeriv j (fun t : ℝ => H₀ + t • H₁ + t ^ 2 • H₂) u =
      iteratedDeriv j f u • H₁ + iteratedDeriv j g u • H₂ := by
    have h01 : ContDiffAt ℝ j (fun t => H₀ + f t • H₁) u :=
      contDiffAt_const.add (hf.smul contDiffAt_const)
    have h₂' : ContDiffAt ℝ j (fun t => g t • H₂) u := hg.smul contDiffAt_const
    have h₁' : ContDiffAt ℝ j (fun t => f t • H₁) u := hf.smul contDiffAt_const
    change iteratedDeriv j (fun t => (H₀ + f t • H₁) + g t • H₂) u = _
    rw [iteratedDeriv_fun_add h01 h₂',
      iteratedDeriv_fun_add contDiffAt_const h₁',
      iteratedDeriv_const, ite_eq_right hj.ne', zero_add,
      iteratedDeriv_smul_const hf, iteratedDeriv_smul_const hg]
  have hfi : |iteratedDeriv j f u| ≤ 1 := by
    simp only [f, iteratedDeriv_fun_id, ite_eq_right hj.ne']
    split_ifs <;> norm_num
  have hgi : |iteratedDeriv j g u| ≤ 2 := by
    by_cases h₁ : j = 1
    · subst j
      simp only [g, iteratedDeriv_pow]
      norm_num
      exact hu
    by_cases h₂ : j = 2
    · subst j
      norm_num [g, iteratedDeriv_pow, Nat.descFactorial]
    have hj' : 2 < j := by omega
    simp [g, iteratedDeriv_pow, Nat.descFactorial_eq_zero_iff_lt.mpr hj']
  let K (z : Bool) := if z then iteratedDeriv j f u • H₁ else iteratedDeriv j g u • H₂
  let M (z : Bool) := if z then |iteratedDeriv j f u| * B else |iteratedDeriv j g u| * B
  have hK (z : Bool) (_ : z ∈ univ) : MatrixKernelBound dist a (K z) (M z) (M z) := by
    cases z
    · exact kernel_matrix_smul _ h₂
    · exact kernel_matrix_smul _ h₁
  have h := kernel_matrix_sum univ K M hK
  simp only [Fintype.sum_bool, K, M, Bool.false_eq_true, ite_true, ite_false] at h
  rw [he]
  refine kernel_bound_enlarge h ?_
  nlinarith only [mul_le_mul_of_nonneg_right hfi hB, mul_le_mul_of_nonneg_right hgi hB]

end SigmaModel.DriftMapFold
