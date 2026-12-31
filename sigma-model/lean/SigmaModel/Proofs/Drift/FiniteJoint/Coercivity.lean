module

public import SigmaModel.Statements.Drift.FiniteParts
public import SigmaModel.Proofs.Drift.TorusIntegrals.Cutoff
import Mathlib.Tactic.Linarith

/-!
# Coercivity of the joint spin action for DriftFiniteJointLaplace, L2217

The discrepancy at the output pin controls the common fine-spin direction.
-/

public section

namespace SigmaModel.DriftFiniteJoint

open DriftTorus
open scoped Matrix

private theorem norm_sub_sq_triangle {E : Type} [NormedAddCommGroup E] (a b c : E) :
    ‖a - c‖ ^ 2 ≤ 2 * (‖a - b‖ ^ 2 + ‖b - c‖ ^ 2) := by
  have h' := norm_sub_le (a - b) (c - b)
  rw [sub_sub_sub_cancel_right, norm_sub_rev c b] at h'
  exact (pow_le_pow_left₀ (norm_nonneg _) h' 2).trans (by
    nlinarith only [sq_nonneg (‖a-b‖ - ‖b-c‖)])

theorem mean_close_to_pin {X : Type} [Fintype X] {n : ℕ}
    (Q : X → ℝ) (hQ : ∑ x, Q x = 1) (hQ₀ : ∀ x, 0 ≤ Q x)
    (q : Config X n) (o : X) :
    ‖(∑ x, Q x • (q x : Amb n)) - (q o : Amb n)‖ ≤
      Real.sqrt (pinnedSq o (fun x => (q x : Amb n))) := by
  have he : (∑ x, Q x • (q x : Amb n)) - (q o : Amb n) =
      ∑ x, Q x • ((q x : Amb n) - (q o : Amb n)) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hQ, one_smul]
  rw [he]
  let D := pinnedSq o (fun x => (q x : Amb n))
  have hpoint (x : X) : ‖(q x : Amb n) - (q o : Amb n)‖ ≤ Real.sqrt D := by
    rw [Real.le_sqrt (norm_nonneg _) (pinnedSq_nonneg o (fun x => (q x : Amb n)))]
    exact chord_sq_le_pinned o (fun x => (q x : Amb n)) x
  have hsum := norm_sum_le Finset.univ (fun x : X => Q x • ((q x : Amb n) - (q o : Amb n)))
  refine hsum.trans ?_
  calc
    _ ≤ ∑ x, Q x * Real.sqrt D := by
      apply Finset.sum_le_sum
      intro x _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hQ₀ x)]
      exact mul_le_mul_of_nonneg_left (hpoint x) (hQ₀ x)
    _ = _ := by rw [← Finset.sum_mul, hQ, one_mul]

theorem normalized_mean_close {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m e : E) (he : ‖e‖ = 1) (hm : m ≠ 0) :
    ‖‖m‖⁻¹ • m - e‖ ≤ 2 * ‖m - e‖ := by
  have hpos := norm_pos_iff.mpr hm
  have hs : ‖‖m‖⁻¹ • m - m‖ = |1 - ‖m‖| := by
    have he' : ‖m‖⁻¹ • m - m = (‖m‖⁻¹ - 1) • m := by rw [sub_smul, one_smul]
    rw [he', norm_smul, Real.norm_eq_abs, ← abs_of_nonneg (norm_nonneg m), ← abs_mul]
    rw [abs_of_nonneg (norm_nonneg m)]
    congr 1
    rw [sub_mul, inv_mul_cancel₀ hpos.ne', one_mul]
  have h := norm_sub_le (‖m‖⁻¹ • m - m) (e - m)
  rw [sub_sub_sub_cancel_right, hs, norm_sub_rev e m] at h
  have hb : |1 - ‖m‖| ≤ ‖m - e‖ := by
    rw [← he, abs_sub_comm]
    exact abs_norm_sub_norm_le m e
  linarith

theorem joint_chord_bound {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
    (Q : Matrix Y X ℝ) (hQ : ∀ y, ∑ x, Q y x = 1) (hQ₀ : ∀ y x, 0 ≤ Q y x)
    (q : Config X n) (v : Config Y n) (i : X) (j : Y)
    (hm : ∀ y, (∑ x, Q y x • (q x : Amb n)) ≠ 0) :
    let D := pinnedSq i (fun x => (q x : Amb n))
    let m (y : Y) := ∑ x, Q y x • (q x : Amb n)
    let R := ∑ y, ‖(v y : Amb n) - ‖m y‖⁻¹ • m y‖ ^ 2
    (∑ x, ‖(q x : Amb n) - (v j : Amb n)‖ ^ 2) +
      (∑ y, ‖(v y : Amb n) - (v j : Amb n)‖ ^ 2) ≤
        32 * (Fintype.card X + Fintype.card Y : ℝ) * (D + R) := by
  intro D m R
  have hD : 0 ≤ D := pinnedSq_nonneg _ _
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmean (y : Y) : ‖‖m y‖⁻¹ • m y - (q i : Amb n)‖ ^ 2 ≤ 4 * D := by
    have h := (normalized_mean_close (m y) (q i : Amb n) (by simp) (hm y)).trans
      (mul_le_mul_of_nonneg_left (mean_close_to_pin (Q y) (hQ y) (hQ₀ y) q i) (by norm_num))
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt hD]
    ring
  have hv (y : Y) : ‖(v y : Amb n) - (q i : Amb n)‖ ^ 2 ≤ 2 * (R + 4 * D) := by
    have h := norm_sub_sq_triangle (v y : Amb n) (‖m y‖⁻¹ • m y) (q i : Amb n)
    have hr : ‖(v y : Amb n) - ‖m y‖⁻¹ • m y‖ ^ 2 ≤ R :=
      Finset.single_le_sum (f := fun z : Y => ‖(v z : Amb n) - ‖m z‖⁻¹ • m z‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ y)
    linarith [hmean y]
  have hf (x : X) : ‖(q x : Amb n) - (v j : Amb n)‖ ^ 2 ≤ 32 * (D + R) := by
    have h := norm_sub_sq_triangle (q x : Amb n) (q i : Amb n) (v j : Amb n)
    rw [norm_sub_rev (q i : Amb n) (v j : Amb n)] at h
    have hx : ‖(q x : Amb n) - (q i : Amb n)‖ ^ 2 ≤ D :=
      chord_sq_le_pinned i (fun x => (q x : Amb n)) x
    linarith [hx, hv j]
  have hc (y : Y) : ‖(v y : Amb n) - (v j : Amb n)‖ ^ 2 ≤ 32 * (D + R) := by
    have h := norm_sub_sq_triangle (v y : Amb n) (q i : Amb n) (v j : Amb n)
    rw [norm_sub_rev (q i : Amb n) (v j : Amb n)] at h
    linarith [hv y, hv j]
  calc
    _ ≤ (∑ _ : X, 32 * (D + R)) + ∑ _ : Y, 32 * (D + R) :=
      add_le_add (Finset.sum_le_sum fun x _ => hf x) (Finset.sum_le_sum fun y _ => hc y)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end SigmaModel.DriftFiniteJoint
