module

public import SigmaModel.Proofs.Geom.WeightedPaths.Fractional
public import Mathlib.Algebra.BigOperators.Fin

/-!
# WeightedPathExpansion and WeightedPathRows

P2:L5661–5666, L5713, L5745–5751. Split the labelled paths into
their first edge and the remaining path, and iterate the row bound.
-/

public section

namespace SigmaModel

open Finset

namespace WeightedPaths

variable {X E : Type} [DecidableEq X]

private theorem product_cons (k : ℕ) (src dst : E → X) (w : ℕ → E → ℝ)
    (x : X) (v : Fin (k + 1) → X) (a : E) (e : Fin k → E) :
    pathProduct (k + 1) src dst w (Fin.cons x v) (Fin.cons a e) =
      if src a = x ∧ dst a = v 0 then
        w 0 a * pathProduct k src dst (fun l => w (l + 1)) v e
      else 0 := by
  unfold pathProduct
  simp only [Fin.forall_fin_succ, Fin.prod_univ_succ, Fin.castSucc_zero, Fin.cons_zero,
    Fin.cons_succ, ← Fin.succ_castSucc, Fin.val_zero, Fin.val_succ]
  by_cases h : src a = x ∧ dst a = v 0 <;>
    by_cases h' : ∀ l : Fin k, src (e l) = v l.castSucc ∧ dst (e l) = v l.succ <;>
    simp [h, h']

variable [Fintype X] [Fintype E]

private noncomputable def total (k : ℕ) (src dst : E → X) (w : ℕ → E → ℝ)
    (f : X → ℝ) (x : X) : ℝ :=
  ∑ v : Fin (k + 1) → X, ∑ e : Fin k → E,
    if v 0 = x then pathProduct k src dst w v e * f (v (Fin.last k)) else 0

private theorem total_zero (src dst : E → X) (w : ℕ → E → ℝ)
    (f : X → ℝ) (x : X) : total 0 src dst w f x = f x := by
  unfold total
  rw [← (Fin.consEquiv (fun _ : Fin 1 => X)).sum_comp, Fintype.sum_prod_type]
  simp [pathProduct, Fin.consEquiv_apply, Finset.sum_ite_eq']

private theorem total_succ (k : ℕ) (src dst : E → X) (w : ℕ → E → ℝ)
    (f : X → ℝ) (x : X) :
    total (k + 1) src dst w f x =
      pathRow src dst (w 0) (total k src dst (fun l => w (l + 1)) f) x := by
  unfold total pathRow
  rw [← (Fin.consEquiv (fun _ : Fin (k + 2) => X)).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ]
  simp_rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ x)]
  simp_rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => E)).sum_comp,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  change (∑ v : Fin (k + 1) → X, ∑ e : Fin k → E,
    pathProduct (k + 1) src dst w (Fin.cons x v) (Fin.cons a e) * f (v (Fin.last k))) = _
  simp only [product_cons]
  by_cases ha : src a = x
  · simp only [ha, true_and, ite_true, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : dst a = v 0
    · simp [hv, mul_assoc, Finset.mul_sum]
    · simp [hv, Ne.symm hv]
  · simp [ha]

private theorem recurrence_le_total (k : ℕ) (src dst : E → X) (w : ℕ → E → ℝ)
    (d : ℕ → X → ℝ) (hw : ∀ l e, 0 ≤ w l e)
    (hd : ∀ l < k, ∀ x, d l x ≤ pathRow src dst (w l) (d (l + 1)) x)
    (x : X) : d 0 x ≤ total k src dst w (d k) x := by
  induction k generalizing w d x with
  | zero => rw [total_zero]
  | succ k ih =>
    rw [total_succ]
    apply (hd 0 (Nat.zero_lt_succ _) x).trans
    unfold pathRow
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases ha : src a = x
    · simp only [ha, ite_true]
      exact mul_le_mul_of_nonneg_left
        (ih (fun l => w (l + 1)) (fun l => d (l + 1)) (fun l => hw (l + 1))
          (fun l hl => hd (l + 1) (Nat.succ_lt_succ hl)) (dst a)) (hw 0 a)
    · simp [ha]

private theorem total_le_rows (k : ℕ) (src dst : E → X) (w : ℕ → E → ℝ)
    (B : ℕ → ℝ) (hw : ∀ l e, 0 ≤ w l e) (hB : ∀ l, 0 ≤ B l)
    (hr : ∀ l < k, ∀ x, pathRow src dst (w l) (fun _ => 1) x ≤ B l)
    (x : X) : total k src dst w (fun _ => 1) x ≤ ∏ l : Fin k, B l := by
  induction k generalizing w B x with
  | zero => simp [total_zero]
  | succ k ih =>
    rw [total_succ, Fin.prod_univ_succ]
    let b := ∏ l : Fin k, B (l + 1)
    have hb : 0 ≤ b := Finset.prod_nonneg fun _ _ => hB _
    calc
      _ ≤ pathRow src dst (w 0) (fun _ => 1) x * b := by
        unfold pathRow
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun a _ => ?_
        by_cases ha : src a = x
        · simp only [ha, ite_true, mul_one]
          exact mul_le_mul_of_nonneg_left
            (ih (fun l => w (l + 1)) (fun l => B (l + 1)) (fun l => hw (l + 1))
              (fun l => hB (l + 1)) (fun l hl => hr (l + 1) (Nat.succ_lt_succ hl))
              (dst a)) (hw 0 a)
        · simp [ha]
      _ ≤ B 0 * b := mul_le_mul_of_nonneg_right (hr 0 (Nat.zero_lt_succ _) x) hb
      _ = _ := rfl

omit [Fintype X] [Fintype E] in
private theorem product_nonneg (k : ℕ) (src dst : E → X) (w : ℕ → E → ℝ)
    (hw : ∀ l e, 0 ≤ w l e) (v : Fin (k + 1) → X) (e : Fin k → E) :
    0 ≤ pathProduct k src dst w v e := by
  unfold pathProduct
  split
  · exact Finset.prod_nonneg fun i _ => hw i (e i)
  · exact le_rfl

end WeightedPaths

theorem WeightedPathExpansion.proof : WeightedPathExpansion.Stmt := by
  intro X E _ _ _ k src dst w d hw hd hr p hp hp1 x
  let f (v : Fin (k + 1) → X) (e : Fin k → E) :=
    if v 0 = x then pathProduct k src dst w v e * d k (v (Fin.last k)) else 0
  have hf : ∀ v e, 0 ≤ f v e := by
    intro v e
    dsimp only [f]
    split
    · exact mul_nonneg (WeightedPaths.product_nonneg k src dst w hw v e) (hd k _)
    · exact le_rfl
  calc
    d 0 x ^ p ≤ (∑ v, ∑ e, f v e) ^ p :=
      Real.rpow_le_rpow (hd 0 x)
        (WeightedPaths.recurrence_le_total k src dst w d hw hr x) hp.le
    _ ≤ ∑ v, (∑ e, f v e) ^ p :=
      WeightedPaths.rpow_sum_le_sum_rpow _ _ hp hp1
        (fun v _ => Finset.sum_nonneg fun e _ => hf v e)
    _ ≤ ∑ v, ∑ e, f v e ^ p :=
      Finset.sum_le_sum fun v _ =>
        WeightedPaths.rpow_sum_le_sum_rpow _ _ hp hp1 (fun e _ => hf v e)
    _ = _ := by
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun e _ => ?_
      by_cases hv : v 0 = x <;> simp [f, hv, Real.zero_rpow hp.ne']

theorem WeightedPathRows.proof : WeightedPathRows.Stmt := by
  intro X E _ _ _ k src dst w B hw hB hr x
  simpa [WeightedPaths.total] using WeightedPaths.total_le_rows k src dst w B hw hB hr x

end SigmaModel
