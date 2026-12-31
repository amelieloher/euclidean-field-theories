module

public import SigmaModel.Statements.Pred.Forms
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul

/-! Rectangular weighted Poincaré inequality, P2:L2398. -/

public section

namespace SigmaModel.Pred.Poincare

private theorem line_difference (u : ℕ → ℝ) (a : ℕ) (i j : Fin a) :
    (u i - u j)^2 ≤ (a : ℝ) * ∑ k : Fin a, (u (k.val + 1) - u k)^2 := by
  have hor (i j : Fin a) (hij : i ≤ j) :
      (u j - u i)^2 ≤ (a : ℝ) * ∑ k : Fin a, (u (k.val + 1) - u k)^2 := by
    let s := Finset.Ico (i : ℕ) (j : ℕ)
    have htel : ∑ k ∈ s, (u (k + 1) - u k) = u j - u i := by
      rw [Finset.sum_Ico_eq_sub _ hij, Finset.sum_range_sub, Finset.sum_range_sub]
      ring
    have hsub : s ⊆ Finset.range a := fun k hk =>
      Finset.mem_range.mpr ((Finset.mem_Ico.mp hk).2.trans j.isLt)
    have he := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun k => (u (k + 1) - u k)^2) (fun _ _ _ => sq_nonneg _)
    rw [← Fin.sum_univ_eq_sum_range] at he
    rw [← htel]
    refine (sq_sum_le_card_mul_sum_sq (s := s) (f := fun k => u (k+1) - u k)).trans ?_
    apply mul_le_mul _ he (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    exact_mod_cast (Finset.card_le_card hsub |>.trans_eq (Finset.card_range a))
  rcases le_total i j with hij | hji
  · rw [← neg_sub, neg_sq]; exact hor i j hij
  · exact hor j i hji

private theorem pair_sum (u : ℕ → ℕ → ℝ) {a b N : ℕ} (ha : a ≤ N) (hb : b ≤ N) :
    (∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin a, ∑ l : Fin b, (u i j - u k l)^2) ≤
      2 * (N : ℝ)^4 *
        ((∑ i : Fin a, ∑ j : Fin b, (u (i.val+1) j - u i j)^2) +
         (∑ i : Fin a, ∑ j : Fin b, (u i (j.val+1) - u i j)^2)) := by
  let E₀ (j : Fin b) := ∑ i : Fin a, (u (i.val+1) j - u i j)^2
  let E₁ (i : Fin a) := ∑ j : Fin b, (u i (j.val+1) - u i j)^2
  have hA (j : Fin b) : 0 ≤ E₀ j := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB (i : Fin a) : 0 ≤ E₁ i := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp (i : Fin a) (j : Fin b) (k : Fin a) (l : Fin b) :
      (u i j - u k l)^2 ≤ 2 * ((a : ℝ) * E₀ j + (b : ℝ) * E₁ k) := by
    have h₀ := line_difference (fun i => u i j) a i k
    have h₁ := line_difference (u k) b j l
    change (u i j - u k j)^2 ≤ (a : ℝ) * E₀ j at h₀
    change (u k j - u k l)^2 ≤ (b : ℝ) * E₁ k at h₁
    nlinarith [sq_nonneg ((u i j - u k j) - (u k j - u k l))]
  have hcoef₀ : (a : ℝ)^3 * b ≤ (N : ℝ)^4 := by
    calc
      _ ≤ (N : ℝ)^3 * N := by gcongr
      _ = _ := by ring
  have hcoef₁ : (b : ℝ)^3 * a ≤ (N : ℝ)^4 := by
    calc
      _ ≤ (N : ℝ)^3 * N := by gcongr
      _ = _ := by ring
  calc
    _ ≤ ∑ _i : Fin a, ∑ j : Fin b, ∑ k : Fin a, ∑ _l : Fin b,
        2 * ((a : ℝ) * E₀ j + (b : ℝ) * E₁ k) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hp i j k l
    _ = 2 * ((a : ℝ)^3 * b * ∑ j, E₀ j + (b : ℝ)^3 * a * ∑ i, E₁ i) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    _ ≤ _ := by
      rw [Finset.sum_comm (f := fun (i : Fin a) (j : Fin b) => (u (i.val+1) j - u i j)^2)]
      change _ ≤ 2 * (N : ℝ)^4 * ((∑ j, E₀ j) + ∑ i, E₁ i)
      have h₀ := mul_le_mul_of_nonneg_right hcoef₀
        (show 0 ≤ ∑ j : Fin b, E₀ j from Finset.sum_nonneg fun j _ => hA j)
      have h₁ := mul_le_mul_of_nonneg_right hcoef₁
        (show 0 ≤ ∑ i : Fin a, E₁ i from Finset.sum_nonneg fun i _ => hB i)
      nlinarith

/-- Squared norm on a rectangular array, with upper bound on the normalized weights.
The energy includes forward differences at the boundary. -/
theorem rectangle_poincare (u : ℕ → ℕ → ℝ) {a b N : ℕ} (ha : a ≤ N) (hb : b ≤ N)
    {W : ℝ} (hW : 0 ≤ W) (w : Fin a × Fin b → ℝ)
    (hw : ∀ x, 0 ≤ w x ∧ w x ≤ W) (hw1 : ∑ x, w x = 1) :
    let m := ∑ x : Fin a × Fin b, w x * u x.1 x.2
    let E := (∑ i : Fin a, ∑ j : Fin b, (u (i.val+1) j - u i j)^2) +
      (∑ i : Fin a, ∑ j : Fin b, (u i (j.val+1) - u i j)^2)
    (∑ x : Fin a × Fin b, u x.1 x.2 ^ 2) ≤
      4 * W * (N : ℝ)^4 * E + 2 * (N : ℝ)^2 * m^2 := by
  classical
  dsimp only
  let S := Fin a × Fin b
  let f (x : S) := u x.1 x.2
  let m := ∑ x : S, w x * f x
  let E := (∑ i : Fin a, ∑ j : Fin b, (u (i.val+1) j - u i j)^2) +
      (∑ i : Fin a, ∑ j : Fin b, (u i (j.val+1) - u i j)^2)
  change (∑ x : S, f x^2) ≤ 4 * W * (N : ℝ)^4 * E + 2 * (N : ℝ)^2 * m^2
  have hp (x : S) : (f x - m)^2 ≤ ∑ y : S, w y * (f x - f y)^2 := by
    have he : f x - m = ∑ y : S, w y * (f x - f y) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, m]
      rw [hw1, one_mul]
    rw [he]
    refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s := Finset.univ)
      (r := fun y : S => w y * (f x - f y)) (f := w)
      (g := fun y : S => w y * (f x - f y)^2)
      (fun y _ => (hw y).1) (fun y _ => mul_nonneg (hw y).1 (sq_nonneg _))
      (fun y _ => by ring_nf; exact le_rfl)).trans_eq ?_
    rw [hw1, one_mul]
  have hfluct : (∑ x : S, (f x - m)^2) ≤ W * (2 * (N : ℝ)^4 * E) := by
    calc
      _ ≤ ∑ x : S, ∑ y : S, w y * (f x - f y)^2 :=
        Finset.sum_le_sum fun x _ => hp x
      _ ≤ ∑ x : S, ∑ y : S, W * (f x - f y)^2 :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_right (hw y).2 (sq_nonneg _)
      _ = W * ∑ x : S, ∑ y : S, (f x - f y)^2 := by simp only [Finset.mul_sum]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hW
        simp only [Fintype.sum_prod_type, f, S]
        exact pair_sum u ha hb
  have hcard : (Fintype.card S : ℝ) ≤ (N : ℝ)^2 := by
    simp only [S, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, pow_two]
    gcongr
  calc
    _ ≤ ∑ x : S, (2 * (f x - m)^2 + 2 * m^2) :=
      Finset.sum_le_sum fun x _ => by nlinarith [sq_nonneg (f x - 2 * m)]
    _ = 2 * (∑ x : S, (f x - m)^2) + (Fintype.card S : ℝ) * (2 * m^2) := by
      simp [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by
      have := mul_le_mul_of_nonneg_right hcard (show 0 ≤ 2 * m^2 by positivity)
      linarith

end SigmaModel.Pred.Poincare



