module

public import SigmaModel.Statements.Pred.Forms
public import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths
public import SigmaModel.Proofs.Tools.TorusDist.Sums
import SigmaModel.Proofs.Obs.Classes.SquareTorus
import Mathlib.Algebra.Order.Chebyshev

/-! Displacement estimates on a torus, P2:L2386–2392. -/

public section

namespace SigmaModel.Pred.Poincare

open Compact Bg Bg.PathGeometry

private theorem step_sum {R : ℕ} [NeZero R] (f : Site R R → ℝ)
    (a : Site R R) (μ : Fin 2) (b : Bool) :
    (∑ x, (f (x + a + (if b then step R R μ else -step R R μ)) - f (x + a))^2) ≤
      dirichlet f := by
  have hshift (v : Site R R) (F : Site R R → ℝ) :
      (∑ x, F (x + v)) = ∑ x, F x :=
    Fintype.sum_equiv (Equiv.addRight v) _ _ fun _ => rfl
  rw [hshift a (fun x => (f (x + (if b then step R R μ else -step R R μ)) - f x)^2)]
  have hpos : (∑ x : Site R R, (f (x + step R R μ) - f x)^2) ≤ dirichlet f := by
    unfold dirichlet
    change _ ≤ ∑ e : Site R R × Fin 2, (f (e.1 + step R R e.2) - f e.1)^2
    rw [Fintype.sum_prod_type (fun e : Site R R × Fin 2 =>
      (f (e.1 + step R R e.2) - f e.1)^2)]
    apply Finset.sum_le_sum
    intro x _
    exact Finset.single_le_sum (f := fun j : Fin 2 => (f (x + step R R j) - f x)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ μ)
  cases b
  · simp only [Bool.false_eq_true, ite_false, ← sub_eq_add_neg]
    calc
      _ = ∑ x : Site R R, (f (x + step R R μ) - f x)^2 := by
        rw [← hshift (-step R R μ) (fun x => (f (x + step R R μ) - f x)^2)]
        apply Finset.sum_congr rfl
        intro x _
        rw [← sub_eq_add_neg, sub_add_cancel, ← neg_sub, neg_sq]
      _ ≤ _ := hpos
  · simpa using hpos

/-- The global sum of squared differences under a translation costs the squared length
of a shortest path times the Dirichlet form. -/
theorem translation_energy {R : ℕ} [NeZero R] (f : Site R R → ℝ) (z : Site R R) :
    (∑ x, (f (x + z) - f x)^2) ≤ (siteDist 0 z : ℝ)^2 * dirichlet f := by
  let v := centeredSite z
  let n := (coordinatePath v).length
  let d (x : Site R R) (j : Fin n) :=
    f (x + reduceSite R R (pathOffset v (j.val+1))) -
      f (x + reduceSite R R (pathOffset v j.val))
  have htel (x : Site R R) : ∑ j : Fin n, d x j = f (x + z) - f x := by
    change (∑ j : Fin n, (fun k : ℕ =>
      f (x + reduceSite R R (pathOffset v (k+1))) -
        f (x + reduceSite R R (pathOffset v k))) j.val) = _
    rw [Fin.sum_univ_eq_sum_range (fun k =>
      f (x + reduceSite R R (pathOffset v (k+1))) -
        f (x + reduceSite R R (pathOffset v k))), Finset.sum_range_sub (fun k =>
          f (x + reduceSite R R (pathOffset v k)))]
    simp only [n, offset_end, offset_zero, map_zero, add_zero, v, reduce_centered]
  have hstep (j : Fin n) : (∑ x, d x j ^ 2) ≤ dirichlet f := by
    simp only [d, offset_succ v j, map_add, ← add_assoc, reduce_signed]
    exact step_sum f _ _ _
  calc
    _ ≤ ∑ x, (n : ℝ) * ∑ j : Fin n, d x j ^ 2 := by
      apply Finset.sum_le_sum
      intro x _
      rw [← htel]
      simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := d x))
    _ = (n : ℝ) * ∑ j : Fin n, ∑ x, d x j ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (n : ℝ) * ∑ _j : Fin n, dirichlet f := by
      gcongr with j
      exact hstep j
    _ = _ := by
      have hn : n = siteDist 0 z := by simpa [n, v] using path_length (0 : Site R R) z
      simp [hn, pow_two, mul_assoc]

private theorem row_zero_identity {R : ℕ} [NeZero R] (D : Matrix (Site R R) (Site R R) ℝ)
    (hs : D.transpose = D) (hz : ∀ x, ∑ y, D x y = 0) (f : Site R R → ℝ) :
    quadratic D f = - (∑ x, ∑ y, D x y * (f y - f x)^2) / 2 := by
  have hD (x y : Site R R) : D x y = D y x := (congrFun (congrFun hs y) x)
  have hc (y : Site R R) : ∑ x, D x y = 0 := by
    simpa only [hD _ y] using hz y
  have h₁ : (∑ x, ∑ y, D x y * f x ^ 2) = 0 := by
    simp_rw [← Finset.sum_mul, hz, zero_mul, Finset.sum_const_zero]
  have h₂ : (∑ x, ∑ y, D x y * f y ^ 2) = 0 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hc, zero_mul, Finset.sum_const_zero]
  have he (x y : Site R R) : D x y * (f y - f x)^2 =
      D x y * f x ^ 2 + D x y * f y ^ 2 - 2 * (f x * D x y * f y) := by ring
  simp only [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    h₁, h₂, zero_add, zero_sub, neg_neg, quadratic]
  ring

/-- A symmetric zero-row-sum matrix with exponentially bounded entries has a
Dirichlet-relative quadratic estimate, uniformly on square tori. -/
theorem torus_form_bound {rate : ℝ} (hr : 0 < rate) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℕ) [NeZero R] (M : ℝ), 0 ≤ M →
      ∀ D : Matrix (Site R R) (Site R R) ℝ, D.transpose = D →
      (∀ x, ∑ y, D x y = 0) →
      (∀ x y, |D x y| ≤ M * Real.exp (-rate * siteDist x y)) →
      ∀ f, |quadratic D f| ≤ C * M * dirichlet f := by
  let φ (n : ℕ) := (n : ℝ)^2 * Real.exp (-rate * n)
  have hs : Summable (fun n : ℕ => ((n : ℝ) + 1) * φ n) := by
    have h2 := Real.summable_pow_mul_exp_neg_nat_mul 2 hr
    have h3 := Real.summable_pow_mul_exp_neg_nat_mul 3 hr
    refine (h3.add h2).congr fun n => ?_
    dsimp [φ]
    ring
  let C := 1 + 4 * ∑' n : ℕ, ((n : ℝ) + 1) * φ n
  have hC : 0 < C := by dsimp [C, φ]; positivity
  refine ⟨C, hC, fun R _ M hM D hD hz he f => ?_⟩
  have hd : 0 ≤ dirichlet f := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmass : (∑ z : Site R R, φ (siteDist 0 z)) ≤ C := by
    have hh := (Tools.sum_graphDist (Periods.square R R) 0 φ
      (fun n => by dsimp [φ]; positivity) hs).2
    rw [tsum_fintype] at hh
    simp only [SquareTorus.graphDist_eq] at hh
    dsimp [C]
    linarith
  have hdisp (x z : Site R R) : siteDist x (x+z) = siteDist 0 z := by
    rw [dist_centered, dist_centered, add_comm x z, add_sub_cancel_right, sub_zero]
  have hrow (x : Site R R) : (∑ y, |D x y| * (f y - f x)^2) ≤
      ∑ z, M * Real.exp (-rate * siteDist 0 z) * (f (x+z) - f x)^2 := by
    rw [← Fintype.sum_equiv (Equiv.addLeft x)
      (fun z => |D x (x+z)| * (f (x+z) - f x)^2)
      (fun y => |D x y| * (f y - f x)^2) (fun _ => rfl)]
    apply Finset.sum_le_sum
    intro z _
    exact mul_le_mul_of_nonneg_right (by rw [← hdisp x z]; exact he x (x+z)) (sq_nonneg _)
  calc
    |quadratic D f| ≤ ∑ x, ∑ y, |D x y| * (f y - f x)^2 := by
      rw [row_zero_identity D hD hz, abs_div, abs_neg, abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      refine (div_le_self (abs_nonneg _) (by norm_num)).trans ?_
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      apply Finset.sum_congr rfl
      intro y _
      rw [abs_mul, abs_of_nonneg (sq_nonneg (f y - f x))]
    _ ≤ ∑ x, ∑ z, M * Real.exp (-rate * siteDist 0 z) * (f (x+z) - f x)^2 :=
      Finset.sum_le_sum fun x _ => hrow x
    _ = ∑ z, (M * Real.exp (-rate * siteDist 0 z)) * ∑ x, (f (x+z) - f x)^2 := by
      rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ ≤ ∑ z, (M * Real.exp (-rate * siteDist 0 z)) *
        ((siteDist 0 z : ℝ)^2 * dirichlet f) :=
      Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (translation_energy f z)
        (by positivity)
    _ = (∑ z, φ (siteDist 0 z)) * M * dirichlet f := by
      simp only [Finset.sum_mul, φ]; apply Finset.sum_congr rfl; intro z _; ring
    _ ≤ _ := by gcongr

end SigmaModel.Pred.Poincare



