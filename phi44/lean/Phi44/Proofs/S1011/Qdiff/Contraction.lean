module

public import Phi44.Proofs.S1011.Qdiff.Norm
public import Phi44.Defs.S8a.StepObjects
import Phi44.Proofs.S12.OneLink.Kernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Four decaying matrix factors preserve the quartic row norm
(paper line 3664). -/

open Finset Matrix Real

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N]
variable {ρ : ℝ} {F : (Fin 4 → TorusSite (b * N)) → ℝ}

@[expose] public noncomputable def qdiffKernel (b : ℕ) {N : ℕ} [NeZero b] [NeZero N]
    (ρ : ℝ) (x : TorusSite (b * N)) (y : TorusSite N) : ℝ :=
  exp (-ρ * torusDist x (scaleSite b y) / b)

private theorem qdiff_weight_transport (hρ : 0 ≤ ρ)
    (xs : Fin 4 → TorusSite (b * N)) (ys : Fin 4 → TorusSite N) :
    qdiffWeight ρ ys * (∏ j, qdiffKernel b ρ (xs j) (ys j)) ≤
      qdiffWeight ρ xs * (∏ j, qdiffKernel b (ρ / 4) (xs j) (ys j)) := by
  let d (j : Fin 4) := torusDist (xs j) (scaleSite b (ys j))
  let X := ∑ j : Fin 3, torusDist (xs 0) (xs j.succ)
  let Y := ∑ j : Fin 3, torusDist (ys 0) (ys j.succ)
  let R := ∑ j, d j
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast NeZero.pos b
  have ht (j : Fin 3) : (b : ℝ) * torusDist (ys 0) (ys j.succ) ≤
      d 0 + torusDist (xs 0) (xs j.succ) + d j.succ := by
    rw [← oneLink_dist_scale]
    have h₁ := coercive_dist_triangle (scaleSite b (ys 0)) (xs 0) (xs j.succ)
    have h₂ := coercive_dist_triangle (scaleSite b (ys 0)) (xs j.succ) (scaleSite b (ys j.succ))
    rw [torusDist_comm (scaleSite b (ys 0)) (xs 0)] at h₁
    dsimp only [d]
    linarith only [h₁, h₂]
  have hsum : (b : ℝ) * Y ≤ X + 3 * R := by
    have hn (j : Fin 4) : 0 ≤ d j := coercive_dist_nonneg _ _
    dsimp only [X, Y, R]
    simp only [Fin.sum_univ_three, Fin.sum_univ_four]
    have h₀ := ht 0
    have h₁ := ht 1
    have h₂ := ht 2
    change _ ≤ d 0 + _ + d 1 at h₀
    change _ ≤ d 0 + _ + d 2 at h₁
    change _ ≤ d 0 + _ + d 3 at h₂
    linarith only [h₀, h₁, h₂, hn 1, hn 2, hn 3]
  have hX : X ≤ (b : ℝ) * X :=
    le_mul_of_one_le_left (sum_nonneg fun _ _ => coercive_dist_nonneg _ _) hb'
  simp only [qdiffKernel, qdiffWeight, ← exp_sum, ← exp_add, ← sum_div, ← mul_sum]
  apply exp_le_exp.mpr
  change ρ * Y / 4 + -ρ * R / b ≤ ρ * X / 4 + -(ρ / 4) * R / b
  apply (mul_le_mul_iff_right₀ hb).mp
  have he := mul_le_mul_of_nonneg_left (hsum.trans (add_le_add hX (le_refl (3 * R)))) hρ
  field_simp
  nlinarith only [he]

private theorem qdiff_kernel_sum_left (hρ : 0 < ρ) (y : TorusSite N) :
    ∑ x, qdiffKernel b (ρ / 4) x y ≤ convexExpMass (ρ / (4 * b)) := by
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  have he (x : TorusSite (b * N)) :
      -(ρ / 4) * torusDist x (scaleSite b y) / b =
        -(ρ / (4 * b)) * torusDist (scaleSite b y) x := by
    rw [torusDist_comm x (scaleSite b y)]
    ring
  simpa only [qdiffKernel, he] using convex_sum_exp (ρ / (4 * b)) (by positivity) (scaleSite b y)

private theorem qdiff_kernel_sum_right (hρ : 0 < ρ) (x : TorusSite (b * N)) :
    ∑ y, qdiffKernel b (ρ / 4) x y ≤ convexExpMass (ρ / (4 * b)) := by
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  calc
    _ ≤ ∑ u, exp (-(ρ / 4) * torusDist x u / b) :=
      oneLink_sum_scale_le _ (fun _ => exp_nonneg _)
    _ ≤ _ := by
      simpa only [show ∀ z : ℝ, -(ρ / 4) * z / b = -(ρ / (4 * b)) * z from fun z => by ring]
        using convex_sum_exp (ρ / (4 * b)) (by positivity) x

/-- A weighted row bound for contractions. The input coefficient
can bound either a product or a difference of two products. -/
public theorem qdiff_contract_estimate (hρ : 0 < ρ) {A : ℝ} (hA : 0 ≤ A)
    {G : (Fin 4 → TorusSite N) → ℝ}
    (hG : ∀ ys, |G ys| ≤
      A * ∑ xs, |F xs| * ∏ j, qdiffKernel b ρ (xs j) (ys j)) :
    norm4 ρ G ≤ A * convexExpMass (ρ / (4 * b)) ^ 4 * norm4 ρ F := by
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  let K := qdiffKernel b (N := N) (ρ / 4)
  let S := convexExpMass (ρ / (4 * b))
  have hS : 0 < S := convexExpMass_pos (by positivity)
  have hrow (x : TorusSite (b * N)) :
      (∑ xs : Fin 3 → TorusSite (b * N), qdiffWeight ρ (Fin.cons x xs) * |F (Fin.cons x xs)|) ≤ norm4 ρ F := by
    rw [qdiff_norm_eq]
    exact le_ciSup (f := fun z : TorusSite (b * N) =>
      ∑ xs : Fin 3 → TorusSite (b * N), qdiffWeight ρ (Fin.cons z xs) * |F (Fin.cons z xs)|)
        (Set.finite_range _).bddAbove x
  rw [qdiff_norm_eq]
  apply ciSup_le
  intro y
  have hp (ys : Fin 3 → TorusSite N) :
      qdiffWeight ρ (Fin.cons y ys) * |G (Fin.cons y ys)| ≤
        A * ∑ xs, qdiffWeight ρ xs * |F xs| * ∏ j, K (xs j) ((Fin.cons y ys : Fin 4 → TorusSite N) j) := by
    refine (mul_le_mul_of_nonneg_left (hG _) (exp_nonneg _)).trans ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hA
    rw [mul_sum]
    refine sum_le_sum fun xs _ => ?_
    change qdiffWeight ρ (Fin.cons y ys) *
      (|F xs| * ∏ j, qdiffKernel b ρ (xs j) ((Fin.cons y ys : Fin 4 → TorusSite N) j)) ≤ _
    calc
      _ = |F xs| * (qdiffWeight ρ (Fin.cons y ys) *
        ∏ j, qdiffKernel b ρ (xs j) ((Fin.cons y ys : Fin 4 → TorusSite N) j)) := by ring
      _ ≤ |F xs| * (qdiffWeight ρ xs * ∏ j, K (xs j) ((Fin.cons y ys : Fin 4 → TorusSite N) j)) :=
        mul_le_mul_of_nonneg_left (qdiff_weight_transport hρ.le xs (Fin.cons y ys)) (abs_nonneg _)
      _ = _ := by ring
  have hmass (xs : Fin 4 → TorusSite (b * N)) :
      ∑ ys : Fin 3 → TorusSite N, ∏ j, K (xs j) ((Fin.cons y ys : Fin 4 → TorusSite N) j) ≤ K (xs 0) y * S ^ 3 := by
    simp only [Fin.prod_univ_succ (n := 3), Fin.cons_zero, Fin.cons_succ, ← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (exp_nonneg _)
    rw [← Fintype.prod_sum (f := fun (i : Fin 3) (z : TorusSite N) => K (xs i.succ) z)]
    calc
      _ ≤ ∏ _i : Fin 3, S :=
        prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => exp_nonneg _)
          (fun i _ => qdiff_kernel_sum_right hρ (xs i.succ))
      _ = _ := by simp
  calc
    _ ≤ ∑ ys : Fin 3 → TorusSite N, A * ∑ xs, qdiffWeight ρ xs * |F xs| *
          ∏ j, K (xs j) ((Fin.cons y ys : Fin 4 → TorusSite N) j) := sum_le_sum fun ys _ => hp ys
    _ = A * ∑ xs, (qdiffWeight ρ xs * |F xs|) * ∑ ys : Fin 3 → TorusSite N,
          ∏ j, K (xs j) ((Fin.cons y ys : Fin 4 → TorusSite N) j) := by
      rw [← mul_sum, sum_comm]
      simp only [← mul_sum]
    _ ≤ A * ∑ xs, (qdiffWeight ρ xs * |F xs|) * (K (xs 0) y * S ^ 3) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun xs _ =>
        mul_le_mul_of_nonneg_left (hmass xs) (mul_nonneg (exp_nonneg _) (abs_nonneg _))) hA
    _ = A * S ^ 3 * ∑ x, K x y *
        ∑ xs : Fin 3 → TorusSite (b * N), qdiffWeight ρ (Fin.cons x xs) * |F (Fin.cons x xs)| := by
      rw [← (Fin.consEquiv (fun _ : Fin 4 => TorusSite (b * N))).sum_comp, Fintype.sum_prod_type]
      simp only [mul_sum, Fin.consEquiv_apply, Fin.cons_zero]
      refine sum_congr rfl fun x _ => sum_congr rfl fun xs _ => ?_
      change A * (qdiffWeight ρ (Fin.cons x xs) * |F (Fin.cons x xs)| * (K x y * S ^ 3)) = _
      ring
    _ ≤ A * S ^ 3 * ∑ x, K x y * norm4 ρ F :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (hrow x) (exp_nonneg _)) (mul_nonneg hA (pow_nonneg hS.le _))
    _ ≤ _ := by
      rw [← sum_mul]
      calc
        _ ≤ A * S ^ 3 * (S * norm4 ρ F) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (qdiff_kernel_sum_left hρ y) qdiff_norm_nonneg)
            (mul_nonneg hA (pow_nonneg hS.le _))
        _ = _ := by change A * S ^ 3 * (S * norm4 ρ F) = A * S ^ 4 * norm4 ρ F; ring

private theorem qdiff_product_difference {A B W : Fin 4 → ℝ} {U δ : ℝ}
    (hA : ∀ j, |A j| ≤ U * W j)
    (hB : ∀ j, |B j| ≤ U * W j) (hAB : ∀ j, |A j - B j| ≤ δ * W j) :
    |(∏ j, A j) - ∏ j, B j| ≤ (4 * U ^ 3 * δ) * ∏ j, W j := by
  let T (i j : Fin 4) := if j = i then A j - B j else if j < i then A j else B j
  have he : (∏ j, A j) - ∏ j, B j = ∑ i, ∏ j, T i j := by
    norm_num [Fin.sum_univ_four, Fin.prod_univ_four, T]
    ring
  have ht (i : Fin 4) :
      |∏ j, T i j| ≤ (U ^ 3 * δ) * ∏ j, W j := by
    rw [abs_prod]
    refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) (g := fun j =>
      (if j = i then δ else U) * W j) (fun j _ => ?_)).trans_eq ?_
    · by_cases hj : j = i
      · simpa only [T, ite_eq_left hj] using hAB j
      · simp only [T, ite_eq_right hj]
        split_ifs
        · exact hA j
        · exact hB j
    · rw [prod_mul_distrib, ← prod_erase_mul _ (fun j => if j = i then δ else U) (mem_univ i)]
      congr 1
      have h : (∏ j ∈ univ.erase i, if j = i then δ else U) = U ^ 3 := by
        rw [show (∏ j ∈ univ.erase i, if j = i then δ else U) =
          ∏ _j ∈ univ.erase i, U from prod_congr rfl fun j hj => ite_eq_right (ne_of_mem_erase hj),
          prod_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
      rw [h]
      simp
  rw [he]
  refine ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ht i)).trans_eq ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The norm bound on the difference of two four-fold contractions,
obtained by changing the four factors one at a time. -/
public theorem qdiff_contract_difference (hρ : 0 < ρ) {U δ : ℝ} (hU : 0 ≤ U) (hδ : 0 ≤ δ)
    {A B : Matrix (TorusSite (b * N)) (TorusSite N) ℝ}
    (hA : ∀ x y, |A x y| ≤ U * qdiffKernel b ρ x y)
    (hB : ∀ x y, |B x y| ≤ U * qdiffKernel b ρ x y)
    (hAB : ∀ x y, |A x y - B x y| ≤ δ * qdiffKernel b ρ x y) :
    norm4 ρ (fun ys => contract (fun _ => A) F ys - contract (fun _ => B) F ys) ≤
      (4 * U ^ 3 * δ) * convexExpMass (ρ / (4 * b)) ^ 4 * norm4 ρ F := by
  apply qdiff_contract_estimate hρ (by positivity)
  intro ys
  simp only [contract, ← sum_sub_distrib, ← mul_sub, mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun xs _ => ?_)
  rw [abs_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (qdiff_product_difference (fun j => hA (xs j) (ys j)) (fun j => hB (xs j) (ys j))
      (fun j => hAB (xs j) (ys j))) (abs_nonneg _)

end Phi44.Proofs
