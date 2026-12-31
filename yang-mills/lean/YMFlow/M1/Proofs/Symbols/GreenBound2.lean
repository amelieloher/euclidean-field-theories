module

public import YMFlow.M1.Proofs.Symbols.GreenBound
import YMFlow.Lib.Haar.Haar01
public import YMFlow.Lib.Misc.Misc11

/-!
# `Green`: the term `z = 0` and the terms `z ≠ 0`
-/

@[expose] public section

namespace YMFlow.M1.Symbols

open YMFlow Matrix

theorem one_sub_mul_le {a b : ℝ} (ha1 : a ≤ 1) (hb1 : b ≤ 1) :
    1 - a * b ≤ (1 - a) + (1 - b) := by nlinarith [mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 hb1)]

theorem one_sub_prod_le {ι : Type} (s : Finset ι) (y : ι → ℝ) (h0 : ∀ a ∈ s, 0 ≤ y a)
    (h1 : ∀ a ∈ s, y a ≤ 1) : 1 - ∏ a ∈ s, y a ≤ ∑ a ∈ s, (1 - y a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hs1 : ∏ a ∈ s, y a ≤ 1 :=
      Finset.prod_le_one (fun a h => h0 a (Finset.mem_insert_of_mem h))
        fun a h => h1 a (Finset.mem_insert_of_mem h)
    have := one_sub_mul_le (h1 a (Finset.mem_insert_self _ _)) hs1
    have ih' := ih (fun a h => h0 a (Finset.mem_insert_of_mem h)) fun a h => h1 a (Finset.mem_insert_of_mem h)
    linarith

theorem one_sub_pow_le {y : ℝ} (h0 : 0 ≤ y) (p : ℕ) : 1 - y ^ p ≤ p * (1 - y) := by
  have := one_add_mul_le_pow (a := y - 1) (by linarith) p
  have e : 1 + (y - 1) = y := by ring
  rw [e] at this
  linarith

theorem zero_mem_centredCube {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : (0 : Pt ℤ) ∈ centredCube ℓ := by
  rw [Lib.Haar.mem_centredCube_iff]
  intro α
  simp only [Pi.zero_apply]
  omega

theorem fineMom_zero (b j : ℕ) (k : Dir → ℝ) (α : Dir) :
    fineMom b j k 0 α = k α / ((b : ℝ) ^ j) := by
  simp [fineMom]

theorem sqn_fineMom_zero (b j : ℕ) (k : Dir → ℝ) :
    Lib.Misc.sqn (fineMom b j k 0) = Lib.Misc.sqn k / ((b : ℝ) ^ j) ^ 2 := by
  unfold Lib.Misc.sqn
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [fineMom_zero, div_pow]

/-- `|T̂_{ii}(k_0)|² / ℓ²`. -/
noncomputable def aval (b r j : ℕ) (i : Dir) (k : Dir → ℝ) : ℝ :=
  ‖dirichletAvg (b ^ j) (fineMom b j k 0 i : ℂ)‖ ^ 2 *
    ∏ α, ‖dirichletAvg (b ^ j) (fineMom b j k 0 α : ℂ)‖ ^ (2 * r)

theorem norm_tdiag_zero_sq {b : ℕ} (hb : Odd b) (r j : ℕ) (i : Dir) (k : Dir → ℝ) :
    ‖tdiag b r j i (fineMom b j k 0)‖ ^ 2 = ((b : ℝ) ^ j) ^ 2 * aval b r j i k := by
  unfold tdiag aval
  have e : (∏ α, ‖dirichletAvg (b ^ j) (fineMom b j k 0 α : ℂ)‖ ^ r) ^ 2 =
      ∏ α, ‖dirichletAvg (b ^ j) (fineMom b j k 0 α : ℂ)‖ ^ (2 * r) := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun α _ => by rw [← pow_mul, mul_comm]
  rw [norm_That_diag b r j hb, mul_pow, mul_pow, e]
  ring

theorem aval_le_one {b : ℕ} (hb : Odd b) (r j : ℕ) (i : Dir) (k : Dir → ℝ) : aval b r j i k ≤ 1 := by
  unfold aval
  have hbj : Odd (b ^ j) := hb.pow
  have h1 := norm_dirichletAvg_le_one hbj (fineMom b j k 0 i)
  refine mul_le_one₀ (pow_le_one₀ (norm_nonneg _) h1) (by positivity) ?_
  exact Finset.prod_le_one (fun _ _ => by positivity) fun α _ =>
    pow_le_one₀ (norm_nonneg _) (norm_dirichletAvg_le_one hbj _)

theorem aval_ge {b : ℕ} (hb : Odd b) (r j : ℕ) (i : Dir) (k : Dir → ℝ) (hk : k ∈ kbox) :
    (2 / Real.pi) ^ (2 * (4 * r + 1)) ≤ aval b r j i k := by
  have hLpos : (0 : ℝ) < (b : ℝ) ^ j := by have := hb.pos; positivity
  have h := alias_zero_lower b r j hb k hk i
  have h1 : ‖That b r j (realK (fineMom b j k 0)) i i‖ ^ 2 = ((b : ℝ) ^ j) ^ 2 * aval b r j i k :=
    norm_tdiag_zero_sq hb r j i k
  have h2 := pow_le_pow_left₀ (by positivity) h 2
  rw [h1, mul_pow] at h2
  have h3 : ((2 / Real.pi) ^ (4 * r + 1)) ^ 2 * ((b : ℝ) ^ j) ^ 2 ≤ ((b : ℝ) ^ j) ^ 2 * aval b r j i k := h2
  rw [pow_mul']
  nlinarith [pow_pos hLpos 2]

theorem one_sub_aval_le {b : ℕ} (hb : Odd b) (r j : ℕ) (i : Dir) (k : Dir → ℝ) :
    1 - aval b r j i k ≤ (2 + 2 * r) * Lib.Misc.sqn k / 8 := by
  have hbj : Odd (b ^ j) := hb.pow
  have hLpos : (0 : ℝ) < (b : ℝ) ^ j := by have := hb.pos; positivity
  set x : Dir → ℝ := fun α => ‖dirichletAvg (b ^ j) (fineMom b j k 0 α : ℂ)‖ with hxdef
  have hx0 : ∀ α, 0 ≤ x α := fun α => norm_nonneg _
  have hx1 : ∀ α, x α ≤ 1 := fun α => norm_dirichletAvg_le_one hbj _
  have hx2 : ∀ α, 1 - x α ≤ k α ^ 2 / 8 := by
    intro α
    have h := one_sub_le_norm_dirichletAvg hbj (fineMom b j k 0 α)
    have e : ((b ^ j : ℕ) : ℝ) ^ 2 * (fineMom b j k 0 α) ^ 2 / 8 = k α ^ 2 / 8 := by
      rw [fineMom_zero]
      push_cast
      field_simp
    simp only [hxdef]
    linarith
  have hsq1 : ∀ α, k α ^ 2 ≤ Lib.Misc.sqn k := fun α =>
    Finset.single_le_sum (f := fun i => k i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ α)
  have hA : aval b r j i k = x i ^ 2 * ∏ α, x α ^ (2 * r) := rfl
  have h1 : 1 - x i ^ 2 ≤ 2 * (k i ^ 2 / 8) := by
    have := one_sub_pow_le (hx0 i) 2
    have := hx2 i
    push_cast at *
    linarith
  have h2 : 1 - ∏ α, x α ^ (2 * r) ≤ 2 * r * (Lib.Misc.sqn k / 8) := by
    refine (one_sub_prod_le Finset.univ _ (fun α _ => pow_nonneg (hx0 α) _)
      (fun α _ => pow_le_one₀ (hx0 α) (hx1 α))).trans ?_
    calc ∑ α, (1 - x α ^ (2 * r)) ≤ ∑ α : Dir, ((2 * r : ℕ) : ℝ) * (k α ^ 2 / 8) :=
          Finset.sum_le_sum fun α _ => (one_sub_pow_le (hx0 α) (2 * r)).trans
            (mul_le_mul_of_nonneg_left (hx2 α) (by positivity))
      _ = 2 * r * (Lib.Misc.sqn k / 8) := by
          rw [← Finset.mul_sum, ← Finset.sum_div]
          push_cast
          rfl
  have h3 := one_sub_mul_le (a := x i ^ 2) (b := ∏ α, x α ^ (2 * r)) (pow_le_one₀ (hx0 i) (hx1 i))
    (Finset.prod_le_one (fun α _ => pow_nonneg (hx0 α) _) fun α _ => pow_le_one₀ (hx0 α) (hx1 α))
  have := hsq1 i
  rw [hA]
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  nlinarith

end YMFlow.M1.Symbols
