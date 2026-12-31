module

public import Phi44.Defs.S1011.TwoTori
public import Phi44.Proofs.S1011.Cum.Column

/-!
# Fourth-power mass of the covariance column

The uniform bound on the lattice sum at paper lines 3590–3597.
-/

public section

open scoped BigOperators Matrix

namespace Phi44.Proofs.Cum

private theorem sum_axis_inv_sq (s : ℝ) (hs : 1 ≤ s) (n : ℕ) :
    (∑ j ∈ Finset.range n, (1 + (j : ℝ) / s)⁻¹ ^ 2) ≤ 2 * s := by
  have hs0 : 0 < s := by linarith
  have hstep (j : ℕ) :
      (1 + (j : ℝ) / s)⁻¹ ^ 2 ≤ 2 * s ^ 2 *
        ((s + (j : ℝ))⁻¹ - (s + ((j + 1 : ℕ) : ℝ))⁻¹) := by
    have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
    have hp : 0 < s + (j : ℝ) := by positivity
    have hpp : 0 < s + (j : ℝ) + 1 := by positivity
    have he : 1 + (j : ℝ) / s = (s + j) / s := by field_simp
    rw [he, inv_div, div_pow, Nat.cast_add, Nat.cast_one, ← add_assoc]
    have hdiff : (s + (j : ℝ))⁻¹ - (s + (j : ℝ) + 1)⁻¹ =
        ((s + (j : ℝ)) * (s + (j : ℝ) + 1))⁻¹ := by
      field_simp
      ring
    rw [hdiff, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ (sq_pos_of_pos hp) (mul_pos hp hpp)).mpr
    have ha : s + (j : ℝ) + 1 ≤ 2 * (s + (j : ℝ)) := by linarith
    have hb := mul_le_mul_of_nonneg_left ha (show 0 ≤ s ^ 2 * (s + (j : ℝ)) by positivity)
    linarith only [hb]
  calc
    _ ≤ ∑ j ∈ Finset.range n, 2 * s ^ 2 * ((s + (j : ℝ))⁻¹ - (s + ((j + 1 : ℕ) : ℝ))⁻¹) :=
      Finset.sum_le_sum fun j _ => hstep j
    _ = 2 * s ^ 2 * (s⁻¹ - (s + (n : ℝ))⁻¹) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub']
      simp only [Nat.cast_zero, add_zero]
    _ ≤ 2 * s ^ 2 * s⁻¹ := by gcongr; exact sub_le_self _ (by positivity)
    _ = _ := by field_simp

private theorem sum_cdist_inv_sq {N : ℕ} [NeZero N] (x : ZMod N) (s : ℝ) (hs : 1 ≤ s) :
    (∑ y : ZMod N, (1 + (cdist x y : ℝ) / s)⁻¹ ^ 2) ≤ 4 * s := by
  classical
  have h (f : ZMod N → ZMod N) (hf : Function.Injective f) :
      (∑ y : ZMod N, (1 + ((f y).val : ℝ) / s)⁻¹ ^ 2) ≤ 2 * s := by
    refine le_trans ?_ (sum_axis_inv_sq s hs N)
    let u : ℕ → ℝ := fun j => (1 + (j : ℝ) / s)⁻¹ ^ 2
    let k : ZMod N → ℕ := fun y => (f y).val
    change (∑ y : ZMod N, u (k y)) ≤ ∑ j ∈ Finset.range N, u j
    rw [← Finset.sum_image (fun a _ b _ he => hf (ZMod.val_injective N he))]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_range.mpr (ZMod.val_lt (f y))
    · intro j _ _
      exact sq_nonneg _
  calc
    _ ≤ ∑ y : ZMod N, ((1 + ((x - y).val : ℝ) / s)⁻¹ ^ 2 +
                      (1 + ((y - x).val : ℝ) / s)⁻¹ ^ 2) := by
      refine Finset.sum_le_sum fun y _ => ?_
      unfold cdist
      rcases le_total (x - y).val (y - x).val with h | h
      · rw [min_eq_left h]
        exact le_add_of_nonneg_right (by positivity)
      · rw [min_eq_right h]
        exact le_add_of_nonneg_left (by positivity)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      have h₁ := h (fun y => x - y) (fun _ _ e => sub_right_inj.mp e)
      have h₂ := h (fun y => y - x) (fun _ _ e => sub_left_inj.mp e)
      linarith only [h₁, h₂]

/-- Summing the fourth power of the unit-amplitude column profile costs at
most a constant times the fourth power of its scale. -/
theorem sum_column_profile {N : ℕ} [NeZero N] (s : ℝ) (hs : 1 ≤ s) (x : TorusSite N) :
    (∑ y : TorusSite N, (1 + torusDist x y / s)⁻¹ ^ 8) ≤ (4 * s) ^ 4 := by
  have hs0 : 0 < s := by linarith
  have hd (y : TorusSite N) (j : Fin 4) : (cdist (x j) (y j) : ℝ) ≤ torusDist x y := by
    apply (Real.le_sqrt (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).mpr
    exact Finset.single_le_sum (f := fun i => (cdist (x i) (y i) : ℝ) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  calc
    _ ≤ ∑ y : TorusSite N, ∏ j : Fin 4, (1 + (cdist (x j) (y j) : ℝ) / s)⁻¹ ^ 2 := by
      refine Finset.sum_le_sum fun y _ => ?_
      calc
        _ = ∏ _ : Fin 4, (1 + torusDist x y / s)⁻¹ ^ 2 := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
        _ ≤ _ := by
          refine Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun j _ => ?_)
          apply pow_le_pow_left₀ (by
            have : 0 ≤ torusDist x y := Real.sqrt_nonneg _
            positivity)
          apply inv_anti₀ (by positivity)
          gcongr
          exact hd y j
    _ = ∏ j : Fin 4, ∑ y : ZMod N, (1 + (cdist (x j) y : ℝ) / s)⁻¹ ^ 2 :=
      (Fintype.prod_sum (fun j (y : ZMod N) => (1 + (cdist (x j) y : ℝ) / s)⁻¹ ^ 2)).symm
    _ ≤ ∏ _ : Fin 4, 4 * s :=
      Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (fun j _ => sum_cdist_inv_sq (x j) s hs)
    _ = _ := by simp

/-- The fourth-power column mass is uniform at every admissible scale and
every column, in particular at column zero in e.Am. -/
theorem reference_column_fourth_mass (href : GaussianReference.Stmt) :
    ∃ B > (0 : ℝ), ∀ (b N : ℕ) [NeZero b] [NeZero N], 3 ≤ b → Odd b → Even N →
      ∀ (m : ℕ) (ν t : ℝ), ν ∈ Set.Icc (1 / 2 : ℝ) 2 → t ∈ Set.Ioc (0 : ℝ) 1 →
        1 ≤ t * (N : ℝ) ^ 2 → ∀ y : TorusSite N,
        (∑ x, ((condMean b 0 m N ν t * refCov b m N ν t) x y) ^ 4) ≤ B := by
  obtain ⟨K, hK, h⟩ := reference_column_decay href
  refine ⟨(4 * K) ^ 4, by positivity, ?_⟩
  intro b N _ _ hb hodd hN m ν t hν ht hmass y
  let s := (b : ℝ) ^ (m - 0)
  have hs : 1 ≤ s := one_le_pow₀ (by exact_mod_cast (show 1 ≤ b by omega))
  have hs0 : 0 < s := by linarith
  calc
    _ ≤ ∑ x, (K / s) ^ 4 * (1 + torusDist (scaleSite (b ^ (m - 0)) y) x / s)⁻¹ ^ 8 := by
      refine Finset.sum_le_sum fun x _ => ?_
      calc
        _ = |(condMean b 0 m N ν t * refCov b m N ν t) x y| ^ 4 :=
          (Even.pow_abs (by decide : Even 4) _).symm
        _ ≤ (K / (s * (1 + torusDist x (scaleSite (b ^ (m - 0)) y) / s) ^ 2)) ^ 4 :=
          pow_le_pow_left₀ (abs_nonneg _) (h b N hb hodd hN m ν t hν ht hmass x y) 4
        _ = _ := by
          rw [torusDist_comm x, div_mul_eq_div_div, div_pow, div_eq_mul_inv, ← pow_mul, inv_pow]
    _ ≤ (K / s) ^ 4 * (4 * s) ^ 4 := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_column_profile s hs _) (by positivity)
    _ = _ := by
      rw [← mul_pow]
      congr 1
      field_simp [hs0.ne']

end Phi44.Proofs.Cum
