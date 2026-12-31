module

public import Phi44.Statements.Foundations.Fnd.Inequalities
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Path Poincaré and its tensorization for boxes with unequal side lengths.
The path and variance arguments adapt AllForms/BlockPoincare.lean of an earlier formalization. -/

public section

namespace Phi44.Proofs

private def blockLineEnergy {k : ℕ} (u : Fin (k + 1) → ℝ) : ℝ :=
  ∑ j ∈ Finset.range k, (u (Fin.ofNat (k + 1) (j + 1)) - u (Fin.ofNat (k + 1) j)) ^ 2

private def blockInteriorEnergy :
    (d : ℕ) → (k : Fin d → ℕ) → ((∀ i, Fin (k i + 1)) → ℝ) → ℝ
  | 0, _, _ => 0
  | d + 1, k, f =>
    (∑ y : ∀ i : Fin d, Fin (k i.succ + 1), blockLineEnergy (fun a => f (Fin.cons a y))) +
      ∑ a : Fin (k 0 + 1), blockInteriorEnergy d (fun i => k i.succ) (fun y => f (Fin.cons a y))

private theorem line_sq_diff_le_of_le {k : ℕ} (u : Fin (k + 1) → ℝ) (a b : Fin (k + 1))
    (hab : a ≤ b) : (u b - u a) ^ 2 ≤ (k + 1 : ℝ) * blockLineEnergy u := by
  let v (j : ℕ) := u (Fin.ofNat (k + 1) j)
  have he (j : Fin (k + 1)) : v j.val = u j := by
    change u (Fin.ofNat (k + 1) j.val) = u j
    congr 1
    apply Fin.ext
    exact Nat.mod_eq_of_lt j.isLt
  have hn : a.val ≤ b.val := hab
  let s := Finset.Ico a.val b.val
  have ht : ∑ j ∈ s, (v (j + 1) - v j) = u b - u a := by
    rw [Finset.sum_Ico_eq_sub _ hn, Finset.sum_range_sub v, Finset.sum_range_sub v, he a, he b]
    ring
  have hcs := sq_sum_le_card_mul_sum_sq (s := s) (f := fun j => v (j + 1) - v j)
  rw [ht, Nat.card_Ico] at hcs
  have hs : s ⊆ Finset.range k := by
    intro j hj
    have hjb := (Finset.mem_Ico.mp hj).2
    exact Finset.mem_range.mpr (by omega)
  have hsum : ∑ j ∈ s, (v (j + 1) - v j) ^ 2 ≤ blockLineEnergy u :=
    Finset.sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => sq_nonneg _)
  have hN : ((b.val - a.val : ℕ) : ℝ) ≤ k + 1 := by exact_mod_cast (show b.val - a.val ≤ k + 1 by omega)
  exact hcs.trans (mul_le_mul hN hsum (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

private theorem line_sq_diff_le {k : ℕ} (u : Fin (k + 1) → ℝ) (a b : Fin (k + 1)) :
    (u a - u b) ^ 2 ≤ (k + 1 : ℝ) * blockLineEnergy u := by
  rcases le_total b a with h | h
  · exact line_sq_diff_le_of_le u b a h
  · rw [show (u a - u b) ^ 2 = (u b - u a) ^ 2 by ring]
    exact line_sq_diff_le_of_le u a b h

private theorem sum_pair_expand {A : Type*} [Fintype A] (u v : A → ℝ) :
    (∑ a, ∑ b, (u a - v b) ^ 2) =
      Fintype.card A * (∑ a, u a ^ 2) + Fintype.card A * (∑ b, v b ^ 2) -
        2 * (∑ a, u a) * (∑ b, v b) := by
  have h (a b : A) : (u a - v b) ^ 2 = u a ^ 2 + v b ^ 2 - (2 * u a) * v b := by ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]

private theorem pair_decompose {A : Type*} [Fintype A] (u v : A → ℝ) :
    (∑ a, ∑ b, (u a - v b) ^ 2) =
      (Fintype.card A * (∑ a, u a ^ 2) - (∑ a, u a) ^ 2) +
      (Fintype.card A * (∑ b, v b ^ 2) - (∑ b, v b) ^ 2) +
      ((∑ a, u a) - (∑ b, v b)) ^ 2 := by
  rw [sum_pair_expand]
  ring

private theorem line_deficit_le {k : ℕ} (u : Fin (k + 1) → ℝ) :
    2 * ((k + 1 : ℝ) * (∑ a, u a ^ 2) - (∑ a, u a) ^ 2) ≤ (k + 1 : ℝ) ^ 3 * blockLineEnergy u := by
  calc
    _ = ∑ a, ∑ b, (u a - u b) ^ 2 := by
      rw [sum_pair_expand]
      simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
      ring
    _ ≤ ∑ _a : Fin (k + 1), ∑ _b : Fin (k + 1), (k + 1 : ℝ) * blockLineEnergy u :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => line_sq_diff_le u a b
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one,
        nsmul_eq_mul]
      ring

private theorem blockLineEnergy_sum_le {A : Type*} [Fintype A] {k : ℕ} (f : A → Fin (k + 1) → ℝ) :
    blockLineEnergy (fun x => ∑ a, f a x) ≤ Fintype.card A * ∑ a, blockLineEnergy (f a) := by
  unfold blockLineEnergy
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← Finset.sum_sub_distrib]
  exact sq_sum_le_card_mul_sum_sq ..

private theorem blockInteriorEnergy_sum_le {A : Type*} [Fintype A] (d : ℕ)
    (k : Fin d → ℕ) (f : A → (∀ i, Fin (k i + 1)) → ℝ) :
    blockInteriorEnergy d k (fun x => ∑ a, f a x) ≤
      Fintype.card A * ∑ a, blockInteriorEnergy d k (f a) := by
  induction d with
  | zero => simp [blockInteriorEnergy]
  | succ d ih =>
    simp only [blockInteriorEnergy, Finset.sum_add_distrib, mul_add]
    apply add_le_add
    · rw [Finset.sum_comm (s := (Finset.univ : Finset A)), Finset.mul_sum]
      exact Finset.sum_le_sum fun y _ => blockLineEnergy_sum_le fun a x => f a (Fin.cons x y)
    · rw [Finset.sum_comm (s := (Finset.univ : Finset A)), Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => ih _ fun a y => f a (Fin.cons x y)

private theorem sum_cons {d : ℕ} {A : Fin (d + 1) → Type*} [∀ i, Fintype (A i)]
    (F : (∀ i, A i) → ℝ) :
    ∑ x, F x = ∑ y : ∀ i : Fin d, A i.succ, ∑ a : A 0, F (Fin.cons a y) := by
  rw [← (Fin.consEquiv A).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

private theorem tensor_pair_bound (d : ℕ) (k : Fin d → ℕ)
    (M : ℕ) (hM : ∀ i, k i + 1 ≤ M) (f : (∀ i, Fin (k i + 1)) → ℝ) :
    (∑ x, ∑ y, (f x - f y) ^ 2) ≤
      (Fintype.card (∀ i, Fin (k i + 1)) : ℝ) * (M : ℝ) ^ 2 * blockInteriorEnergy d k f := by
  induction d with
  | zero => simp [blockInteriorEnergy]
  | succ d ih =>
    let A := Fin (k 0 + 1)
    let T := ∀ i : Fin d, Fin (k i.succ + 1)
    let L : ℝ := Fintype.card A
    let R : ℝ := Fintype.card T
    let u (y : T) (a : A) := f (Fin.cons a y)
    let w (y : T) := ∑ a, u y a
    let D (y : T) := L * (∑ a, (u y a) ^ 2) - (w y) ^ 2
    have hL : L = (k 0 : ℝ) + 1 := by simp [L, A]
    have hL₀ : 0 ≤ L := by rw [hL]; positivity
    have hR₀ : 0 ≤ R := Nat.cast_nonneg _
    have hLM : L ≤ M := by rw [hL]; exact_mod_cast hM 0
    have hD (y : T) : 2 * D y ≤ L * (M : ℝ) ^ 2 * blockLineEnergy (u y) := by
      have hd : 2 * D y ≤ L ^ 3 * blockLineEnergy (u y) := by
        simpa only [D, w, hL] using line_deficit_le (u y)
      have henergy : 0 ≤ blockLineEnergy (u y) :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      refine hd.trans (mul_le_mul_of_nonneg_right ?_ henergy)
      rw [pow_succ, mul_comm (L ^ 2)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL₀ hLM 2) hL₀
    have hpair (x y : T) :
        ∑ a : A, ∑ b : A, (u x a - u y b) ^ 2 = D x + D y + (w x - w y) ^ 2 :=
      pair_decompose (u x) (u y)
    have he : (∑ x, ∑ y, (f x - f y) ^ 2) =
        R * (∑ x, 2 * D x) + ∑ x, ∑ y, (w x - w y) ^ 2 := by
      rw [sum_cons]
      simp_rw [sum_cons (F := fun y => (f (Fin.cons _ _) - f y) ^ 2)]
      conv_lhs =>
        arg 2
        intro x
        rw [Finset.sum_comm]
      change (∑ x, ∑ y, ∑ a, ∑ b, (u x a - u y b) ^ 2) = _
      simp only [hpair, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp only [← Finset.mul_sum]
      change R * (∑ x, D x) + R * (∑ x, D x) + _ = _
      ring
    have hW : blockInteriorEnergy d (fun i => k i.succ) w ≤ L *
        ∑ a : A, blockInteriorEnergy d (fun i => k i.succ) (fun y => u y a) :=
      blockInteriorEnergy_sum_le d _ (fun a y => u y a)
    have hcard : (Fintype.card (∀ i, Fin (k i + 1)) : ℝ) = L * R := by
      rw [← Fintype.card_congr (Fin.consEquiv (fun i => Fin (k i + 1))), Fintype.card_prod,
        Nat.cast_mul]
    rw [he, hcard]
    have hmain := ih (fun i => k i.succ) (fun i => hM i.succ) w
    change _ ≤ R * (M : ℝ) ^ 2 * _ at hmain
    calc
      _ ≤ R * (L * (M : ℝ) ^ 2 * ∑ x, blockLineEnergy (u x)) +
          R * (M : ℝ) ^ 2 * (L * ∑ a : A,
            blockInteriorEnergy d (fun i => k i.succ) (fun y => u y a)) := by
        apply add_le_add
        · apply mul_le_mul_of_nonneg_left _ hR₀
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun x _ => hD x
        · exact hmain.trans (mul_le_mul_of_nonneg_left hW
            (mul_nonneg hR₀ (sq_nonneg _)))
      _ = _ := by
        rw [blockInteriorEnergy]
        change _ = _ * (_ + ∑ a : A, blockInteriorEnergy d _ (fun y => u y a))
        ring

/-- The recursive box energy counts each positive coordinate bond once. -/
private theorem blockInteriorEnergy_eq_sum (d : ℕ) (k : Fin d → ℕ)
    (f : (∀ i, Fin (k i + 1)) → ℝ) :
    blockInteriorEnergy d k f =
      ∑ x, ∑ i : Fin d, if (x i).val < k i then
        (f (Function.update x i (Fin.ofNat (k i + 1) ((x i).val + 1))) - f x) ^ 2 else 0 := by
  induction d with
  | zero => simp [blockInteriorEnergy]
  | succ d ih =>
    let e (x : ∀ j, Fin (k j + 1)) (i : Fin (d + 1)) :=
      if (x i).val < k i then
        (f (Function.update x i (Fin.ofNat (k i + 1) ((x i).val + 1))) - f x) ^ 2 else 0
    change blockInteriorEnergy (d + 1) k f = ∑ x, ∑ i, e x i
    simp_rw [show ∀ x, ∑ i, e x i = e x 0 + ∑ i : Fin d, e x i.succ from
      fun x => Fin.sum_univ_succ (e x)]
    rw [blockInteriorEnergy, sum_cons]
    simp only [e, Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero,
      ← Fin.cons_update, Finset.sum_add_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro y _
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.isLt, ite_true, Fin.val_last, lt_self_iff_false, ite_false, add_zero]
      rw [blockLineEnergy, Finset.sum_fin_eq_sum_range]
      apply Finset.sum_congr rfl
      intro j hj
      have h := Finset.mem_range.mp hj
      rw [dite_eq_left h]
      have he : Fin.ofNat (k 0 + 1) j = (⟨j, h⟩ : Fin (k 0)).castSucc :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [he]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun a _ => ih _ (fun y => f (Fin.cons a y)))



/-- Poincaré on a product of finite intervals, using only the forward interior bonds. -/
theorem rectangularPoincare {d : ℕ} (k : Fin d → ℕ) (M : ℕ) (hM : ∀ i, k i + 1 ≤ M)
    (f : (∀ i, Fin (k i + 1)) → ℝ) :
    ∑ x, (f x - (Fintype.card (∀ i, Fin (k i + 1)) : ℝ)⁻¹ * ∑ y, f y) ^ 2 ≤
      (M : ℝ) ^ 2 / 2 * ∑ x, ∑ i, if (x i).val < k i then
        (f (Function.update x i (Fin.ofNat (k i + 1) ((x i).val + 1))) - f x) ^ 2 else 0 := by
  let L : ℝ := Fintype.card (∀ i, Fin (k i + 1))
  have : Nonempty (∀ i, Fin (k i + 1)) := ⟨fun _ => 0⟩
  have hL : 0 < L := Nat.cast_pos.mpr Fintype.card_pos
  have he : ∑ x, (f x - L⁻¹ * ∑ y, f y) ^ 2 =
      (∑ x, ∑ y, (f x - f y) ^ 2) / (2 * L) := by
    have h (x : ∀ i, Fin (k i + 1)) :
        (f x - L⁻¹ * ∑ y, f y) ^ 2 =
          f x ^ 2 - (2 * L⁻¹ * (∑ y, f y)) * f x + (L⁻¹ * ∑ y, f y) ^ 2 := by ring
    simp only [h, sum_pair_expand, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change _ + L * _ = (L * _ + L * _ - _) / (2 * L)
    field_simp
    ring
  change (∑ x, (f x - L⁻¹ * ∑ y, f y) ^ 2) ≤ _
  rw [he, div_le_iff₀ (by positivity), ← blockInteriorEnergy_eq_sum]
  convert tensor_pair_bound d k M hM f using 1
  change _ * (2 * L) = L * _ * _
  ring

private def boxPoint (a : Site) (k : Fin 4 → ℕ) (x : ∀ i, Fin (k i + 1)) : Site :=
  fun i => a i + (x i).val

private theorem boxPoint_injective (a : Site) (k : Fin 4 → ℕ) :
    Function.Injective (boxPoint a k) := by
  intro x y he
  funext i
  apply Fin.ext
  have hi := congrFun he i
  change a i + ((x i).val : ℤ) = a i + ((y i).val : ℤ) at hi
  omega

private theorem boxPoint_image (a : Site) (k : Fin 4 → ℕ) :
    Finset.univ.image (boxPoint a k) = siteBox a (fun i => k i + 1) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, siteBox, Fintype.mem_piFinset,
    Finset.mem_Ico, Nat.cast_add, Nat.cast_one]
  constructor
  · rintro ⟨y, rfl⟩ i
    have h := (y i).isLt
    change a i ≤ a i + ((y i).val : ℤ) ∧ a i + ((y i).val : ℤ) < a i + ((k i : ℤ) + 1)
    omega
  · intro hx
    refine ⟨fun i => ⟨(x i - a i).toNat, by have := hx i; omega⟩, ?_⟩
    funext i
    have := hx i
    change a i + ((x i - a i).toNat : ℤ) = x i
    omega

private theorem boxPoint_step (a : Site) (k : Fin 4 → ℕ) (x : ∀ i, Fin (k i + 1))
    (i : Fin 4) (hi : (x i).val < k i) :
    boxPoint a k (Function.update x i (Fin.ofNat (k i + 1) ((x i).val + 1))) =
      boxPoint a k x + unitVec i := by
  funext j
  change a j + ((Function.update x i (Fin.ofNat (k i + 1) ((x i).val + 1)) j).val : ℤ) =
    a j + ((x j).val : ℤ) + (Pi.single i 1 : Site) j
  rcases eq_or_ne j i with rfl | hj
  · rw [Function.update_self, Pi.single_eq_same]
    have he : (Fin.ofNat (k j + 1) ((x j).val + 1)).val = (x j).val + 1 :=
      Nat.mod_eq_of_lt (by omega)
    rw [he]
    omega
  · simp only [Function.update_of_ne hj, Pi.single_eq_of_ne hj, add_zero]

theorem neumannPoincareBox : NeumannPoincare.box.Stmt := by
  intro a n M f hn hM
  let k (i : Fin 4) := n i - 1
  have hk : (fun i => k i + 1) = n := by
    funext i
    dsimp [k]
    have := hn i
    omega
  have hkM (i : Fin 4) : k i + 1 ≤ M := by
    rw [show k i + 1 = n i from congrFun hk i]
    exact hM i
  rw [← hk, ← boxPoint_image]
  have hinj := boxPoint_injective a k
  rw [Finset.card_image_of_injective _ hinj]
  simp only [Finset.sum_image hinj.injOn, Finset.card_univ]
  refine (rectangularPoincare k M hkM (f ∘ boxPoint a k)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [boxEnergy, Finset.sum_image hinj.injOn, Function.comp_apply]
  apply Finset.sum_le_sum
  intro x _
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : (x i).val < k i
  · have hs := boxPoint_step a k x i hi
    have hm : boxPoint a k x + unitVec i ∈ Finset.univ.image (boxPoint a k) :=
      Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hs⟩
    rw [ite_eq_left hi, ite_eq_left hm, hs]
  · rw [ite_eq_right hi]
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl

end Phi44.Proofs
