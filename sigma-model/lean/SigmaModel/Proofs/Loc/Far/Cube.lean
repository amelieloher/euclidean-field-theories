module

public import SigmaModel.Statements.Bg.Lp.DifferenceDerivative
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pairing two distant coordinates in the time cube for LocDerivativeFar (L3010–L3017). -/

public section

namespace SigmaModel.LocFar

/-- The rectangular increment obtained by updating two distinct coordinates. -/
@[expose] def rectangle {G V : Type*} [DecidableEq G] (f : (G → V) → ℝ)
    (q : G → V) (x y : G) (u v : V) : ℝ :=
  f (Function.update (Function.update q x u) y v) -
    f (Function.update q x u) - f (Function.update q y v) + f q

theorem rectangle_apply {G V : Type*} [DecidableEq G] (f : (G → V) → ℝ)
    (q : G → V) (x y : G) (u v : V) :
    rectangle f q x y u v = f (Function.update (Function.update q x u) y v) -
      f (Function.update q x u) - f (Function.update q y v) + f q := rfl

/-- A summand whose support omits one of the coordinates has zero rectangular increment. -/
theorem rectangle_eq_zero_of_dependsOn {G V : Type*} [DecidableEq G] {f : (G → V) → ℝ}
    {S : Set G} (hf : DependsOn f S) {x y : G} (hxy : x ≠ y) (h : x ∉ S ∨ y ∉ S)
    (q : G → V) (u v : V) : rectangle f q x y u v = 0 := by
  have eq_update {z : G} (hz : z ∉ S) (q' : G → V) (w : V) :
      f (Function.update q' z w) = f q' :=
    hf fun i hi => Function.update_of_ne (a := i) (a' := z) (fun hx => hz (hx ▸ hi)) _ _
  unfold rectangle
  rcases h with hx | hy
  · rw [Function.update_comm hxy, eq_update hx, eq_update hx]
    ring
  · rw [eq_update hy, eq_update hy]
    ring

private def flipAt {ι : Type*} [DecidableEq ι] (i : ι) : Equiv.Perm (ι → Bool) where
  toFun s := Function.update s i (!s i)
  invFun s := Function.update s i (!s i)
  left_inv s := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [Function.update_of_ne h]
  right_inv s := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [Function.update_of_ne h]

private def cubeSign {ι : Type*} [Fintype ι] (s : ι → Bool) : ℝ :=
  ∏ i, if s i then (1 : ℝ) else -1

private theorem cubeSign_flip {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (s : ι → Bool) : cubeSign (flipAt i s) = -cubeSign s := by
  unfold cubeSign
  have hp : (∏ j ∈ Finset.univ.erase i, if flipAt i s j then (1 : ℝ) else -1) =
      ∏ j ∈ Finset.univ.erase i, if s j then (1 : ℝ) else -1 := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [flipAt, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), hp]
  cases h : s i <;> simp [flipAt, h]

private theorem abs_cubeSign {ι : Type*} [Fintype ι] (s : ι → Bool) : |cubeSign s| = 1 := by
  unfold cubeSign
  rw [Finset.abs_prod]
  simp only [apply_ite abs, abs_one, abs_neg, ite_self, Finset.prod_const_one]

private theorem sum_flip {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (f : (ι → Bool) → ℝ) :
    (∑ s, cubeSign s * f (flipAt i s)) = -(∑ s, cubeSign s * f s) := by
  calc
    _ = ∑ s, cubeSign (flipAt i s) * f (flipAt i (flipAt i s)) :=
      (Equiv.sum_comp (flipAt i) (fun s => cubeSign s * f (flipAt i s))).symm
    _ = _ := by
      have h (s : ι → Bool) : flipAt i (flipAt i s) = s := (flipAt i).left_inv s
      simp only [cubeSign_flip, h, neg_mul, Finset.sum_neg_distrib]

/-- If every rectangle in two coordinates of a Boolean cube is small, the full signed sum
has at most 2^r times that bound. -/
theorem cubeSum_le_of_rectangles {r : ℕ} (i j : Fin r) {f : (Fin r → Bool) → ℝ}
    {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ s, |f s - f (Function.update s i (!s i)) -
      f (Function.update s j (!s j)) +
      f (Function.update (Function.update s i (!s i)) j
        (!(Function.update s i (!s i)) j))| ≤ A) :
    |∑ s : Fin r → Bool, (∏ k, if s k then (1 : ℝ) else -1) * f s| ≤ 2 ^ r * A := by
  let d := fun s => f s - f (flipAt i s) - f (flipAt j s) + f (flipAt j (flipAt i s))
  have hd (s) : |d s| ≤ A := h s
  have hs : (∑ s, cubeSign s * d s) = 4 * ∑ s, cubeSign s * f s := by
    dsimp [d]
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [sum_flip i f, sum_flip j f, sum_flip i (fun s => f (flipAt j s)), sum_flip j f]
    ring
  have hb : |∑ s, cubeSign s * d s| ≤ 2 ^ r * A := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin r → Bool, A := by
        apply Finset.sum_le_sum
        intro s _
        simpa only [abs_mul, abs_cubeSign, one_mul] using hd s
      _ = _ := by simp
  rw [hs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at hb
  change |∑ s, cubeSign s * f s| ≤ _
  have hnonneg : 0 ≤ 2 ^ r * A := by positivity
  linarith

/-- The pointwise finite-difference estimate with the signed sum bounded by A. -/
theorem derivativeBound (difference : Bg.DividedDifference.Stmt) (r : ℕ)
    {t B A : ℝ} (ht : 0 < t) (hB : 0 ≤ B) (f : (Fin r → ℝ) → ℝ)
    (hf : ContDiff ℝ (r + 1 : ℕ) f)
    (hcube : ∀ a ∈ Set.Icc (0 : Fin r → ℝ) (fun _ => t), ∀ j,
      ‖fderiv ℝ (fun z => iteratedFDeriv ℝ r f z (fun k => Pi.single k 1)) a
        (Pi.single j 1)‖ ≤ B)
    (hsum : |∑ s : Fin r → Bool, (∏ k, if s k then (1 : ℝ) else -1) *
      f (fun j => if s j then t else 0)| ≤ A) :
    |iteratedFDeriv ℝ r f 0 (fun j => Pi.single j 1)| ≤ r * B * t + A / t ^ r := by
  have h := difference ℝ r t B f ht hB hf hcube
  let v := ∑ s : Fin r → Bool, (∏ k, if s k then (1 : ℝ) else -1) *
    f (fun j => if s j then t else 0)
  let d := iteratedFDeriv ℝ r f 0 (fun j => Pi.single j 1)
  change |v| ≤ A at hsum
  change |d| ≤ _
  simp only [Real.norm_eq_abs, smul_eq_mul] at h
  change |v - t ^ r * d| ≤ _ at h
  have he : |t ^ r * d| ≤ |v| + |v - t ^ r * d| := by
    calc
      _ = |v - (v - t ^ r * d)| := by ring_nf
      _ ≤ _ := abs_sub _ _
  rw [abs_mul, abs_of_pos (pow_pos ht _)] at he
  have hA : A = A / t ^ r * t ^ r :=
    (div_mul_cancel₀ A (pow_ne_zero _ ht.ne')).symm
  have hh := he.trans (add_le_add hsum h)
  rw [hA] at hh
  refine le_of_mul_le_mul_left (a := t ^ r) ?_ (pow_pos ht r)
  exact hh.trans_eq (by ring)

end SigmaModel.LocFar
