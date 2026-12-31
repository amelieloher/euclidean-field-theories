module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Pi

/-!
# MatrixTerms: expanding products into finite walks (L1604–L1614)

Each link is retained separately, so that restricting the matrix indices is
equivalent to requiring every vertex of the walk to lie in the restriction.
-/

public section

namespace SigmaModel.ExpMatrixTerms

open scoped Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The ordered product of a finite family of matrix links. -/
@[expose] noncomputable def word : (n : ℕ) → (Fin n → Matrix I I ℝ) → Matrix I I ℝ
  | 0, _ => 1
  | n + 1, K => K 0 * word n (fun i => K i.succ)

/-- The weight of a walk of (n) links. -/
@[expose] noncomputable def walkWeight {n : ℕ} (K : Fin n → Matrix I I ℝ)
    (v : Fin (n + 1) → I) : ℝ :=
  ∏ i, K i (v i.castSucc) (v i.succ)

/-- The elementary expansion of a matrix word at two endpoints. -/
theorem word_apply (n : ℕ) (K : Fin n → Matrix I I ℝ) (x y : I) :
    word n K x y =
      ∑ v : Fin (n + 1) → I,
        if v 0 = x ∧ v (Fin.last n) = y then walkWeight K v else 0 := by
  classical
  induction n generalizing x y with
  | zero =>
    rw [word, Matrix.one_apply]
    have h : (∑ v : Fin (0 + 1) → I,
        if v 0 = x ∧ v (Fin.last 0) = y then walkWeight K v else 0) =
        ∑ i : I, if i = x ∧ i = y then (1 : ℝ) else 0 := by
      apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) I)
      intro v
      simp [walkWeight]
    rw [h]
    by_cases he : x = y
    · subst y
      simp
    · rw [ite_eq_right he]
      symm
      exact Finset.sum_eq_zero fun i _ =>
        ite_eq_right (fun hi => he (hi.1.symm.trans hi.2))
  | succ n ih =>
    rw [word, Matrix.mul_apply]
    simp_rw [ih]
    have he : (∑ v : Fin (n + 2) → I,
        if v 0 = x ∧ v (Fin.last (n + 1)) = y then walkWeight K v else 0) =
        ∑ p : I × (Fin (n + 1) → I),
          if p.1 = x ∧ p.2 (Fin.last n) = y then
            K 0 p.1 (p.2 0) * walkWeight (fun i => K i.succ) p.2 else 0 := by
      symm
      apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 2) => I))
      intro p
      have hl : Fin.last (n + 1) = (Fin.last n).succ := rfl
      have hc (i : Fin n) : i.succ.castSucc = i.castSucc.succ := rfl
      simp only [Fin.consEquiv_apply, hl, Fin.cons_zero, Fin.cons_succ,
        walkWeight, Fin.prod_univ_succ, hc]
      rfl
    rw [he, Fintype.sum_prod_type]
    symm
    rw [Finset.sum_eq_single x]
    · simp only [true_and]
      simp_rw [Finset.mul_sum]
      -- The starting vertex singles out the first index.
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_eq_single (a 0)]
      · split_ifs <;> simp_all
      · intro i _ hi
        simp [hi.symm]
      · simp
    · intro a _ ha
      simp [ha]
    · simp

/-- Sum a matrix word against an arbitrary function of its two endpoints. -/
theorem word_sum (n : ℕ) (K : Fin n → Matrix I I ℝ) (a : I → I → ℝ) :
    (∑ x, ∑ y, a x y * word n K x y) =
      ∑ v : Fin (n + 1) → I, a (v 0) (v (Fin.last n)) * walkWeight K v := by
  classical
  simp_rw [word_apply, Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset I))
    (t := (Finset.univ : Finset (Fin (n + 1) → I)))]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.sum_eq_single (v 0)]
  · rw [Finset.sum_eq_single (v (Fin.last n))]
    · simp
    · intro y _ hy
      simp [hy.symm]
    · simp
  · intro x _ hx
    exact Finset.sum_eq_zero fun y _ => by simp [hx.symm]
  · simp

/-- Nonnegative link matrices with bounded row sums have a geometric word bound. -/
theorem word_rows (n : ℕ) (K : Fin n → Matrix I I ℝ) (q : ℝ) (hq : 0 ≤ q)
    (hpos : ∀ i x y, 0 ≤ K i x y) (hrow : ∀ i x, ∑ y, K i x y ≤ q) :
    (∀ x y, 0 ≤ word n K x y) ∧ ∀ x, ∑ y, word n K x y ≤ q ^ n := by
  classical
  induction n with
  | zero =>
    constructor
    · intro x y
      simp only [word, Matrix.one_apply]
      split <;> norm_num
    · intro x
      simp [word, Matrix.one_apply]
  | succ n ih =>
    obtain ⟨hN, hB⟩ := ih (fun i => K i.succ) (fun i => hpos i.succ)
      (fun i => hrow i.succ)
    constructor
    · intro x y
      rw [word, Matrix.mul_apply]
      exact Finset.sum_nonneg fun z _ => mul_nonneg (hpos 0 x z) (hN z y)
    · intro x
      simp only [word, Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      calc
        _ ≤ ∑ z, K 0 x z * q ^ n := Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (hB z) (hpos 0 x z)
        _ = (∑ z, K 0 x z) * q ^ n := (Finset.sum_mul _ _ _).symm
        _ ≤ q * q ^ n := mul_le_mul_of_nonneg_right (hrow 0 x) (pow_nonneg hq _)
        _ = _ := (pow_succ' q n).symm

open Classical in
/-- Counting walks with a specified set of possible starting vertices. -/
theorem count_walks (n : ℕ) (p : I → I → Prop) (O : Finset I) (q : ℝ) (hq : 0 ≤ q)
    (hrow : ∀ x, (∑ y, if p x y then (1 : ℝ) else 0) ≤ q) :
    (∑ v : Fin (n + 1) → I,
      if v 0 ∈ O ∧ ∀ i : Fin n, p (v i.castSucc) (v i.succ) then (1 : ℝ) else 0) ≤
      O.card * q ^ n := by
  classical
  let D : Matrix I I ℝ := fun x y => if p x y then 1 else 0
  have hD : ∀ x y, 0 ≤ D x y := by
    intro x y
    dsimp [D]
    split <;> norm_num
  have hb := (word_rows n (fun _ => D) q hq (fun _ => hD) (fun _ => hrow)).2
  have hw (v : Fin (n + 1) → I) :
      walkWeight (fun _ => D) v =
        if ∀ i : Fin n, p (v i.castSucc) (v i.succ) then 1 else 0 := by
    unfold walkWeight
    by_cases h : ∀ i : Fin n, p (v i.castSucc) (v i.succ)
    · simp [D, h]
    · obtain ⟨i, hi⟩ := not_forall.mp h
      rw [ite_eq_right h]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [D, hi])
  have he := word_sum n (fun _ => D) (fun x _ => if x ∈ O then 1 else 0)
  simp only [hw] at he
  calc
    _ = ∑ x, ∑ y, (if x ∈ O then 1 else 0) * word n (fun _ => D) x y := by
      rw [he]
      apply Finset.sum_congr rfl
      intro v _
      by_cases h₁ : v 0 ∈ O <;> by_cases h₂ : ∀ i : Fin n, p (v i.castSucc) (v i.succ) <;>
        simp [h₁, h₂]
    _ ≤ ∑ x, if x ∈ O then q ^ n else 0 := by
      simp_rw [← Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : x ∈ O
      · simpa [hx] using hb x
      · simp [hx]
    _ = _ := by
      rw [← Finset.sum_filter]
      simp

end SigmaModel.ExpMatrixTerms
