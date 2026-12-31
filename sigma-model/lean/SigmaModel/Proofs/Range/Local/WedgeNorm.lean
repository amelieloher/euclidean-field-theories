module

public import SigmaModel.Proofs.Range.Local.Wedge
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# The norm of `∑_s D_s ∧ dq_s` (P2:L6530–L6535)

Suppose that `D_s` vanishes unless the label of `s` lies in `I`, and that its components have labels
off `I`. The two terms of the wedge product have disjoint supports. The tangential projection has
norm one. Hence the square of the norm of the two-form is at most `∑_s |D_s|²`.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.RangeLocal

open Bg FormCalc

variable {ι : Type} [Fintype ι] {n : ℕ}

open Classical in
omit [Fintype ι] in
theorem coordFrame_eq (q : Config ι n) (x x' : ι) (l i : Fin n) :
    coordFrame q (x, l) (x', i) = if x = x' then
      (if l = i then 1 else 0) - ((q x : Amb n) l : ℂ) * ((q x : Amb n) i : ℂ) else 0 := by
  unfold coordFrame frame ambFrame
  by_cases h : x = x'
  · subst h
    have hb : (basisVec i : Amb n) l = if l = i then 1 else 0 := by simp [basisVec]
    simp only [Pi.single_eq_same, tang, ambient, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hb,
      FormClasses.inner_basisVec]
    by_cases hl : l = i
    · subst hl; simp
    · simp [hl, mul_comm]
  · rw [ite_eq_right h, Pi.single_eq_of_ne h]
    simp

omit [Fintype ι] in
/-- The tangential projection does not increase the norm. -/
theorem projection_sq_le (q : Config ι n) (x : ι) (v : Fin n → ℂ) :
    ∑ i, ‖∑ l, v l * coordFrame q (x, l) (x, i)‖ ^ 2 ≤ ∑ l, ‖v l‖ ^ 2 := by
  classical
  let e : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun l => ((q x : Amb n) l : ℂ)
  let V : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 v
  have he : ‖e‖ = 1 := by
    have h1 : ‖(q x : Amb n)‖ = 1 := mem_sphere_zero_iff_norm.1 (q x).2
    rw [EuclideanSpace.norm_eq] at h1 ⊢
    simpa [e] using h1
  have hi : ⟪e, V⟫_ℂ = ∑ l, v l * ((q x : Amb n) l : ℂ) := by
    simp [PiLp.inner_apply, e, V]
  have hproj (i : Fin n) : ∑ l, v l * coordFrame q (x, l) (x, i) = (V - ⟪e, V⟫_ℂ • e) i := by
    simp only [coordFrame_eq, ite_true, mul_sub, Finset.sum_sub_distrib, hi, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, Finset.sum_mul, e, V]
    congr 1
    · simp
    · exact Finset.sum_congr rfl fun l _ => by ring
  have h2 : ‖V - ⟪e, V⟫_ℂ • e‖ ≤ ‖V‖ := by
    have h3 : ⟪⟪e, V⟫_ℂ • e, V - ⟪e, V⟫_ℂ • e⟫_ℂ = 0 := by
      rw [inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, he]
      simp
    have h4 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h3
    rw [add_sub_cancel] at h4
    exact le_of_sq_le_sq (by nlinarith [mul_self_nonneg ‖⟪e, V⟫_ℂ • e‖]) (norm_nonneg _)
  simp_rw [hproj]
  rw [← EuclideanSpace.norm_sq_eq, show ∑ l, ‖v l‖ ^ 2 = ‖V‖ ^ 2 from (EuclideanSpace.norm_sq_eq V).symm]
  gcongr

/-- The norm of the wedge product with disjoint labels. -/
theorem wedgeTwo_sq_le (I : Set ι) (q : Config ι n) (D : ι × Fin n → ι × Fin n → ℂ)
    (h1 : ∀ s a, s.1 ∉ I → D s a = 0) (h2 : ∀ s a, a.1 ∈ I → D s a = 0) :
    ∑ a, ∑ b, ‖wedgeTwo q D ![a, b]‖ ^ 2 ≤ 2 * ∑ s, ∑ a, ‖D s a‖ ^ 2 := by
  classical
  let E (a b : ι × Fin n) : ℂ := ∑ s, D s a * coordFrame q s b
  have hE (a b : ι × Fin n) : E a b = ∑ l, D (b.1, l) a * coordFrame q (b.1, l) (b.1, b.2) := by
    change ∑ s, D s a * coordFrame q s b = _
    rw [Fintype.sum_prod_type, Finset.sum_eq_single b.1]
    · intro x _ hx
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [show b = (b.1, b.2) from rfl, coordFrame_eq, ite_eq_right hx, mul_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim
  have hsum : ∑ a, ∑ b, ‖E a b‖ ^ 2 ≤ ∑ s, ∑ a, ‖D s a‖ ^ 2 := by
    rw [Finset.sum_comm (f := fun s a => ‖D s a‖ ^ 2)]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun x _ => ?_
    simp_rw [hE]
    exact projection_sq_le q x fun l => D (x, l) a
  have hw (a b : ι × Fin n) : ‖wedgeTwo q D ![a, b]‖ ^ 2 = ‖E a b‖ ^ 2 + ‖E b a‖ ^ 2 := by
    have h3 : wedgeTwo q D ![a, b] = E a b - E b a := by
      simp only [wedgeTwo, Finset.sum_sub_distrib, E]
      rfl
    rw [h3]
    by_cases hb : b.1 ∈ I
    · have : E b a = 0 := Finset.sum_eq_zero fun s _ => by rw [h2 s b hb, zero_mul]
      simp [this]
    · have : E a b = 0 := by
        rw [hE]
        exact Finset.sum_eq_zero fun l _ => by rw [h1 (b.1, l) a hb, zero_mul]
      simp [this]
  simp_rw [hw, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => ‖E b a‖ ^ 2)]
  linarith

end SigmaModel.RangeLocal
