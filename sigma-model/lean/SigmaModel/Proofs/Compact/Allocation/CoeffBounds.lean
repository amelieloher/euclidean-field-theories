module

public import SigmaModel.Proofs.Compact.Allocation.Geometry

/-!
# Coefficient row and column bounds for CompactAllocationCoefficients (P2:L1139–1143)
-/

public section

open Finset

namespace SigmaModel.Compact.AllocationProof

structure RowColumns (g : Grid) (A : Allocation g) (R N D E : ℝ) : Prop where
  a_nonneg : ∀ j e, 0 ≤ A.a j e
  b_nonneg : ∀ j x, 0 ≤ A.b j x
  fine_row : ∀ f : Bond g.fine, ∑ e, A.a (.inl f) e ≤ R
  noise_row : ∀ Y : g.Y, ∑ e, A.a (.inr Y) e ≤ N
  fine_col : ∀ e, ∑ f : Bond g.fine, A.a (.inl f) e ≤ R * ((g.L : ℝ)+1)^2
  noise_col : ∀ e, ∑ Y : g.Y, A.a (.inr Y) e ≤ N
  b_row : ∀ j, ∑ x, A.b j x ≤ D
  b_col : ∀ x, ∑ j, A.b j x ≤ E

theorem fine_incidence_row (g : Grid) (f : Bond g.fine) :
    ∑ x : g.X, (if x = f.1 ∨ x = f.tip then (1 : ℝ) else 0) ≤ 2 := by
  classical
  calc
    _ ≤ ∑ x : g.X, ((if x = f.1 then (1 : ℝ) else 0) +
        (if x = f.tip then 1 else 0)) := by
      apply sum_le_sum
      intro x _
      split_ifs <;> norm_num at *
      all_goals tauto
    _ = _ := by rw [sum_add_distrib]; norm_num

theorem fine_incidence_col (g : Grid) (x : g.X) :
    ∑ f : Bond g.fine, (if x = f.1 ∨ x = f.tip then (1 : ℝ) else 0) ≤ 4 := by
  classical
  calc
    _ ≤ ∑ f : Bond g.fine, ((if x = f.1 then (1 : ℝ) else 0) +
        (if x = f.tip then 1 else 0)) := by
      apply sum_le_sum
      intro f _
      split_ifs <;> norm_num at *
      all_goals tauto
    _ = _ := by
      rw [sum_add_distrib]
      have hs : (∑ f : Bond g.fine, if x = f.1 then (1 : ℝ) else 0) = 2 := by
        rw [Fintype.sum_prod_type, sum_comm]
        simp
      have ht : (∑ f : Bond g.fine, if x = f.tip then (1 : ℝ) else 0) = 2 := by
        rw [Fintype.sum_prod_type, sum_comm]
        have h (a : g.X) (μ : Fin 2) :
            x = Bond.tip (l := g.fine) (a, μ) ↔ a = x - step g.fine g.fine μ := by
          change x = a + step g.fine g.fine μ ↔ _
          rw [eq_comm (a := x), eq_sub_iff_add_eq]
        simp [h]
      rw [hs, ht]
      norm_num

theorem bCoeff_bounds (g : Grid) (φ : ℝ → ℝ) {C : ℝ} (hC : 0 < C)
    (hq : ∀ Y x, 0 ≤ g.Q φ Y x)
    (hrow : ∀ Y, ∑ x, g.Q φ Y x = 1) :
    (∀ j x, 0 ≤ g.bCoeff φ C j x) ∧
    (∀ j, ∑ x, g.bCoeff φ C j x ≤ 2+C) ∧
    ∀ x, ∑ j, g.bCoeff φ C j x ≤ 4+C := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro j x
    cases j with
    | inl f => simp only [Grid.bCoeff]; split <;> positivity
    | inr Y => exact mul_nonneg hC.le (hq Y x)
  · intro j
    cases j with
    | inl f => exact (fine_incidence_row g f).trans (by linarith)
    | inr Y =>
      simp only [Grid.bCoeff, ← mul_sum, hrow, mul_one]
      linarith
  · intro x
    have hQ (Y : g.Y) : g.Q φ Y x ≤ 1 := by
      rw [← hrow Y]
      exact single_le_sum (fun z _ => hq Y z) (mem_univ x)
    have hz (Y : g.Y) : Y ≠ g.index x → g.Q φ Y x = 0 := by
      intro hn
      simp [Grid.Q, Grid.raw, Ne.symm hn]
    have hs : ∑ Y, g.Q φ Y x ≤ 1 := by
      rw [sum_eq_single (g.index x)]
      · exact hQ _
      · exact fun Y _ hn => hz Y hn
      · simp
    rw [Fintype.sum_sum_type]
    simp only [Grid.bCoeff, ← mul_sum]
    have h := fine_incidence_col g x
    have h' := mul_le_mul_of_nonneg_left hs hC.le
    linarith

theorem aCoeff_bounds (g : Grid) {C₁ c₁ C₂ c₂ τ B₁ B₂ : ℝ} (M : ℕ)
    (h₁ : 0 < C₁) (h₂ : 0 < C₂) (hτ : 0 < τ)
    (hr₁ : ∀ j, ∑ e, Real.exp (-c₁ * g.inputDistance j e) ≤ B₁)
    (hc₁ : ∀ e, ∑ f : Bond g.fine, Real.exp (-c₁ * g.inputDistance (.inl f) e) ≤
      B₁ * ((g.L : ℝ)+1)^2)
    (hr₂ : ∀ j, ∑ e, Real.exp (-c₂ * g.inputDistance j e) ≤ B₂)
    (hc₂ : ∀ e, ∑ f : Bond g.fine, Real.exp (-c₂ * g.inputDistance (.inl f) e) ≤
      B₂ * ((g.L : ℝ)+1)^2)
    (hn₂ : ∀ e, ∑ Y : g.Y, Real.exp (-c₂ * g.inputDistance (.inr Y) e) ≤ B₂)
    (hsmall : C₂ * τ * B₂ ≤ C₁ * (g.L : ℝ)^(-9/10 : ℝ) * B₁) :
    let a := g.aCoeff C₁ c₁ C₂ c₂ τ M
    let R := 2 * C₁ * (g.L : ℝ)^(-9/10 : ℝ) * B₁
    (∀ j e, 0 ≤ a j e) ∧
    (∀ f : Bond g.fine, ∑ e, a (.inl f) e ≤ R) ∧
    (∀ Y : g.Y, ∑ e, a (.inr Y) e ≤ C₂*B₂) ∧
    (∀ e, ∑ f : Bond g.fine, a (.inl f) e ≤ R * ((g.L : ℝ)+1)^2) ∧
    ∀ e, ∑ Y : g.Y, a (.inr Y) e ≤ C₂*B₂ := by
  dsimp only
  let r := C₁ * (g.L : ℝ)^(-9/10 : ℝ)
  let z := C₂ * τ
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hf (f : Bond g.fine) (e : Bond g.coarse) :
      g.aCoeff C₁ c₁ C₂ c₂ τ M (.inl f) e ≤
        r * Real.exp (-c₁ * g.inputDistance (.inl f) e) +
        z * Real.exp (-c₂ * g.inputDistance (.inl f) e) := by
    simp only [Grid.aCoeff]
    split_ifs
    · exact le_rfl
    · dsimp [r,z]; positivity
  have hn (Y : g.Y) (e : Bond g.coarse) :
      g.aCoeff C₁ c₁ C₂ c₂ τ M (.inr Y) e ≤
        C₂ * Real.exp (-c₂ * g.inputDistance (.inr Y) e) := by
    simp only [Grid.aCoeff]
    split_ifs
    · exact le_rfl
    · positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j e
    cases j <;> unfold Grid.aCoeff <;> split <;> positivity
  · intro f
    have h := sum_le_sum (s := (univ : Finset (Bond g.coarse))) (fun e _ => hf f e)
    simp only [sum_add_distrib, ← mul_sum] at h
    have h' := mul_le_mul_of_nonneg_left (hr₁ (.inl f)) hr
    have h'' := mul_le_mul_of_nonneg_left (hr₂ (.inl f)) hz
    change z*B₂ ≤ r*B₁ at hsmall
    change _ ≤ 2*C₁*(g.L:ℝ)^(-9/10 : ℝ)*B₁
    dsimp [r,z] at *
    linarith
  · intro Y
    have h := sum_le_sum (s := (univ : Finset (Bond g.coarse))) (fun e _ => hn Y e)
    rw [← mul_sum] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hr₂ (.inr Y)) h₂.le)
  · intro e
    have h := sum_le_sum (s := (univ : Finset (Bond g.fine))) (fun f _ => hf f e)
    simp only [sum_add_distrib, ← mul_sum] at h
    have h' := mul_le_mul_of_nonneg_left (hc₁ e) hr
    have h'' := mul_le_mul_of_nonneg_left (hc₂ e) hz
    change z*B₂ ≤ r*B₁ at hsmall
    have h''' := mul_le_mul_of_nonneg_right hsmall (sq_nonneg ((g.L : ℝ)+1))
    dsimp [r,z] at h h' h'' h'''
    linarith only [h, h', h'', h''']
  · intro e
    have h := sum_le_sum (s := (univ : Finset g.Y)) (fun Y _ => hn Y e)
    rw [← mul_sum] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hn₂ e) h₂.le)

end SigmaModel.Compact.AllocationProof





