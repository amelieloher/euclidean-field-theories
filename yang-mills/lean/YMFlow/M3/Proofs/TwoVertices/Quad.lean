module

public import YMFlow.Paper.Defs.AppBFun
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# l.twovertices, helper: quadruples and products of truncated series

A quadruple `(a₁₁, a₁₀, a₀₁, a₀₀)` holds the values of a quantity with the offsets of the two vertices kept (`1`) or
removed (`0`). `QB A ε` asks `|a₀₀| ≤ A`, that removing one offset changes it by at most `Aε`, and that the mixed
difference is at most `Aε²`. These bounds are stable under sums and products (constant `9`, for `0 ≤ ε ≤ 1`), hence
for `coefProd` of factors whose coefficients of `t^j` have the bound `A R^{2j}`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.TwoVertices

open YMFlow

/-- The bounds of a quadruple. -/
def QB (A ε a₁₁ a₁₀ a₀₁ a₀₀ : ℝ) : Prop :=
  |a₀₀| ≤ A ∧ |a₁₀ - a₀₀| ≤ A * ε ∧ |a₀₁ - a₀₀| ≤ A * ε ∧ |a₁₁ - a₁₀ - a₀₁ + a₀₀| ≤ A * ε ^ 2

theorem abs_add_le_of {a b X Y : ℝ} (ha : |a| ≤ X) (hb : |b| ≤ Y) : |a + b| ≤ X + Y :=
  (abs_add_le a b).trans (add_le_add ha hb)

theorem abs_mul_le_of {a b X Y : ℝ} (ha : |a| ≤ X) (hb : |b| ≤ Y) : |a * b| ≤ X * Y := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem QB.nonneg {A ε a₁₁ a₁₀ a₀₁ a₀₀ : ℝ} (h : QB A ε a₁₁ a₁₀ a₀₁ a₀₀) : 0 ≤ A :=
  (abs_nonneg _).trans h.1

theorem QB.self {A ε a : ℝ} (hε : 0 ≤ ε) (h : |a| ≤ A) : QB A ε a a a a := by
  have hA : 0 ≤ A := (abs_nonneg _).trans h
  refine ⟨h, ?_, ?_, ?_⟩ <;> simp <;> positivity

theorem QB.mono {A A' ε a₁₁ a₁₀ a₀₁ a₀₀ : ℝ} (hε : 0 ≤ ε) (h : QB A ε a₁₁ a₁₀ a₀₁ a₀₀) (hA : A ≤ A') :
    QB A' ε a₁₁ a₁₀ a₀₁ a₀₀ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1.trans hA, h2.trans ?_, h3.trans ?_, h4.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right hA hε
  · exact mul_le_mul_of_nonneg_right hA hε
  · exact mul_le_mul_of_nonneg_right hA (by positivity)

theorem QB.zero {ε : ℝ} (hε : 0 ≤ ε) : QB 0 ε 0 0 0 0 := QB.self hε (by simp)

theorem QB.add {A B ε a₁₁ a₁₀ a₀₁ a₀₀ b₁₁ b₁₀ b₀₁ b₀₀ : ℝ} (ha : QB A ε a₁₁ a₁₀ a₀₁ a₀₀)
    (hb : QB B ε b₁₁ b₁₀ b₀₁ b₀₀) : QB (A + B) ε (a₁₁ + b₁₁) (a₁₀ + b₁₀) (a₀₁ + b₀₁) (a₀₀ + b₀₀) := by
  obtain ⟨h1, h2, h3, h4⟩ := ha
  obtain ⟨k1, k2, k3, k4⟩ := hb
  refine ⟨abs_add_le_of h1 k1, ?_, ?_, ?_⟩
  · have := abs_add_le_of h2 k2
    rw [← add_mul] at this
    convert this using 2; ring
  · have := abs_add_le_of h3 k3
    rw [← add_mul] at this
    convert this using 2; ring
  · have := abs_add_le_of h4 k4
    rw [← add_mul] at this
    convert this using 2; ring

theorem QB.const_mul {A ε a₁₁ a₁₀ a₀₁ a₀₀ : ℝ} (c : ℝ) (h : QB A ε a₁₁ a₁₀ a₀₁ a₀₀) :
    QB (|c| * A) ε (c * a₁₁) (c * a₁₀) (c * a₀₁) (c * a₀₀) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg c)
  · rw [← mul_sub, abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg c)
  · rw [← mul_sub, abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left h3 (abs_nonneg c)
  · have e : c * a₁₁ - c * a₁₀ - c * a₀₁ + c * a₀₀ = c * (a₁₁ - a₁₀ - a₀₁ + a₀₀) := by ring
    rw [e, abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left h4 (abs_nonneg c)

/-- **Products.** -/
theorem QB.mul {A B ε a₁₁ a₁₀ a₀₁ a₀₀ b₁₁ b₁₀ b₀₁ b₀₀ : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (ha : QB A ε a₁₁ a₁₀ a₀₁ a₀₀) (hb : QB B ε b₁₁ b₁₀ b₀₁ b₀₀) :
    QB (9 * A * B) ε (a₁₁ * b₁₁) (a₁₀ * b₁₀) (a₀₁ * b₀₁) (a₀₀ * b₀₀) := by
  have hA := ha.nonneg
  have hB := hb.nonneg
  obtain ⟨h1, h2, h3, h4⟩ := ha
  obtain ⟨k1, k2, k3, k4⟩ := hb
  have hε2 : ε ^ 2 ≤ ε := by nlinarith
  have hAB : 0 ≤ A * B := mul_nonneg hA hB
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := abs_mul_le_of h1 k1
    nlinarith
  · have e : a₁₀ * b₁₀ - a₀₀ * b₀₀ = a₀₀ * (b₁₀ - b₀₀) + (a₁₀ - a₀₀) * b₀₀ + (a₁₀ - a₀₀) * (b₁₀ - b₀₀) := by
      ring
    rw [e]
    have := abs_add_le_of (abs_add_le_of (abs_mul_le_of h1 k2) (abs_mul_le_of h2 k1)) (abs_mul_le_of h2 k2)
    refine this.trans ?_
    have : A * ε * (B * ε) ≤ A * B * ε := by nlinarith [mul_nonneg hAB hε]
    nlinarith [mul_nonneg hAB hε]
  · have e : a₀₁ * b₀₁ - a₀₀ * b₀₀ = a₀₀ * (b₀₁ - b₀₀) + (a₀₁ - a₀₀) * b₀₀ + (a₀₁ - a₀₀) * (b₀₁ - b₀₀) := by
      ring
    rw [e]
    have := abs_add_le_of (abs_add_le_of (abs_mul_le_of h1 k3) (abs_mul_le_of h3 k1)) (abs_mul_le_of h3 k3)
    refine this.trans ?_
    have : A * ε * (B * ε) ≤ A * B * ε := by nlinarith [mul_nonneg hAB hε]
    nlinarith [mul_nonneg hAB hε]
  · set e := a₁₁ - a₁₀ - a₀₁ + a₀₀
    set f := b₁₁ - b₁₀ - b₀₁ + b₀₀
    have key : a₁₁ * b₁₁ - a₁₀ * b₁₀ - a₀₁ * b₀₁ + a₀₀ * b₀₀ =
        a₀₀ * f + e * b₀₀ + (a₁₀ - a₀₀) * (b₀₁ - b₀₀) + (a₀₁ - a₀₀) * (b₁₀ - b₀₀) +
          (a₁₀ - a₀₀) * f + e * (b₁₀ - b₀₀) + (a₀₁ - a₀₀) * f + e * (b₀₁ - b₀₀) + e * f := by
      simp only [e, f]; ring
    rw [key]
    have t := abs_add_le_of (abs_add_le_of (abs_add_le_of (abs_add_le_of (abs_add_le_of (abs_add_le_of
      (abs_add_le_of (abs_add_le_of (abs_mul_le_of h1 k4) (abs_mul_le_of h4 k1)) (abs_mul_le_of h2 k3))
      (abs_mul_le_of h3 k2)) (abs_mul_le_of h2 k4)) (abs_mul_le_of h4 k2)) (abs_mul_le_of h3 k4))
      (abs_mul_le_of h4 k3)) (abs_mul_le_of h4 k4)
    refine t.trans ?_
    have hε3 : ε ^ 3 ≤ ε ^ 2 := by nlinarith [sq_nonneg ε]
    have hε4 : ε ^ 4 ≤ ε ^ 2 := by nlinarith [sq_nonneg ε]
    have q1 : A * ε * (B * ε) = A * B * ε ^ 2 := by ring
    have q2 : A * ε * (B * ε ^ 2) ≤ A * B * ε ^ 2 := by
      have : A * ε * (B * ε ^ 2) = A * B * ε ^ 3 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hε3 hAB
    have q3 : A * ε ^ 2 * (B * ε) ≤ A * B * ε ^ 2 := by
      have : A * ε ^ 2 * (B * ε) = A * B * ε ^ 3 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hε3 hAB
    have q4 : A * ε ^ 2 * (B * ε ^ 2) ≤ A * B * ε ^ 2 := by
      have : A * ε ^ 2 * (B * ε ^ 2) = A * B * ε ^ 4 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hε4 hAB
    have q0 : A * (B * ε ^ 2) = A * B * ε ^ 2 := by ring
    have q0' : A * ε ^ 2 * B = A * B * ε ^ 2 := by ring
    nlinarith

theorem QB.sum {ι : Type*} (s : Finset ι) {ε : ℝ} (hε : 0 ≤ ε) {A : ι → ℝ} {a₁₁ a₁₀ a₀₁ a₀₀ : ι → ℝ}
    (h : ∀ i ∈ s, QB (A i) ε (a₁₁ i) (a₁₀ i) (a₀₁ i) (a₀₀ i)) :
    QB (∑ i ∈ s, A i) ε (∑ i ∈ s, a₁₁ i) (∑ i ∈ s, a₁₀ i) (∑ i ∈ s, a₀₁ i) (∑ i ∈ s, a₀₀ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using QB.zero hε
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem QB.prod {ι : Type*} (s : Finset ι) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) {A : ι → ℝ}
    {a₁₁ a₁₀ a₀₁ a₀₀ : ι → ℝ} (h : ∀ i ∈ s, QB (A i) ε (a₁₁ i) (a₁₀ i) (a₀₁ i) (a₀₀ i)) :
    QB (9 ^ s.card * ∏ i ∈ s, A i) ε (∏ i ∈ s, a₁₁ i) (∏ i ∈ s, a₁₀ i) (∏ i ∈ s, a₀₁ i) (∏ i ∈ s, a₀₀ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using QB.self hε (a := 1) (A := 1) (by simp)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have := QB.mul hε hε1 (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    convert this using 1
    ring

/-! ## `coefProd` -/

/-- **Products of truncated series** whose coefficients of `t^j` have the bounds `A_k ρ^j`. -/
theorem QB.coefProd {m : ℕ} {ε ρ : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hρ : 0 ≤ ρ) {A : Fin m → ℝ}
    {f₁₁ f₁₀ f₀₁ f₀₀ : Fin m → Fin 3 → ℝ}
    (h : ∀ (k : Fin m) (j : Fin 3), QB (A k * ρ ^ (j : ℕ)) ε (f₁₁ k j) (f₁₀ k j) (f₀₁ k j) (f₀₀ k j)) (n : ℕ) :
    QB (3 ^ m * (9 ^ m * ∏ k, A k) * ρ ^ n) ε (YMFlow.coefProd f₁₁ n) (YMFlow.coefProd f₁₀ n)
      (YMFlow.coefProd f₀₁ n) (YMFlow.coefProd f₀₀ n) := by
  have hA : ∀ k, 0 ≤ A k := fun k => by
    have h0 := (h k 0).nonneg
    simpa using h0
  have hterm : ∀ c : Fin m → Fin 3, QB ((9 ^ m * ∏ k, A k) * ρ ^ n) ε
      (if ∑ k, (c k : ℕ) = n then ∏ k, f₁₁ k (c k) else 0) (if ∑ k, (c k : ℕ) = n then ∏ k, f₁₀ k (c k) else 0)
      (if ∑ k, (c k : ℕ) = n then ∏ k, f₀₁ k (c k) else 0)
      (if ∑ k, (c k : ℕ) = n then ∏ k, f₀₀ k (c k) else 0) := by
    intro c
    split_ifs with hc
    · have := QB.prod Finset.univ hε hε1 (fun k _ => h k (c k))
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hc, Finset.card_univ, Fintype.card_fin] at this
      convert this using 1
      ring
    · refine QB.self hε ?_
      rw [abs_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun k _ => hA k)) (pow_nonneg hρ n)
  have := QB.sum Finset.univ hε (fun c _ => hterm c)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul] at this
  push_cast at this
  unfold YMFlow.coefProd
  convert this using 1
  ring

end YMFlow.M3.Proofs.TwoVertices
