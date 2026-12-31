module

public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases
public import YMFlow.Defs.Lattice

/-!
# Quadratic: the algebra of the second moment tensor

A tensor `A i i' b c` on `Fin 4` which vanishes unless the indices pair up, is invariant under the
permutations of `Fin 4`, symmetric in `b, c`, and satisfies `∑_{i'} k_{i'} Q_{ii'}(k) = 0` is a
multiple of `|k|² δ - k kᵀ`.
-/

public section

namespace YMFlow.M1.Quadratic

open YMFlow

theorem ex_perm1 (i : Dir) : ∃ τ : Equiv.Perm Dir, τ i = 0 := ⟨Equiv.swap i 0, Equiv.swap_apply_left _ _⟩

theorem ex_perm2 (i b : Dir) (hne : i ≠ b) : ∃ τ : Equiv.Perm Dir, τ i = 0 ∧ τ b = 1 := by
  have h0 : (Equiv.swap i 0) i = 0 := Equiv.swap_apply_left _ _
  have hb : (Equiv.swap i 0) b ≠ 0 := fun h => hne ((Equiv.swap i 0).injective (h.trans h0.symm)).symm
  refine ⟨Equiv.swap ((Equiv.swap i 0) b) 1 * Equiv.swap i 0, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, h0]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hb) (by decide)
  · rw [Equiv.Perm.mul_apply]
    exact Equiv.swap_apply_left _ _

/-- The pairing pattern of the indices. -/
def Pat (i i' b c : Dir) : Prop := (i = i' ∧ b = c) ∨ (i = b ∧ i' = c) ∨ (i = c ∧ i' = b)

theorem exists_odd_int (i i' b c : Dir) (h : ¬ Pat i i' b c) : ∃ a : Dir,
    (if i = a then (-1 : ℤ) else 1) * (if i' = a then (-1 : ℤ) else 1) * (if b = a then (-1 : ℤ) else 1) *
      (if c = a then (-1 : ℤ) else 1) = -1 := by
  revert i i' b c
  unfold Pat
  decide

theorem exists_odd (i i' b c : Dir) (h : ¬ Pat i i' b c) : ∃ a : Dir,
    (if i = a then (-1 : ℝ) else 1) * (if i' = a then (-1 : ℝ) else 1) * (if b = a then (-1 : ℝ) else 1) *
      (if c = a then (-1 : ℝ) else 1) = -1 := by
  obtain ⟨a, ha⟩ := exists_odd_int i i' b c h
  refine ⟨a, ?_⟩
  have := congrArg (Int.cast : ℤ → ℝ) ha
  push_cast at this
  exact this

variable (A : Dir → Dir → Dir → Dir → ℝ)

theorem A_eq (h1 : ∀ i i' b c, ¬ Pat i i' b c → A i i' b c = 0)
    (h2 : ∀ (τ : Equiv.Perm Dir) i i' b c, A (τ i) (τ i') (τ b) (τ c) = A i i' b c)
    (h3 : ∀ i i' b c, A i i' b c = A i i' c b) (i i' b c : Dir) :
    A i i' b c = if i = i' then (if b = c then (if b = i then A 0 0 0 0 else A 0 0 1 1) else 0)
      else (if b = i ∧ c = i' then A 0 1 0 1 else if b = i' ∧ c = i then A 0 1 0 1 else 0) := by
  by_cases hii : i = i'
  · subst hii
    simp only [if_true]
    by_cases hbc : b = c
    · subst hbc
      simp only [if_true]
      by_cases hbi : b = i
      · subst hbi
        simp only [if_true]
        obtain ⟨τ, hτ⟩ := ex_perm1 b
        have := h2 τ b b b b
        rw [hτ] at this; exact this.symm
      · simp only [hbi, if_false]
        obtain ⟨τ, hτ1, hτ2⟩ := ex_perm2 i b (Ne.symm hbi)
        have := h2 τ i i b b
        rw [hτ1, hτ2] at this; exact this.symm
    · simp only [hbc, if_false]
      refine h1 _ _ _ _ ?_
      unfold Pat
      rintro (⟨_, h⟩ | ⟨h, h'⟩ | ⟨h, h'⟩)
      · exact hbc h
      · exact hbc (h.symm.trans h')
      · exact hbc (h'.symm.trans h)
  · simp only [hii, if_false]
    by_cases hp : b = i ∧ c = i'
    · obtain ⟨rfl, rfl⟩ := hp
      simp only [and_self, if_true]
      obtain ⟨τ, hτ1, hτ2⟩ := ex_perm2 b c hii
      have := h2 τ b c b c
      rw [hτ1, hτ2] at this; exact this.symm
    · simp only [hp, if_false]
      by_cases hq : b = i' ∧ c = i
      · obtain ⟨rfl, rfl⟩ := hq
        simp only [and_self, if_true]
        rw [h3]
        obtain ⟨τ, hτ1, hτ2⟩ := ex_perm2 c b hii
        have := h2 τ c b c b
        rw [hτ1, hτ2] at this; exact this.symm
      · simp only [hq, if_false]
        refine h1 _ _ _ _ ?_
        unfold Pat
        rintro (⟨h, _⟩ | ⟨h, h'⟩ | ⟨h, h'⟩)
        · exact hii h
        · exact hp ⟨h.symm, h'.symm⟩
        · exact hq ⟨h'.symm, h.symm⟩

/-- The tensor determined by `α, β, γ`. -/
def Phi (α β γ : ℝ) (i i' b c : Dir) : ℝ :=
  if i = i' then (if b = c then (if b = i then β else α) else 0)
  else (if b = i ∧ c = i' then γ else if b = i' ∧ c = i then γ else 0)

theorem Q_formula (h1 : ∀ i i' b c, ¬ Pat i i' b c → A i i' b c = 0)
    (h2 : ∀ (τ : Equiv.Perm Dir) i i' b c, A (τ i) (τ i') (τ b) (τ c) = A i i' b c)
    (h3 : ∀ i i' b c, A i i' b c = A i i' c b)
    (h4 : ∀ (i : Dir) (k : Dir → ℝ), ∑ i', k i' * ∑ b, ∑ c, k b * k c * A i i' b c = 0)
    (i i' : Dir) (k : Dir → ℝ) :
    ∑ b, ∑ c, k b * k c * A i i' b c =
      A 0 0 1 1 * ((if i = i' then ∑ a, k a ^ 2 else 0) - k i * k i') := by
  have hA : ∀ i i' b c, A i i' b c = Phi (A 0 0 1 1) (A 0 0 0 0) (A 0 1 0 1) i i' b c :=
    fun i i' b c => A_eq A h1 h2 h3 i i' b c
  generalize A 0 0 1 1 = α at hA ⊢
  generalize A 0 0 0 0 = β at hA
  generalize A 0 1 0 1 = γ at hA
  have e1 := h4 0 ![1, 0, 0, 0]
  have e2 := h4 0 ![1, 1, 0, 0]
  simp only [hA, Phi, Fin.sum_univ_four] at e1 e2
  simp at e1 e2
  have hγ : γ = -α / 2 := by linarith
  subst e1 hγ
  simp only [hA, Phi]
  fin_cases i <;> fin_cases i' <;> simp [Fin.sum_univ_four] <;> ring

end YMFlow.M1.Quadratic
