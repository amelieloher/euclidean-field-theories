module

public import SigmaModel.Defs.Spin.Window

/-!
# Geometry of the merging operation
L5192–L5196 and L5220. Two nearby input windows can be enclosed at the first
centre; separated windows have disjoint field and test locations.
-/

public section

namespace SigmaModel.MobRadialReduction

private theorem mem_window {x o : Lattice} {r : ℕ} :
    x ∈ spinWindow o r ↔
      ∀ μ : Fin 2, o μ - (r : ℤ) ≤ x μ ∧ x μ ≤ o μ + (r : ℤ) := by
  simp only [spinWindow, Fintype.mem_piFinset, Finset.mem_Icc]

/-- The merged window covers both input windows if their centres are within
the merging distance of L5194 in each coordinate. -/
theorem merge_window {o p : Lattice} {r s : ℕ}
    (h : p ∈ spinWindow o (10*(r+s))) :
    spinWindow o r ∪ spinWindow p s ⊆ spinWindow o (12*(r+s)) := by
  intro x hx
  rw [Finset.mem_union] at hx
  apply mem_window.mpr
  intro μ
  have hp := mem_window.mp h μ
  rcases hx with hx | hx
  · have ho := mem_window.mp hx μ
    push_cast at *
    omega
  · have hs := mem_window.mp hx μ
    push_cast at *
    omega

/-- In the separated case the support of either transported field misses the other test. -/
theorem separated_windows {o p : Lattice} {r s : ℕ}
    (h : p ∉ spinWindow o (10*(r+s))) :
    Disjoint (spinWindow o (6*r)) (spinWindow p s) ∧
    Disjoint (spinWindow p (6*s)) (spinWindow o r) := by
  constructor <;> apply Finset.disjoint_left.mpr
  · intro x hx hy
    apply h
    apply mem_window.mpr
    intro μ
    have h₁ := mem_window.mp hx μ
    have h₂ := mem_window.mp hy μ
    push_cast at *
    omega
  · intro x hx hy
    apply h
    apply mem_window.mpr
    intro μ
    have h₁ := mem_window.mp hx μ
    have h₂ := mem_window.mp hy μ
    push_cast at *
    omega

/-- A multiplier budget exponential in the number of factors is stable under merging. -/
theorem merge_radius_budget {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    12*(24^m+24^n) ≤ 24^(m+n) := by
  have hm' : 24 ≤ (24:ℕ)^m := by
    simpa only [pow_one] using (pow_le_pow_right₀ (by decide : 1 ≤ (24:ℕ)) hm)
  have hn' : 24 ≤ (24:ℕ)^n := by
    simpa only [pow_one] using (pow_le_pow_right₀ (by decide : 1 ≤ (24:ℕ)) hn)
  rw [pow_add]
  have h₁ := Nat.mul_le_mul_left (24^m) hn'
  have h₂ := Nat.mul_le_mul_left (24^n) hm'
  rw [mul_comm (24^n) (24^m)] at h₂
  omega

/-- The natural multiplier used for a group of original factors is compatible with
the radius convention in the definitions. -/
theorem radius_nat_mul (m : ℕ) (b : ℝ) :
    spinRadius (m : ℝ) b = m * spinRadius 1 b := by
  simp [spinRadius, ← Nat.cast_mul]

/-- The radius multiplier strictly decreases in a prediction if it is larger than one. -/
theorem output_multiplier_lt (a : ℕ) (ha : 1 < a) :
    ⌈(a : ℝ)/2⌉₊ < a := by
  have h : (a : ℝ)/2 ≤ ((a-1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    have : (2:ℝ) ≤ a := by exact_mod_cast ha
    linarith
  exact (Nat.ceil_le.mpr h).trans_lt (by omega)

end SigmaModel.MobRadialReduction
