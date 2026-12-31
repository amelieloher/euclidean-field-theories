module

public import SigmaModel.Proofs.Bg.Lattice.GreenBounds.CenteredLattice

/-!
# Finite-difference estimates along coordinate paths

L2595 uses a path from zero whose vertices stay within the radius of its
endpoint. Summing first differences along such a path bounds an increment.
-/

public section

namespace SigmaModel.Bg.GreenBounds

private def latticeLength (x : Lattice) : ℕ := (x 0).natAbs + (x 1).natAbs

theorem latticeRadius_le_of_coord_abs_le {x y : Lattice}
    (h : ∀ i, |(x i : ℝ)| ≤ |(y i : ℝ)|) : latticeRadius x ≤ latticeRadius y := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (latticeRadius_nonneg _) ?_
  rw [latticeRadius_sq, latticeRadius_sq]
  apply Finset.sum_le_sum
  intro i _
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i) 2

theorem signedStep_apply (u : Fin 2 × Bool) (i : Fin 2) :
    signedStep u i = if i = u.1 then (if u.2 then 1 else -1) else 0 := by
  by_cases h : i = u.1
  · subst i
    cases hu : u.2 <;> simp [signedStep, latticeStep, hu]
  · cases hu : u.2 <;> simp [signedStep, latticeStep, hu, h]

private theorem latticeLength_le (x : Lattice) : (latticeLength x : ℝ) ≤ 2 * latticeRadius x := by
  have h (i : Fin 2) : ((x i).natAbs : ℝ) = |(x i : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  dsimp [latticeLength]
  rw [Nat.cast_add, h, h]
  linarith only [abs_coord_le_latticeRadius x 0, abs_coord_le_latticeRadius x 1]

private theorem lattice_predecessor (x : Lattice) (hx : x ≠ 0) :
    ∃ (u : Fin 2 × Bool) (y : Lattice), y + signedStep u = x ∧
      latticeLength y + 1 = latticeLength x ∧ latticeRadius y ≤ latticeRadius x := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  let b : Bool := decide (0 ≤ x i)
  let u : Fin 2 × Bool := (i, b)
  let y := x - signedStep u
  have hy (j : Fin 2) : y j = x j - (if j = i then (if b then 1 else -1) else 0) := by
    simp only [y, Pi.sub_apply, signedStep_apply, u]
  have hdecr : (y i).natAbs + 1 = (x i).natAbs := by
    rw [hy, ite_eq_left rfl]
    by_cases h : 0 ≤ x i
    · simp only [b, h, decide_true, ite_true]
      omega
    · simp only [b, h, decide_false, Bool.false_eq_true, ite_false]
      omega
  have heq (j : Fin 2) (hj : j ≠ i) : y j = x j := by rw [hy, ite_eq_right hj, sub_zero]
  refine ⟨u, y, sub_add_cancel _ _, ?_, latticeRadius_le_of_coord_abs_le ?_⟩
  · unfold latticeLength
    fin_cases i
    · have h' := heq 1 (by decide)
      change y 1 = x 1 at h'
      change (y 0).natAbs + 1 = (x 0).natAbs at hdecr
      rw [h']
      omega
    · have h' := heq 0 (by decide)
      change y 0 = x 0 at h'
      change (y 1).natAbs + 1 = (x 1).natAbs at hdecr
      rw [h']
      omega
  · intro j
    by_cases h : j = i
    · subst j
      rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
      exact_mod_cast (show (y i).natAbs ≤ (x i).natAbs by omega)
    · rw [heq j h]

/-- A path estimate for a function with bounded one-step increments in a lattice ball. -/
theorem abs_sub_at_zero_le (f : Lattice → ℝ) (r B : ℝ) (hB : 0 ≤ B)
    (h : ∀ y, latticeRadius y ≤ r → ∀ u,
      |f (y + signedStep u) - f y| ≤ B) (x : Lattice) (hx : latticeRadius x ≤ r) :
    |f x - f 0| ≤ 2 * r * B := by
  have hn : ∀ n : ℕ, ∀ z : Lattice, latticeLength z = n → latticeRadius z ≤ r →
      |f z - f 0| ≤ (n : ℝ) * B := by
    intro n
    induction n with
    | zero =>
      intro z hz _
      have hz₀ : z = 0 := by
        ext i
        unfold latticeLength at hz
        fin_cases i
        · change z 0 = 0
          exact Int.natAbs_eq_zero.mp (by omega)
        · change z 1 = 0
          exact Int.natAbs_eq_zero.mp (by omega)
      simp [hz₀]
    | succ n ih =>
      intro z hz hr
      have hz₀ : z ≠ 0 := by intro he; simp [he, latticeLength] at hz
      obtain ⟨u, y, hy, hy₀, hy₁⟩ := lattice_predecessor z hz₀
      have hyₙ : latticeLength y = n := by omega
      have hR := hy₁.trans hr
      have hstep := h y hR u
      rw [hy] at hstep
      calc
        _ ≤ |f z - f y| + |f y - f 0| := abs_sub_le _ _ _
        _ ≤ B + (n : ℝ) * B := add_le_add hstep (ih y hyₙ hR)
        _ = _ := by push_cast; ring
  have hl := (latticeLength_le x).trans (by linarith only [hx] : 2 * latticeRadius x ≤ 2 * r)
  exact (hn _ _ rfl hx).trans (mul_le_mul_of_nonneg_right hl hB)

end SigmaModel.Bg.GreenBounds
