module

public import SigmaModel.Proofs.Obs.TorusStep.Distance

/-!
# Telescoping within the closed Euclidean ball (L4018, L4058)

The inward-step argument adapts Step/Taylor/BallChords.lean in SigmaModel.
-/

public section

namespace SigmaModel.LiftGluingTools

private theorem inward {o y : Lattice} (hne : y ≠ o) :
    ∃ x, (∃ i, y = x + unitStep i ∨ x = y + unitStep i) ∧
      euclNorm (x - o) ≤ euclNorm (y - o) ∧
      stepNorm (x - o) + 1 = stepNorm (y - o) := by
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ o i := by
    by_contra! h
    exact hne (funext h)
  by_cases hpos : o i < y i
  · let x := y - unitStep i
    refine ⟨x, ⟨i, Or.inl (by dsimp [x]; abel)⟩, ?_, ?_⟩
    · apply ObsTorus.euclNorm_mono
      intro j
      by_cases hj : j = i
      · subst j
        simp only [x, Pi.sub_apply, unitStep, Pi.single_eq_same]
        rw [abs_of_nonneg (by omega : 0 ≤ y i - 1 - o i),
          abs_of_nonneg (by omega : 0 ≤ y i - o i)]
        omega
      · simp [x, unitStep, Pi.single_eq_of_ne hj]
    · fin_cases i <;> simp [x, stepNorm, unitStep] at hi hpos ⊢ <;> omega
  · let x := y + unitStep i
    refine ⟨x, ⟨i, Or.inr rfl⟩, ?_, ?_⟩
    · apply ObsTorus.euclNorm_mono
      intro j
      by_cases hj : j = i
      · subst j
        simp only [x, Pi.sub_apply, Pi.add_apply, unitStep, Pi.single_eq_same]
        rw [abs_of_nonpos (by omega : y i + 1 - o i ≤ 0),
          abs_of_nonpos (by omega : y i - o i ≤ 0)]
        omega
      · simp [x, unitStep, Pi.single_eq_of_ne hj]
    · fin_cases i <;> simp [x, stepNorm, unitStep] at hi hpos ⊢ <;> omega

/-- A uniform edge bound on a closed ball of real radius controls the distance to its centre. -/
theorem ball_chord {E : Type*} [SeminormedAddCommGroup E] (f : Lattice → E)
    (o y : Lattice) {R u : ℝ} (hu : 0 ≤ u) (hy : euclNorm (y - o) ≤ R)
    (h : ∀ x i, euclNorm (x - o) ≤ R → euclNorm (x + unitStep i - o) ≤ R →
      ‖f (x + unitStep i) - f x‖ ≤ u) :
    ‖f y - f o‖ ≤ u * stepNorm (y - o) := by
  generalize hm : stepNorm (y - o) = m
  induction m using Nat.strong_induction_on generalizing y with
  | h m ih =>
    by_cases heq : y = o
    · subst y
      simp
      positivity
    obtain ⟨x, hxy, hdist, hstep⟩ := inward heq
    have hx := hdist.trans hy
    have hshort : ‖f y - f x‖ ≤ u := by
      obtain ⟨i, hi | hi⟩ := hxy
      · exact (hi ▸ h x i hx (hi ▸ hy))
      · rw [norm_sub_rev, hi]
        exact h y i hy (hi ▸ hx)
    have hlt : stepNorm (x - o) < m := by omega
    have hcast : (m : ℝ) = (stepNorm (x - o) : ℝ) + 1 := by
      exact_mod_cast (hm ▸ hstep).symm
    calc
      _ ≤ ‖f y - f x‖ + ‖f x - f o‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ u + u * stepNorm (x - o) := add_le_add hshort (ih _ hlt x hx rfl)
      _ = u * m := by rw [hcast]; ring

end SigmaModel.LiftGluingTools
