module

public import SigmaModel.Defs.Obs.Grid

/-!
# Telescoping along lattice paths (P2:L3260–3263)
A bound of the unit differences on a ball of the plane gives a Lipschitz bound from its centre.
A general lemma, used by `GradStripColumns`.
-/

public section

namespace SigmaModel.GradStripColumns

private theorem stepNorm_update (v : Lattice) (j : Fin 2) (t : ℤ)
    (ht : t.natAbs + 1 = (v j).natAbs) :
    stepNorm (Function.update v j t) + 1 = stepNorm v := by
  unfold stepNorm
  fin_cases j
  · simp at ht ⊢
    omega
  · simp at ht ⊢
    omega

/-- A bound of the unit differences on a ball gives a Lipschitz bound from its centre. -/
theorem abs_sub_le_of_steps (f : Lattice → ℝ) (x₀ : Lattice) (N : ℕ) (M : ℝ)
    (h : ∀ x, stepNorm (x - x₀) ≤ N → ∀ μ, |f (x + unitStep μ) - f x| ≤ M) (x : Lattice)
    (hx : stepNorm (x - x₀) ≤ N) : |f x - f x₀| ≤ M * stepNorm (x - x₀) := by
  induction hn : stepNorm (x - x₀) generalizing x with
  | zero =>
    have : x = x₀ := by
      funext j
      unfold stepNorm at hn
      have h0 : (x - x₀) 0 = 0 := by omega
      have h1 : (x - x₀) 1 = 0 := by omega
      rw [← sub_eq_zero]
      fin_cases j
      · exact h0
      · exact h1
    simp [this]
  | succ n ih =>
    have hj : ∃ j, (x - x₀) j ≠ 0 := by
      by_contra hne
      push Not at hne
      unfold stepNorm at hn
      rw [hne 0, hne 1] at hn
      simp at hn
    obtain ⟨j, hj⟩ := hj
    have key (x' : Lattice) (hx' : stepNorm (x' - x₀) = n) (hstep : |f x - f x'| ≤ M) :
        |f x - f x₀| ≤ M * ((n + 1 : ℕ) : ℝ) := by
      have h2 := ih x' (by omega) hx'
      have h3 := abs_sub_le (f x) (f x') (f x₀)
      push_cast
      linarith
    have move (t : ℤ) (s : ℤ) (ht : t.natAbs + 1 = ((x - x₀) j).natAbs)
        (hs : t = (x - x₀) j + s) : stepNorm (x + Pi.single j s - x₀) = n := by
      have hu : x + Pi.single j s - x₀ = Function.update (x - x₀) j t := by
        funext i
        by_cases hij : i = j
        · subst hij
          simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_same, Function.update_self]
          rw [hs, Pi.sub_apply]
          ring
        · simp [hij]
      have := stepNorm_update (x - x₀) j t ht
      rw [hu]
      omega
    rcases lt_or_gt_of_ne hj with hneg | hpos
    · have h1 : stepNorm (x + unitStep j - x₀) = n :=
        move ((x - x₀) j + 1) 1 (by omega) rfl
      refine key _ h1 ?_
      rw [abs_sub_comm]
      exact h x hx j
    · have h1 : stepNorm (x + Pi.single j (-1) - x₀) = n :=
        move ((x - x₀) j - 1) (-1) (by omega) (by ring)
      refine key _ h1 ?_
      have := h (x + Pi.single j (-1)) (by omega) j
      have he : x + Pi.single j (-1) + unitStep j = x := by
        rw [unitStep, add_assoc, ← Pi.single_add]
        simp
      rwa [he] at this

end SigmaModel.GradStripColumns

end
