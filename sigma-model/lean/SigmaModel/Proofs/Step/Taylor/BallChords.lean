module

public import SigmaModel.Defs.Step.Restore
public import SigmaModel.Proofs.Tools.Place.Place
public import SigmaModel.Proofs.Tools.TorusDist.Distance

/-! Chord control including the boundary of the output ball (L2086). -/

public section

namespace SigmaModel.ModelTaylorAux

open Classical ObsTorus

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
    · apply euclNorm_mono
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
    · apply euclNorm_mono
      intro j
      by_cases hj : j = i
      · subst j
        simp only [x, Pi.sub_apply, Pi.add_apply, unitStep, Pi.single_eq_same]
        rw [abs_of_nonpos (by omega : y i + 1 - o i ≤ 0),
          abs_of_nonpos (by omega : y i - o i ≤ 0)]
        omega
      · simp [x, unitStep, Pi.single_eq_of_ne hj]
    · fin_cases i <;> simp [x, stepNorm, unitStep] at hi hpos ⊢ <;> omega

/-- Every plane-ball site can be joined to its anchor by a shortest lattice path inside the ball.
Consequently the tested chord bound telescopes all the way to the boundary. -/
theorem ball_chord {n : ℕ} (V : Config Lattice n) (o y : Lattice) (M : ℕ)
    (u : ℝ) (hu : 0 ≤ u) (hy : y ∈ Periods.plane.ball M o)
    (hV : ∀ e ∈ Periods.plane.bondsIn (Periods.plane.ball M o),
      ‖Periods.plane.diff V e‖ < 4 * u) :
    ‖(V y : Amb n) - V o‖ ≤ 4 * u * stepNorm (y - o) := by
  let _ : DecidableEq Lattice := Classical.decEq _
  have hmem (z : Lattice) : z ∈ Periods.plane.ball M o ↔ euclNorm (z - o) ≤ M := by
    simp [Periods.ball, Periods.plane, Tools.mem_plane_ball]
  have h : ∀ m (z : Lattice), stepNorm (z - o) = m → z ∈ Periods.plane.ball M o →
      ‖(V z : Amb n) - V o‖ ≤ 4 * u * m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro z hz hzm
      by_cases heq : z = o
      · subst z
        simp
        positivity
      obtain ⟨x, hxy, hdist, hstep⟩ := inward heq
      have hx : x ∈ Periods.plane.ball M o := (hmem x).mpr
        (hdist.trans ((hmem z).mp hzm))
      have hshort : ‖(V z : Amb n) - V x‖ ≤ 4 * u := by
        obtain ⟨i, hi | hi⟩ := hxy
        · have hb : (x, i) ∈ Periods.plane.bondsIn (Periods.plane.ball M o) := by
            unfold Periods.bondsIn
            apply Finset.mem_filter.mpr
            refine ⟨Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩, ?_⟩
            change x + unitStep i ∈ Periods.plane.ball M o
            rwa [← hi]
          have hh := (hV (x, i) hb).le
          change ‖(V (x + unitStep i) : Amb n) - V x‖ ≤ 4 * u at hh
          rwa [← hi] at hh
        · have hb : (z, i) ∈ Periods.plane.bondsIn (Periods.plane.ball M o) := by
            unfold Periods.bondsIn
            apply Finset.mem_filter.mpr
            refine ⟨Finset.mem_product.mpr ⟨hzm, Finset.mem_univ _⟩, ?_⟩
            change z + unitStep i ∈ Periods.plane.ball M o
            rwa [← hi]
          rw [norm_sub_rev]
          have hh := (hV (z, i) hb).le
          change ‖(V (z + unitStep i) : Amb n) - V z‖ ≤ 4 * u at hh
          rwa [← hi] at hh
      have hm : stepNorm (x - o) < m := by omega
      calc
        _ ≤ ‖(V z : Amb n) - V x‖ + ‖(V x : Amb n) - V o‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ 4 * u + 4 * u * stepNorm (x - o) :=
          add_le_add hshort (ih _ hm x rfl hx)
        _ = 4 * u * m := by
          have : (m : ℝ) = (stepNorm (x - o) : ℝ) + 1 := by exact_mod_cast (hz ▸ hstep).symm
          rw [this]
          ring
  exact h _ y rfl hy

end SigmaModel.ModelTaylorAux
