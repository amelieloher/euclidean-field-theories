module

public import SigmaModel.Defs.Step.Restore
public import SigmaModel.Proofs.Tools.Place.Place
public import SigmaModel.Proofs.Drift.HighPrediction.Geometry

/-! The chord estimate inside the output ball of LowExpansionParts (L2036).
The coordinate induction adapts this repository's Tools/Place/Place.lean. -/

public section

namespace SigmaModel.LowExpansionAux

open Classical Tools

private theorem move_toward (c z : Lattice) (i : Fin 2) (d : ℤ)
    (hd : |z i + d - c i| < |z i - c i|) :
    euclNorm (z + (Pi.single i d : Lattice) - c) ≤ euclNorm (z - c) ∧
      stepNorm (z + (Pi.single i d : Lattice) - c) < stepNorm (z - c) := by
  have h (j : Fin 2) : |(z + (Pi.single i d : Lattice) - c) j| ≤ |(z - c) j| := by
    by_cases hj : j = i
    · subst j
      simpa using hd.le
    · simp [hj]
  have hsq (j : Fin 2) : ((z + (Pi.single i d : Lattice) - c) j : ℝ) ^ 2 ≤
      ((z - c) j : ℝ) ^ 2 := by
    exact_mod_cast sq_le_sq.mpr (h j)
  refine ⟨Real.sqrt_le_sqrt (add_le_add (hsq 0) (hsq 1)), ?_⟩
  unfold stepNorm
  have hi : ((z + (Pi.single i d : Lattice) - c) i).natAbs < ((z - c) i).natAbs := by
    rw [← Nat.cast_lt (α := ℤ), Int.natCast_natAbs, Int.natCast_natAbs]
    simpa using hd
  have h' (j : Fin 2) : ((z + (Pi.single i d : Lattice) - c) j).natAbs ≤ ((z - c) j).natAbs := by
    rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, Int.natCast_natAbs]
    exact h j
  have hx : i = 0 ∨ i = 1 := by omega
  rcases hx with rfl | rfl <;> have := h' 0 <;> have := h' 1 <;> omega

/-- A plane ball admits monotone coordinate paths to its centre, along which short
bond chords telescope. -/
theorem ball_chord {n : ℕ} (V : Config Lattice n) (c : Lattice) (M : ℕ) (u : ℝ)
    (hu : 0 ≤ u)
    (h : ∀ e ∈ Periods.plane.bondsIn (Periods.plane.ball M c),
      ‖Periods.plane.diff V e‖ < 4 * u) :
    ∀ z ∈ Periods.plane.ball M c, ‖(V z : Amb n) - V c‖ ≤ 4 * u * stepNorm (z - c) := by
  classical
  have he : Periods.plane.ball M c = planeBall c M := by
    simp [Periods.ball, Periods.plane]
  rw [he] at h ⊢
  intro z hz
  generalize hn : stepNorm (z - c) = k
  induction k using Nat.strong_induction_on generalizing z with
  | h k ih =>
    by_cases hc : z = c
    · subst z
      simp
      positivity
    have hex : ∃ i, z i ≠ c i := by
      by_contra! h
      exact hc (funext h)
    obtain ⟨i, hi⟩ := hex
    let d : ℤ := if z i < c i then 1 else -1
    have hd : |z i + d - c i| < |z i - c i| := by
      dsimp [d]
      split <;> rename_i ht
      · rw [abs_of_nonpos (by omega : z i + 1 - c i ≤ 0),
          abs_of_neg (by omega : z i - c i < 0)]
        omega
      · rw [abs_of_nonneg (by omega : z i + -1 - c i ≥ 0),
          abs_of_pos (by omega : 0 < z i - c i)]
        omega
    let w := z + (Pi.single i d : Lattice)
    obtain ⟨hwd, hwk⟩ := move_toward c z i d hd
    have hw : w ∈ planeBall c M := (mem_plane_ball _ _ _).mpr
      (hwd.trans ((mem_plane_ball _ _ _).mp hz))
    have hp := ih (stepNorm (w - c)) (hn ▸ hwk) w hw rfl
    have hstep : Pi.single i d = unitStep i ∨ Pi.single i d = -unitStep i := by
      dsimp [d]
      split
      · exact Or.inl rfl
      · right
        ext j
        by_cases hj : j = i <;> simp [unitStep, hj]
    have hzw : ‖(V z : Amb n) - V w‖ ≤ 4 * u := by
      rcases hstep with hs | hs
      · have he : w = z + unitStep i := congrArg (z + ·) hs
        have hm : (z, i) ∈ Periods.plane.bondsIn (planeBall c M) := by
          simp only [Periods.bondsIn, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
            and_true]
          refine ⟨hz, ?_⟩
          change z + unitStep i ∈ planeBall c M
          rwa [← he]
        have hh := h (z, i) hm
        change ‖(V (z + unitStep i) : Amb n) - V z‖ < 4 * u at hh
        rw [he, norm_sub_rev]
        exact hh.le
      · have he : z = w + unitStep i := by
          dsimp [w]
          rw [hs]
          abel
        have hm : (w, i) ∈ Periods.plane.bondsIn (planeBall c M) := by
          simp only [Periods.bondsIn, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
            and_true]
          refine ⟨hw, ?_⟩
          change w + unitStep i ∈ planeBall c M
          rwa [← he]
        have hh := h (w, i) hm
        change ‖(V (w + unitStep i) : Amb n) - V w‖ < 4 * u at hh
        rw [he]
        exact hh.le
    change stepNorm (w - c) < stepNorm (z - c) at hwk
    have hlen : ((stepNorm (w - c) : ℝ) + 1) ≤ k := by
      exact_mod_cast (show stepNorm (w - c) + 1 ≤ k by omega)
    calc
      _ = ‖((V z : Amb n) - V w) + ((V w : Amb n) - V c)‖ := by congr 1; abel
      _ ≤ ‖(V z : Amb n) - V w‖ + ‖(V w : Amb n) - V c‖ := norm_add_le _ _
      _ ≤ 4 * u + 4 * u * stepNorm (w - c) := add_le_add hzw hp
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hlen (by positivity : 0 ≤ 4 * u)]

end SigmaModel.LowExpansionAux
