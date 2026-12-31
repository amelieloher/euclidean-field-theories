module

public import SigmaModel.Statements.Exp.Terms
public import SigmaModel.Proofs.Obs.Loads.LoadProjection
public import SigmaModel.Proofs.Obs.Loads.Distance
public import SigmaModel.Proofs.Obs.Loads.Cover
public import SigmaModel.Proofs.Obs.TorusStep.Grid
public import SigmaModel.Proofs.Obs.TorusStep.Distance
public import SigmaModel.Proofs.Loc.Difference.FootprintGeometry
public import SigmaModel.Proofs.Obs.Grid.IndexSpread

/-! # Geometry of local and inherited labels (L1590–L1596, L1648–L1652).
The enlarged supports are connected and their centres can be counted by finite lattice boxes.
-/

public section

namespace SigmaModel.ExpLocalTerms

open ObsLoads
open scoped Matrix Classical

variable {G : Type} [AddCommGroup G] (T : Periods G)

theorem centre_mem_ball (c : Lattice) {r : ℝ} (hr : 0 ≤ r) :
    c ∈ planeBall c r := by
  simp [planeBall, Finset.mem_Icc, euclNorm, hr, Pi.le_def]

theorem mem_ball_iff (c z : Lattice) (r : ℝ) :
    z ∈ planeBall c r ↔ euclNorm (z - c) ≤ r := by
  simp only [planeBall, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨And.right, fun hz => ⟨⟨?_, ?_⟩, hz⟩⟩
  all_goals
    intro i
    have hc := (ObsTorus.coord_abs_le (z - c) i).trans (hz.trans (Nat.le_ceil r))
    simp only [Pi.sub_apply, Int.cast_sub] at hc
    rw [abs_le] at hc
    first
    | exact_mod_cast (show (c i : ℝ) - ⌈r⌉₊ ≤ z i by linarith [hc.1])
    | exact_mod_cast (show (z i : ℝ) ≤ c i + ⌈r⌉₊ by linarith [hc.2])

theorem stepNorm_le_two (z : Lattice) : (stepNorm z : ℝ) ≤ 2 * euclNorm z := by
  simp only [stepNorm, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]
  linarith [ObsTorus.coord_abs_le z 0, ObsTorus.coord_abs_le z 1]

theorem ball_dist {x y : G} {r : ℝ}
    (hy : y ∈ (planeBall (T.lift x) r).image T.proj) :
    (T.graphDist x y : ℝ) ≤ 2 * r := by
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
  have hd := graphDist_le T (x := x) (y := T.proj z) (z := z - T.lift x) (by simp [T.proj_lift])
  exact (Nat.cast_le.mpr hd).trans ((stepNorm_le_two _).trans
    (mul_le_mul_of_nonneg_left ((mem_ball_iff _ _ _).mp hz) (by norm_num)))

theorem mem_ball_of_dist {x y : G} {r : ℝ} (h : (T.graphDist x y : ℝ) ≤ r) :
    y ∈ (planeBall (T.lift x) r).image T.proj := by
  obtain ⟨z, hz, he⟩ := graphDist_witness T x y
  refine Finset.mem_image.mpr ⟨T.lift x + z, (mem_ball_iff _ _ _).mpr ?_, ?_⟩
  · rw [add_sub_cancel_left]
    exact (euclNorm_le_stepNorm z).trans (he ▸ h)
  · rw [map_add, T.proj_lift, hz]
    abel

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

theorem projected_ball_connected (c : Lattice) (r : ℝ) :
    T.Connected ((planeBall c r).image T.proj) := by
  let Q := (planeBall c r).image T.proj
  let adj : G → G → Prop := fun a b => a ∈ Q ∧ b ∈ Q ∧ T.Adj a b
  have hs : Std.Symm adj := ⟨fun _ _ ⟨ha, hb, i, hi⟩ => ⟨hb, ha, i, hi.symm⟩⟩
  have fromCentre (z : Lattice) (hz : z ∈ planeBall c r) :
      Relation.ReflTransGen adj (T.proj c) (T.proj z) := by
    generalize hn : stepNorm (z - c) = k
    induction k using Nat.strong_induction_on generalizing z with
    | h k ih =>
      by_cases he : z = c
      · rw [he]
      have hex : ∃ i, z i ≠ c i := by
        by_contra! h
        exact he (funext h)
      obtain ⟨i, hi⟩ := hex
      let d : ℤ := if z i < c i then 1 else -1
      have hd : |z i + d - c i| < |z i - c i| := by
        dsimp [d]
        split <;> rename_i ht
        · rw [abs_of_nonpos (by omega : z i + 1 - c i ≤ 0),
            abs_of_neg (by omega : z i - c i < 0)]
          omega
        · rw [abs_of_nonneg (by omega : z i + -1 - c i ≥ 0),
            abs_of_pos (by omega : z i - c i > 0)]
          omega
      let w := z + (Pi.single i d : Lattice)
      obtain ⟨hwd, hwk⟩ := move_toward c z i d hd
      have hw : w ∈ planeBall c r := (mem_ball_iff _ _ _).mpr
        (hwd.trans ((mem_ball_iff _ _ _).mp hz))
      have hp := ih (stepNorm (w - c)) (hn ▸ hwk) w hw rfl
      apply hp.tail
      refine ⟨Finset.mem_image.mpr ⟨w, hw, rfl⟩, Finset.mem_image.mpr ⟨z, hz, rfl⟩, i, ?_⟩
      have hstep : Pi.single i d = unitStep i ∨ Pi.single i d = -unitStep i := by
        dsimp [d]
        split
        · exact Or.inl rfl
        · right
          ext j
          by_cases hj : j = i <;> simp [unitStep, hj]
      change T.proj z = T.proj w + T.step i ∨ T.proj w = T.proj z + T.step i
      rcases hstep with h | h
      · right
        simp [w, h, Periods.step]
      · left
        simp [w, h, Periods.step]
  intro x hx y hy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  exact Relation.ReflTransGen.mono (fun _ _ h => h.2) _ _
    ((@Relation.ReflTransGen.stdSymm _ _ hs).symm _ _ (fromCentre a ha) |>.trans
      (fromCentre b hb))

end SigmaModel.ExpLocalTerms

