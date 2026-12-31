module

public import SigmaModel.Defs.Obs.Class

/-! Plane offsets and single-site changes for the kinetic and polynomial terms at L2890. -/

public section

namespace SigmaModel.LocSiteSums

open scoped Matrix

variable {G : Type} [AddCommGroup G] (T : Periods G)

theorem toLattice_toPlane (z : Lattice) : toLattice (toPlane z) = z := by
  funext i
  fin_cases i <;> rfl

theorem toLattice_add (v w : Site 0 0) :
    toLattice (v + w) = toLattice v + toLattice w := by
  funext i
  fin_cases i <;> rfl

theorem toLattice_step (i : Fin 2) : toLattice (step 0 0 i) = unitStep i := by
  fin_cases i <;> ext k <;> fin_cases k <;> rfl

theorem planeTip_proj (e : Bond 0) :
    T.proj (toLattice e.tip) = T.proj (toLattice e.1) + T.step e.2 := by
  rw [Bond.tip, toLattice_add, map_add, toLattice_step, Periods.step]

theorem extend_at_offset {n : ℕ} (q : Config G n) (o : G) (v : Site 0 0) :
    T.extend q (toPlane (T.lift o) + v) = q (o + T.proj (toLattice v)) := by
  rw [Periods.extend, toLattice_add, toLattice_toPlane, map_add, T.proj_lift]

theorem chord_le_two {n : ℕ} (q : Config G n) (e : EdgeOf G) : ‖T.diff q e‖ ≤ 2 :=
  (norm_sub_le _ _).trans (by norm_num)

theorem plane_chord_le_two {n : ℕ} (q : Config (Site 0 0) n) (e : Bond 0) :
    ‖bondDiff q e‖ ≤ 2 :=
  (norm_sub_le _ _).trans (by norm_num)

theorem bondDiff_eq_of_ne {n : ℕ} {x : G} {q q' : Config G n}
    (hq : Set.EqOn q q' ({x} : Set G)ᶜ) (e : Bond 0)
    (h₁ : T.proj (toLattice e.1) ≠ x) (h₂ : T.proj (toLattice e.tip) ≠ x) :
    bondDiff (T.extend q) e = bondDiff (T.extend q') e := by
  unfold bondDiff Periods.extend
  rw [hq (by simpa using h₂), hq (by simpa using h₁)]

theorem abs_sum_sub_le {I : Type*} (s : Finset I) (f g : I → ℝ) :
    |(∑ i ∈ s, f i) - (∑ i ∈ s, g i)| ≤ ∑ i ∈ s, |f i - g i| := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

open Classical in
theorem sum_shift_indicator [Fintype G] (x d : G) (a : ℝ) :
    (∑ o : G, if o + d = x then a else 0) = a := by
  classical
  rw [Finset.sum_eq_single (x - d)]
  · simp
  · intro y _ hy
    exact ite_eq_right (fun h => hy (eq_sub_of_add_eq h))
  · simp

end SigmaModel.LocSiteSums
