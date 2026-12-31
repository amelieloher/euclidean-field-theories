module

public import SigmaModel.Defs.Spin.Window
public import SigmaModel.Proofs.Obs.TorusStep.Distance

/-!
# Chords between two lifted window sites

L3332 and L3443. The coordinate path stays inside the rectangular window.
The interval and coordinate path proof follows the local development
in SigmaModel/Proofs/Spin/Linear/Window.lean.
-/

public section

namespace SigmaModel.SpinContraction

private theorem interval_chord {E : Type} [NormedAddCommGroup E]
    (f : ℤ → E) {a z : ℤ} {D : ℝ}
    (edge : ∀ k : ℤ, a ≤ k → k + 1 ≤ z → ‖f (k + 1) - f k‖ ≤ D)
    {x y : ℤ} (hx : x ∈ Set.Icc a z) (hy : y ∈ Set.Icc a z) :
    ‖f y - f x‖ ≤ D * |(y : ℝ) - x| := by
  have forward (u : ℤ) (hu : a ≤ u) (v : ℤ) (huv : u ≤ v) :
      v ≤ z → ‖f v - f u‖ ≤ D * ((v : ℝ) - u) := by
    induction v, huv using Int.leInduction with
    | base => simp
    | succ k hk ih =>
      intro hkz
      calc
        _ ≤ ‖f (k + 1) - f k‖ + ‖f k - f u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ D + D * ((k : ℝ) - u) := add_le_add (edge k (hu.trans hk) hkz) (ih (by omega))
        _ = _ := by push_cast; ring
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    exact forward x hx.1 y h hy.2
  · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h)), neg_sub]
    exact forward y hy.1 x h hx.2

private theorem window_coord {o : Lattice} {r : ℕ} {x : Lattice} (hx : x ∈ spinWindow o r)
    (i : Fin 2) : x i ∈ Set.Icc (o i - (r : ℤ)) (o i + r) := by
  simp only [spinWindow, Fintype.mem_piFinset, Finset.mem_Icc] at hx
  exact hx i

private theorem update_chord {E : Type} [NormedAddCommGroup E]
    {o : Lattice} {r : ℕ} (f : Lattice → E) {D : ℝ}
    (edge : ∀ x i, x ∈ spinWindow o r → x + unitStep i ∈ spinWindow o r →
      ‖f (x + unitStep i) - f x‖ ≤ D)
    {x y : Lattice} (hx : x ∈ spinWindow o r) (hy : y ∈ spinWindow o r) (i : Fin 2) :
    ‖f (Function.update x i (y i)) - f x‖ ≤ D * |(y i : ℝ) - x i| := by
  have hm (k : ℤ) (hk : k ∈ Set.Icc (o i - (r : ℤ)) (o i + r)) :
      Function.update x i k ∈ spinWindow o r := by
    simp only [spinWindow, Fintype.mem_piFinset, Finset.mem_Icc]
    intro j
    by_cases hj : j = i
    · subst j
      simpa only [Function.update_self, Set.mem_Icc] using hk
    · simpa only [Function.update_of_ne hj, Set.mem_Icc] using window_coord hx j
  have step (k : ℤ) : Function.update x i (k + 1) = Function.update x i k + unitStep i := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [unitStep]
    · simp [unitStep, hj]
  have he (k : ℤ) (ha : o i - (r : ℤ) ≤ k) (hz : k + 1 ≤ o i + r) :
      ‖f (Function.update x i (k + 1)) - f (Function.update x i k)‖ ≤ D := by
    rw [step]
    exact edge _ i (hm k ⟨ha, by omega⟩) (step k ▸ hm (k + 1) ⟨by omega, hz⟩)
  simpa only [Function.update_eq_self] using
    interval_chord (fun k => f (Function.update x i k)) he (window_coord hx i) (window_coord hy i)

/-- The nearest-neighbour good condition bounds every chord in the lifted window. -/
theorem window_chord_pair {o : Lattice} {r n : ℕ} {b : ℝ}
    (q : Config (spinWindow o r) n) (hq : spinGood b 3 q)
    (x y : spinWindow o r) :
    ‖(q y : Amb n) - q x‖ ≤ 6 * spinNoise b * Real.log b ^ 2 * euclNorm (y.1 - x.1) := by
  classical
  let S := spinWindow o r
  let f (z : Lattice) : Amb n := if hz : z ∈ S then q ⟨z, hz⟩ else q x
  have hf (z : S) : f z = q z := dite_eq_left z.property
  let D := 3 * spinNoise b * Real.log b ^ 2
  have hD : 0 ≤ D := by dsimp [D, spinNoise]; positivity
  have edge (z : Lattice) (i : Fin 2) (hz : z ∈ S) (hy : z + unitStep i ∈ S) :
      ‖f (z + unitStep i) - f z‖ ≤ D := by
    rw [show f z = q ⟨z, hz⟩ from dite_eq_left hz,
      show f (z + unitStep i) = q ⟨_, hy⟩ from dite_eq_left hy]
    exact hq (⟨z, hz⟩, ⟨_, hy⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, rfl⟩)
  let z := Function.update x.1 0 (y.1 0)
  have hz : z ∈ S := by
    dsimp only [S]
    simp only [spinWindow, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    fin_cases i
    · simpa [z, Set.mem_Icc] using window_coord y.property 0
    · simpa [z, Set.mem_Icc] using window_coord x.property 1
  have hzy : Function.update z 1 (y.1 1) = y.1 := by
    funext i
    fin_cases i <;> simp [z]
  have c₀ := update_chord f edge x.property y.property 0
  have c₁ := update_chord f edge hz y.property 1
  rw [hzy] at c₁
  have hc (i : Fin 2) : |(y.1 i : ℝ) - x.1 i| ≤ euclNorm (y.1 - x.1) := by
    simpa only [Pi.sub_apply, Int.cast_sub] using ObsTorus.coord_abs_le (y.1 - x.1) i
  rw [← hf y, ← hf x]
  calc
    _ ≤ ‖f y - f z‖ + ‖f z - f x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ D * |(y.1 1 : ℝ) - x.1 1| + D * |(y.1 0 : ℝ) - x.1 0| := by
      exact add_le_add (show ‖f y - f z‖ ≤ D * |(y.1 1 : ℝ) - x.1 1| from by
        simpa only [z, Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)] using c₁) c₀
    _ ≤ D * euclNorm (y.1 - x.1) + D * euclNorm (y.1 - x.1) :=
      add_le_add (mul_le_mul_of_nonneg_left (hc 1) hD)
        (mul_le_mul_of_nonneg_left (hc 0) hD)
    _ = _ := by dsimp [D]; ring

end SigmaModel.SpinContraction
