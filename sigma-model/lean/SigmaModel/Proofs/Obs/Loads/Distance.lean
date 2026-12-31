module

public import SigmaModel.Defs.Obs.Class

/-!
# Lattice and torus distances for loads (L1047, L1053–L1057)

The graph distance has a shortest displacement in the plane. The lattice norm
estimates also compare shortest lifts with the Euclidean period threshold.
-/

public section

namespace SigmaModel.ObsLoads

theorem stepNorm_zero : stepNorm (0 : Lattice) = 0 := by
  simp [stepNorm]

theorem stepNorm_neg (x : Lattice) : stepNorm (-x) = stepNorm x := by
  simp [stepNorm]

theorem stepNorm_add_le (x y : Lattice) : stepNorm (x + y) ≤ stepNorm x + stepNorm y := by
  simp only [stepNorm, Pi.add_apply]
  have h₀ := Int.natAbs_add_le (x 0) (y 0)
  have h₁ := Int.natAbs_add_le (x 1) (y 1)
  omega

theorem stepNorm_unit (μ : Fin 2) : stepNorm (unitStep μ) = 1 := by
  fin_cases μ <;> simp [unitStep, stepNorm]

theorem euclNorm_eq_complex (x : Lattice) :
    euclNorm x = ‖(⟨(x 0 : ℝ), (x 1 : ℝ)⟩ : ℂ)‖ := by
  rw [Complex.norm_def, Complex.normSq_mk, euclNorm]
  congr 1
  ring

theorem euclNorm_add_le (x y : Lattice) : euclNorm (x + y) ≤ euclNorm x + euclNorm y := by
  rw [euclNorm_eq_complex, euclNorm_eq_complex, euclNorm_eq_complex]
  refine (le_of_eq (congrArg _ ?_)).trans (norm_add_le _ _)
  apply Complex.ext <;> simp

theorem euclNorm_neg (x : Lattice) : euclNorm (-x) = euclNorm x := by
  simp [euclNorm]

theorem euclNorm_le_stepNorm (x : Lattice) : euclNorm x ≤ (stepNorm x : ℝ) := by
  unfold euclNorm
  rw [Real.sqrt_le_iff]
  refine ⟨Nat.cast_nonneg _, ?_⟩
  simp only [stepNorm, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]
  rw [← sq_abs (x 0 : ℝ), ← sq_abs (x 1 : ℝ)]
  nlinarith [mul_nonneg (abs_nonneg (x 0 : ℝ)) (abs_nonneg (x 1 : ℝ))]

variable {G : Type} [AddCommGroup G] (T : Periods G)

theorem graphDist_witness (x y : G) :
    ∃ z, T.proj z = y - x ∧ stepNorm z = T.graphDist x y :=
  Nat.sInf_mem (s := {m | ∃ z, T.proj z = y - x ∧ stepNorm z = m})
    ⟨_, T.lift (y - x), T.proj_lift _, rfl⟩

theorem graphDist_le {x y : G} {z : Lattice} (h : T.proj z = y - x) :
    T.graphDist x y ≤ stepNorm z :=
  Nat.sInf_le ⟨z, h, rfl⟩

theorem graphDist_self (x : G) : T.graphDist x x = 0 := by
  exact Nat.eq_zero_of_le_zero (stepNorm_zero ▸ graphDist_le T (z := 0) (by simp))

theorem graphDist_symm (x y : G) : T.graphDist x y = T.graphDist y x := by
  have h (a b : G) : T.graphDist a b ≤ T.graphDist b a := by
    obtain ⟨z, hz, hn⟩ := graphDist_witness T b a
    rw [← hn, ← stepNorm_neg z]
    exact graphDist_le T (by rw [map_neg, hz, neg_sub])
  exact le_antisymm (h x y) (h y x)

theorem graphDist_triangle (x y z : G) :
    T.graphDist x z ≤ T.graphDist x y + T.graphDist y z := by
  obtain ⟨a, ha, hna⟩ := graphDist_witness T x y
  obtain ⟨b, hb, hnb⟩ := graphDist_witness T y z
  rw [← hna, ← hnb]
  refine (graphDist_le T (z := a + b) ?_).trans (stepNorm_add_le _ _)
  rw [map_add, ha, hb]
  abel

theorem graphDist_along {c : ℕ → G} {d : ℕ}
    (hc : ∀ i, T.graphDist (c i) (c (i + 1)) ≤ d) (i k : ℕ) :
    T.graphDist (c i) (c (i + k)) ≤ d * k := by
  induction k with
  | zero => simp [graphDist_self]
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_succ]
    exact (graphDist_triangle T _ _ _).trans (Nat.add_le_add ih (hc _))

theorem graphDist_along_le {c : ℕ → G} {d i j : ℕ}
    (hc : ∀ i, T.graphDist (c i) (c (i + 1)) ≤ d) (hij : i ≤ j) :
    T.graphDist (c i) (c j) ≤ d * (j - i) := by
  simpa only [Nat.add_sub_of_le hij] using graphDist_along T hc i (j - i)

end SigmaModel.ObsLoads
