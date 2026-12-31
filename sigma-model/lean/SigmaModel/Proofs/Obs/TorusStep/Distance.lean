module

public import SigmaModel.Defs.Obs.Torus

/-!
# Shortest lifts for TorusSiteDist and ParentSpread (L1165-L1188, L1244-L1247)


-/

public section

namespace SigmaModel.ObsTorus

theorem euclNorm_eq_complex (x : Lattice) :
    euclNorm x = ‖(⟨(x 0 : ℝ), (x 1 : ℝ)⟩ : ℂ)‖ := by
  rw [Complex.norm_def, Complex.normSq_mk, euclNorm]
  congr 1
  ring

theorem euclNorm_add_le (x y : Lattice) :
    euclNorm (x + y) ≤ euclNorm x + euclNorm y := by
  rw [euclNorm_eq_complex, euclNorm_eq_complex, euclNorm_eq_complex]
  refine le_trans (le_of_eq (congrArg _ ?_)) (norm_add_le _ _)
  apply Complex.ext <;> simp

theorem euclNorm_neg (x : Lattice) : euclNorm (-x) = euclNorm x := by
  simp [euclNorm]

theorem euclNorm_nonneg (x : Lattice) : 0 ≤ euclNorm x := Real.sqrt_nonneg _

theorem dist_le {G : Type} [AddCommGroup G] (T : Periods G) {x y : G} {z : Lattice}
    (h : T.proj z = y - x) : T.dist x y ≤ euclNorm z :=
  ciInf_le (f := fun z : {z : Lattice // T.proj z = y - x} => euclNorm z)
    ⟨0, by rintro _ ⟨z, rfl⟩; exact euclNorm_nonneg _⟩ ⟨z, h⟩

private def normSq (z : Lattice) : ℕ := (z 0).natAbs ^ 2 + (z 1).natAbs ^ 2

private theorem euclNorm_eq_sqrt (z : Lattice) : euclNorm z = √(normSq z : ℝ) := by
  simp [euclNorm, normSq, Nat.cast_natAbs, Int.cast_abs, sq_abs]

theorem exists_shortest {G : Type} [AddCommGroup G] (T : Periods G) (x y : G) :
    ∃ z, T.proj z = y - x ∧ euclNorm z = T.dist x y := by
  classical
  let I := {z : Lattice // T.proj z = y - x}
  let _ : Nonempty I := ⟨⟨T.lift (y - x), T.proj_lift _⟩⟩
  have hex : ∃ m, ∃ z : I, normSq z = m :=
    ⟨normSq (T.lift (y - x)), ⟨T.lift (y - x), T.proj_lift _⟩, rfl⟩
  obtain ⟨z, hz⟩ := Nat.find_spec hex
  refine ⟨z, z.property, le_antisymm ?_ (dist_le T z.property)⟩
  change euclNorm z ≤ ⨅ w : I, euclNorm w
  apply le_ciInf
  intro w
  rw [euclNorm_eq_sqrt, euclNorm_eq_sqrt]
  have hw := Nat.find_min' hex ⟨w, rfl⟩
  rw [← hz] at hw
  exact Real.sqrt_le_sqrt (by exact_mod_cast hw)

theorem dist_sub_le {G : Type} [AddCommGroup G] (T : Periods G) (x y : Lattice) :
    T.dist (T.proj x) (T.proj y) ≤ euclNorm (x - y) := by
  have he : -(x - y) = y - x := neg_sub _ _
  rw [← euclNorm_neg (x - y), he]
  exact dist_le T (map_sub T.proj y x)

theorem euclNorm_mono {x y : Lattice} (h : ∀ i, |x i| ≤ |y i|) :
    euclNorm x ≤ euclNorm y := by
  unfold euclNorm
  apply Real.sqrt_le_sqrt
  have hs (i : Fin 2) : (x i : ℝ) ^ 2 ≤ (y i : ℝ) ^ 2 := by
    have hi : |(x i : ℝ)| ≤ |(y i : ℝ)| := by exact_mod_cast h i
    exact sq_le_sq.mpr hi
  exact add_le_add (hs 0) (hs 1)

theorem coord_abs_le (x : Lattice) (i : Fin 2) : |(x i : ℝ)| ≤ euclNorm x := by
  unfold euclNorm
  rw [Real.le_sqrt (abs_nonneg _) (by positivity), sq_abs]
  fin_cases i
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

end SigmaModel.ObsTorus
