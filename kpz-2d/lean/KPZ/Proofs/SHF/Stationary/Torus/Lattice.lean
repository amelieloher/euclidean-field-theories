module

public import KPZ.Defs.Plane
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Linear isometries mapping `ℤ²` into itself preserve every lattice `lℤ²`

For P4.1(vii) (`paper-shf/sections/04-stationary.tex:50`): the isometries of the statement are
the linear isometries `A` with `A(ℤ²) ⊆ ℤ²`. Then `A⁻¹(ℤ²) ⊆ ℤ²` as well (the coordinates of
`A⁻¹u` are `⟨u, A e_i⟩`), so `A` maps `lℤ²` onto itself for every `l`
(`lattice_iff_linear`), the hypothesis of `Foundations.torusIsometry`, `flowTransform` and
`stationaryInvariance`.
-/

open scoped ENNReal RealInnerProductSpace

namespace KPZ.SHF.TorusProof

theorem mem_lattice_one {x : Plane} :
    x ∈ lattice 1 ↔ ∃ m : Fin 2 → ℤ, x = WithLp.toLp 2 (fun i => (m i : ℝ)) := by
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨m, by simp⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m, by simp⟩

theorem mem_lattice_iff {l : ℝ≥0∞} {x : Plane} :
    x ∈ lattice l ↔ ∃ u ∈ lattice 1, x = l.toReal • u := by
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨_, mem_lattice_one.2 ⟨m, rfl⟩, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨m, rfl⟩ := mem_lattice_one.1 hu
    exact ⟨m, rfl⟩

theorem single_mem_lattice_one (i : Fin 2) : EuclideanSpace.single i (1 : ℝ) ∈ lattice 1 := by
  refine mem_lattice_one.2 ⟨Pi.single i 1, ?_⟩
  ext j
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

/-- The inverse of a linear isometry mapping `ℤ²` into itself maps `ℤ²` into itself. -/
theorem symm_mem_lattice_one (A : Plane ≃ₗᵢ[ℝ] Plane) (hA : ∀ x ∈ lattice 1, A x ∈ lattice 1)
    {u : Plane} (hu : u ∈ lattice 1) : A.symm u ∈ lattice 1 := by
  obtain ⟨m, rfl⟩ := mem_lattice_one.1 hu
  have hcoord (i : Fin 2) : ∃ n : ℤ, (A.symm (WithLp.toLp 2 fun i => (m i : ℝ))) i = n := by
    obtain ⟨m', hm'⟩ := mem_lattice_one.1 (hA _ (single_mem_lattice_one i))
    refine ⟨∑ j, m j * m' j, ?_⟩
    have h1 : (A.symm (WithLp.toLp 2 fun i => (m i : ℝ))) i =
        ⟪A.symm (WithLp.toLp 2 fun i => (m i : ℝ)), EuclideanSpace.single i (1 : ℝ)⟫ := by
      simp [EuclideanSpace.inner_single_right]
    rw [h1, ← A.inner_map_map, A.apply_symm_apply, hm']
    simp [PiLp.inner_apply, mul_comm]
  choose n hn using hcoord
  exact mem_lattice_one.2 ⟨n, by ext i; simp [hn i]⟩

/-- **A linear isometry mapping `ℤ²` into itself preserves `lℤ²`**, in the form of the
hypotheses of `Foundations.torusIsometry`. -/
public theorem lattice_iff_linear (A : Plane ≃ₗᵢ[ℝ] Plane)
    (hA : ∀ x ∈ lattice 1, A x ∈ lattice 1) (l : ℝ≥0∞) (x y : Plane) :
    x - y ∈ lattice l ↔ A.toAffineIsometryEquiv x - A.toAffineIsometryEquiv y ∈ lattice l := by
  simp only [LinearIsometryEquiv.coe_toAffineIsometryEquiv, ← map_sub]
  constructor
  · intro hw
    obtain ⟨u, hu, hw⟩ := mem_lattice_iff.1 hw
    exact mem_lattice_iff.2 ⟨A u, hA u hu, by rw [hw, map_smul]⟩
  · intro hw
    obtain ⟨u, hu, hw⟩ := mem_lattice_iff.1 hw
    refine mem_lattice_iff.2 ⟨A.symm u, symm_mem_lattice_one A hA hu, ?_⟩
    rw [← map_smul, ← hw, A.symm_apply_apply]

end KPZ.SHF.TorusProof
