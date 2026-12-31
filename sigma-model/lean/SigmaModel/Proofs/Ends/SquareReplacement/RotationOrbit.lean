module

public import SigmaModel.Proofs.Bg.Forms.HaarAverage.Orbit

/-! Realizing an endpoint spin with a rotation (P2:L1750). -/

public section

open Matrix SigmaModel.Bg.HaarAverage
open scoped InnerProductSpace

namespace SigmaModel.CompactSquareReplacement

/-- The rotation group is transitive on the sphere in dimension at least two.
This uses the construction in this repository's `Proofs/Bg/Forms/HaarAverage/Orbit.lean`. -/
theorem exists_rotation_of_spins {n : ℕ} (hn : 2 ≤ n) (a b : Sph n) :
    ∃ g : Rotation n, rotate g a = b := by
  obtain ⟨S, -, hS⟩ := Bg.ShortestRotationCoupling.proof n hn
  obtain ⟨hnorm, hdet, hab, -, -⟩ := hS a b
  let A := S (a, b)
  have hinner := (LinearMap.norm_map_iff_inner_map_map (Matrix.toEuclideanLin A)).1 hnorm
  have horth : Aᵀ * A = 1 := by
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_one,
      ← Matrix.conjTranspose_eq_transpose_of_trivial A,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    ext1 x
    apply ext_inner_left ℝ
    intro y
    simpa only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.adjoint_inner_right] using
      (hinner y x)
  exact ⟨⟨A, Matrix.mem_specialOrthogonalGroup_iff.2
    ⟨(Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).2 horth, hdet⟩⟩, Subtype.ext hab⟩

end SigmaModel.CompactSquareReplacement
