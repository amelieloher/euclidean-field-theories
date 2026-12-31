module

public import Mathlib.LinearAlgebra.Determinant
public import SigmaModel.Defs.FormCalc.Box

/-!
# x.s1415.speeds, x.s1415.boxlaw: the score of a rotation

(Paper, L5412–L5425, L5729–L5742.) The divergence of the field `∑_x f_x A q_x` in a finite system
with a pair potential is a sum over the bonds of the increments of `f`.
`IsScoreData` lists the hypotheses of the score lemma, in the form (S) with site speeds and with a
weight `J = e^{-K}` on the spins of a set `P`. The laws are `expLaw` of the potential, so the
weighted integral is not normalised.
-/

@[expose] public section

open scoped ContDiff

namespace SigmaModel.FormCalc

variable {ι : Type*} [Fintype ι] {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- `S_A(f) = -β ∑_{x∼z} (f_x - f_z) (A q_x)·q_z`, every bond counted once. The second sum is over
the bonds to the exterior, where `f` is zero (L5733). -/
noncomputable def rotScore (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n) (f : ι → 𝕜)
    (A : Matrix (Fin n) (Fin n) ℝ) (u : ι → Amb n) : 𝕜 :=
  -((β : 𝕜) * ((∑ x, ∑ y, (c x y : 𝕜) * (f x - f y) *
      ((inner ℝ (Matrix.toEuclideanLin A (u x)) (u y) : ℝ) : 𝕜)) / 2 +
    ∑ x, f x * ((inner ℝ (Matrix.toEuclideanLin A (u x)) (g x) : ℝ) : 𝕜)))

/-- The hypotheses of the score lemma. `c` are bond numbers, `g` the exterior field, `K` the energy
of the weight on `P`, `f` the profile, `s` the speeds. The profile vanishes at the sites with an
exterior neighbour and is constant on `P`. -/
structure IsScoreData (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n) (K : (ι → Amb n) → ℝ) (P : Set ι)
    (f : ι → ℝ) (s : ι → ℝ) : Prop where
  beta_pos : 0 < β
  bond_symm : ∀ x y, c x y = c y x
  bond_nonneg : ∀ x y, 0 ≤ c x y
  weight_smooth : ContDiff ℝ ∞ K
  weight_local : ∀ u v, Set.EqOn u v P → K u = K v
  weight_rot : ∀ r : Amb n ≃ₗᵢ[ℝ] Amb n,
    LinearMap.det (r.toLinearEquiv : Amb n →ₗ[ℝ] Amb n) = 1 → ∀ u, K (fun x => r (u x)) = K u
  profile_boundary : ∀ x, g x ≠ 0 → f x = 0
  profile_const : ∀ x ∈ P, ∀ y ∈ P, f x = f y
  speed_pos : ∀ x, 0 < s x

/-- The law of `IsScoreData`: `e^{-V} J` times product area, with `J = e^{-K}`. -/
noncomputable def scoreLaw (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n) (K : (ι → Amb n) → ℝ) :
    MeasureTheory.Measure (Config ι n) :=
  expLaw fun u => pairPotential β c g u + K u

end SigmaModel.FormCalc
