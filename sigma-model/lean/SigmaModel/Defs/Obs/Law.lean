module

public import SigmaModel.Defs.Obs.Torus

/-!
# One observation of the spins on an abstract grid (paper, L762-L772, L6644-L6656)

The formulas are those of `Defs/Observations.lean` with the weights of a `StepGrid` in place of
`obsWeight` and any torus in place of the square one. `OrdinaryStep` in `Statements/Obs/Law.lean`
says that they agree with `obsStep` for the ordinary grid. `blockKernel` is the density of one
output in ambient coordinates.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel

variable {n : ℕ}

namespace StepGrid

variable (g : StepGrid)

/-- The mean `m_Y = (Qq)_Y` of the spins of one block, given as a function of the offset. -/
noncomputable def mean (s : Lattice → Amb n) : Amb n := ∑ k ∈ g.block, g.weight k • s k

/-- The density of the output `v` of one block with spins `s`, averaged over the mark and the
sampled site (L764-L771). It is defined for ambient arguments, so that smoothness has a meaning. -/
noncomputable def blockKernel (b : ℝ) (s : Lattice → Amb n) (v : Amb n) : ℝ :=
  let out := fun u : Amb n => Real.exp (-b * ‖v - u‖ ^ 2 / 2) /
    ∫ v' : Sph n, Real.exp (-b * ‖(v' : Amb n) - u‖ ^ 2 / 2) ∂sphUnif n
  selector ‖g.mean s‖ * out (‖g.mean s‖⁻¹ • g.mean s) +
    (1 - selector ‖g.mean s‖) * ∑ k ∈ g.block, g.weight k * out (s k)

/-- One observation at strength `b`, from densities on the torus `T` to densities on the torus `T'`
of its blocks. The input may be complex (L6973). -/
noncomputable def observe {𝕜 : Type*} [RCLike 𝕜] {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    [Fintype G] [Fintype G'] (T : Periods G) (T' : Periods G') (b : ℝ) (f : Config G n → 𝕜)
    (V : Config G' n) : 𝕜 :=
  ∫ q, f q * ((∏ Y, g.blockKernel b (fun k => (q (T.siteOf g T' Y k) : Amb n)) (V Y) : ℝ) : 𝕜)
    ∂productUnif G n

/-- `u` is a direction which the observation of the block may choose (L764-L769): the direction of
the mean when the selector is positive, or a spin with positive weight when the selector is below
one. -/
def IsDirection (s : Lattice → Amb n) (u : Amb n) : Prop :=
  (1 / 2 < ‖g.mean s‖ ∧ u = ‖g.mean s‖⁻¹ • g.mean s) ∨
    (‖g.mean s‖ < 3 / 4 ∧ ∃ k ∈ g.block, 0 < g.weight k ∧ u = s k)

end StepGrid

end SigmaModel
