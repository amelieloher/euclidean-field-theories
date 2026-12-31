module

public import SigmaModel.Defs.Step.Over

/-!
# The transferred term and its orbit

x.s67.smoothop and l.step.contract/short (L1799–L1804, L1824–L1869).
The cutoff and sampling domain are those of Exp.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace SigmaModel

section Moved

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  (X : StepOn 𝕜 n G G')

open Classical in
/-- The blocks of an old term with anchor `x` and support `Q`. -/
noncomputable def StepOn.placeOf (x : G) (Q : Finset G) : Finset G' :=
  insert (X.T.blockOf X.g X.T' x) (blocksOf X.g X.T X.T' Q)

/-- The output support of an old term with anchor `x` and support `Q` (L1471, L1804). -/
noncomputable def StepOn.regionOf (x : G) (Q : Finset G) : Finset G' :=
  wide X.g X.T' X.M 20 (X.placeOf x Q)

/-- **One old term after the observation**: `𝔼[1_S χ_att χ_E f(q(Z))]` without marks, for the term
`f` with anchor `x`, support `Q` and graph `E`, over the noises in `S` (L1800-L1803). -/
noncomputable def StepOn.moved (x : G) (Q : Finset G) (E : Finset (EdgeOf G)) (f : Config G n → 𝕜)
    (S : Set (X.free (X.regionOf x Q) ∅ × Fin n → ℝ)) (V : Config G' n) : 𝕜 :=
  ∫ Z in S, (let s : StepState n G G' := ⟨X.regionOf x Q, ∅, V,
      X.sample (X.regionOf x Q) ∅ V (fun y => X.parent V y) Z⟩
    ((X.att s (X.placeOf x Q) * X.graphMask s E : ℝ) : 𝕜) * f s.q) ∂X.noise n (X.regionOf x Q) ∅

/-- The event `𝒜` (L1829): `|Z_y|² ≤ p²/K` at all sites of a region. There all chords are short
and all cutoffs are one (l.exp.prediction). -/
def StepOn.calm (B : Finset G') (K : ℝ) : Set (X.free B ∅ × Fin n → ℝ) :=
  {Z | ∀ y, ∑ i, Z (y, i) ^ 2 ≤ X.p ^ 2 / K}

end Moved

/-- A square symmetry about the site `x`. -/
def turnAt (γ : Bool × Bool × Bool) (x y : Lattice) : Lattice := x + symMap γ (y - x)

/-- A square symmetry about the site `x`, on bonds. -/
def turnEdgeAt (γ : Bool × Bool × Bool) (x : Lattice) (e : EdgeOf Lattice) : EdgeOf Lattice :=
  (x + (symEdge γ (e.1 - x, e.2)).1, (symEdge γ (e.1 - x, e.2)).2)

/-- The sum over the square orbit before taking the norm (L1804, L1864). -/
noncomputable def StepOn.movedOrbit {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
    (X : StepOn 𝕜 n Lattice Lattice) (x : Lattice) (Q : Finset Lattice)
    (E : Finset (EdgeOf Lattice)) (f : Config Lattice n → 𝕜) : Config Lattice n → 𝕜 :=
  fun V => ∑ γ ∈ X.sym, X.moved x (Q.image (turnAt γ x)) (E.image (turnEdgeAt γ x))
    (fun q => f fun y => q (turnAt γ x y)) Set.univ V

end SigmaModel
