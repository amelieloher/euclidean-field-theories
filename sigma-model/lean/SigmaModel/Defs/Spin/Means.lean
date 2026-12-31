module

public import SigmaModel.Defs.Spin.Prediction

/-!
# Descendant means

p.spin.means (L3605–L3617), proof L3619–L3642, and the line comparison at
L7838–L7846. A line has a fixed coordinate and uses all offsets in the other
direction. All square and line offsets refer to the lifted ordinary cells.
-/

@[expose] public section

namespace SigmaModel

noncomputable section

/-- A full square or a full coordinate line in a square of side d. -/
def spinCellOffsets (d : ℕ) (line : Option (Fin 2 × Fin d)) : Finset (Fin 2 → Fin d) :=
  match line with
  | none => Finset.univ
  | some (μ, y) => Finset.univ.filter (fun a => a μ = y)

/-- Starting sites in a lifted ordinary cell whose terminal label is Y. -/
def spinDescendants (d : ℕ) (Y : Lattice) (line : Option (Fin 2 × Fin d)) :
    Finset Lattice :=
  (spinCellOffsets d line).image (fun (k : Fin 2 → Fin d) μ => (d : ℤ) * Y μ + k μ)

/-- The arithmetic mean over the selected sites. The callers use a positive side. -/
def spinCellMean {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ) (Y : Lattice) (line : Option (Fin 2 × Fin d)) (f : Lattice → E) : E :=
  let S := spinDescendants d Y line
  ((S.card : ℝ)⁻¹) • ∑ x ∈ S, f x

/-- X_Y for a spherical harmonic, defined on a depth-j history. -/
def spinMeanHarmonic {n : ℕ} (l k : ℕ) (d : ℕ) (Z : ℝ) (X : TorusChain)
    (Y : Lattice) (line : Option (Fin 2 × Fin d)) (q : Config (X.Grp k) n) : Tensor n l :=
  Z⁻¹ • spinCellMean d Y line (fun x => harmonic l (q ((X.per k).proj x)))

/-- X_Y for degree one in the ordinary spin coordinates. -/
def spinMeanVector {n : ℕ} (k d : ℕ) (Z : ℝ) (X : TorusChain) (Y : Lattice)
    (line : Option (Fin 2 × Fin d)) (q : Config (X.Grp k) n) : Amb n :=
  Z⁻¹ • spinCellMean d Y line (fun x => (q ((X.per k).proj x) : Amb n))

/-- The mean of the periodized prediction rows applied to the coarse spins,
P_Y^av q^j of L3605. -/
def spinMeanLinear {n : ℕ} (g : ℕ → StepGrid) (C : ℕ → Lattice → Lattice → ℝ)
    (k m d : ℕ) (X : TorusChain) (Y : Lattice) (line : Option (Fin 2 × Fin d))
    (q : Config (X.Grp (k + m)) n) : Amb n :=
  spinCellMean d Y line fun x =>
    ∑ y, (∑' z : {z : Lattice // (X.per (k + m)).proj z = y},
      predChain g C k m x z.1) • (q y : Amb n)

end

end SigmaModel
