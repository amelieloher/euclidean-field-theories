module

public import SigmaModel.Statements.Obs.Trace
public import SigmaModel.Statements.Obs.Scalar

/-!
# Common-ancestor rows

u.s89.zero-mass (L3385–L3388, L3740–L3743, proof L891–L897). The corrected statement makes the
zero-mass contraction available through `TraceRows`. Here it is iterated for
rows whose lifted centres have already coalesced.
-/

@[expose] public section

namespace SigmaModel

/-- u.s89.zero-mass, L3740–L3743. Inputs: `TraceRows` and `Prediction`.
The latter supplies absolute convergence and preservation of mass one.
Both the hypothesis of a common ancestor and the weighted estimate are on the plane. -/
def SpinCommonRows.Stmt : Prop :=
  ∀ (φ : ℝ → ℝ), IsBump φ → ∀ (A : ℕ → ℝ) (F : FormClass),
    ∃ (c K : ℝ) (L₀ : ℕ), 0 < c ∧ 0 < K ∧
    ∀ (L : ℕ), L₀ ≤ L → K < L →
    let g := fun _ => ordinaryGrid φ L
    ∀ (κ : ℕ → Lattice → ℝ) (C : ℕ → Lattice → Lattice → ℝ),
      (∀ i, (g i).IsRegular A ∧ IsForm F (κ i)) → IsFreeTower g κ C →
      ∀ (k j i : ℕ) (x y : Lattice), j ≤ i →
      ancestor g k x j = ancestor g k y j →
      let p := fun z => predChain g C k i x z - predChain g C k i y z
      HasSum p 0 ∧ StarLe c (ancestor g k x i) p (K * (K / L) ^ (i - j))

end SigmaModel
