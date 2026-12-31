module

public import SigmaModel.Defs.Spin.Auxiliary

/-!
# Placement of the auxiliary windows

x.s89.conditional and p.spin.div/ii (L3291–L3295, L3314, L3358–L3360).
The enlarged-radius statements use L5194–L5210.
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel

/-- The lifted input has the margin needed to compare scores in the boundary strip.
The output window fits after the radius multiplier is reduced as at L5196.
Inputs: the ordinary-grid index formula and centred lifts of the square torus. -/
def SpinAuxWindows.Stmt : Prop :=
  ∀ φ : ℝ → ℝ, IsBump φ →
  ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
  ∀ (a K : ℝ), 1 ≤ a → 0 < K → ∃ b₀ : ℝ, 1 < b₀ ∧
  ∀ (b b' : ℝ), b₀ ≤ b → b₀ ≤ b' → |b' - b| ≤ K →
    let g := ordinaryGrid φ L
    let r := spinRadius a b
    let X := spinAux L r
    ∀ o : Lattice,
      let O := g.index o
      let S := spinWindow o r
      let S' := spinWindow O (spinOutputRadius a b')
      let lift := SpinAuxiliary.inputLift (L := L) (r := r) g O
      (∀ Y : X.Grp 1, O + (X.per 1).lift Y ∈ S') ∧
      (∀ y ∈ S, lift ((X.per 0).proj (y - g.mat *ᵥ O)) = y) ∧
      (∀ y, lift y ∈ spinWindow o (6 * r)) ∧
      (∀ y ∈ S, ∀ z : Lattice, z ∉ Set.range lift →
        2 * r ≤ max (z 0 - y 0).natAbs (z 1 - y 1).natAbs) ∧
      ∀ {G : Type} [AddCommGroup G] (T : Periods G), T.Long (24 * (r : ℝ)) →
        Set.InjOn T.proj (spinWindow o (6 * r))

end SigmaModel
