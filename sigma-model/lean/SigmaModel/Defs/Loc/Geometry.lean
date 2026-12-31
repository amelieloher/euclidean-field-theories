module

public import SigmaModel.Defs.Obs.Class

/-!
# Section 8 geometry (L2727-L2731, L2819-L2852, L2878-L2884)

e.loc.margin, l.loc.fill, x.s89.regions. Margins at an actual divisor and exterior boundaries.
-/

@[expose] public section

namespace SigmaModel

/-- A fixed witness for the margin of L2729, for microscopic sides `t,w`. -/
def LocMarginAt (L N i j t w : ℕ) (B P : ℝ) : Prop :=
  i < j ∧ j ≤ N ∧ L ^ j ∣ t ∧ L ^ j ∣ w ∧ (B ^ P ≤ (L : ℝ) ^ (j - i))

/-- Margin of order `P` at level `i` (e.loc.margin, L2727-L2731). -/
def LocMargin (L N i t w : ℕ) (B P : ℝ) : Prop :=
  ∃ j, LocMarginAt L N i j t w B P

/-- The exterior graph boundary (L2820). Only the boundary values enter a filling. -/
def Periods.locBoundary {G : Type} [AddCommGroup G] (T : Periods G) (A : Finset G) : Set G :=
  {x | x ∉ A ∧ ∃ y ∈ A, T.Adj x y}

/-- Chords on all bonds that meet the region, including crossing bonds (L2824). -/
def Periods.IsShortFilling {G : Type} [AddCommGroup G] (T : Periods G) {n : ℕ}
    (A : Finset G) (u : ℝ) (q q' : Config G n) : Prop :=
  Set.EqOn q' q (A : Set G)ᶜ ∧
    ∀ e : EdgeOf G, e.1 ∈ A ∨ T.tip e ∈ A → ‖T.diff q' e‖ < u / 2

end SigmaModel

