module

public import SigmaModel.Defs.Loc.Pressure
public import SigmaModel.Defs.Obs.Free
public import SigmaModel.Statements.Bg.Gauss2.PinnedGaussian
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! e.loc.det and e.loc.det/bounded (L3134-L3150, L3164-L3168, L3174-L3179). -/

@[expose] public section

open MeasureTheory

namespace SigmaModel

/-- Normalized logarithmic integral of the symbol on the Brillouin zone (L3134). -/
noncomputable def locAverageLog (κ : Lattice → ℝ) : ℝ :=
  (∫ p in Set.Icc (fun _ : Fin 2 => -Real.pi) (fun _ => Real.pi),
    Real.log (formSymbol κ p)) / (2 * Real.pi) ^ 2

/-- The reduced log determinant on the rectangular torus on the Fourier side (L3149). -/
noncomputable def locReducedLog (κ : Lattice → ℝ) (t w : ℕ) [NeZero t] [NeZero w] : ℝ :=
  ∑ p ∈ (Finset.univ : Finset (Site t w)).erase 0,
    Real.log (formSymbol κ (Bg.torusMomentum p))

/-- The principal minor after pinning site zero (L3164, L3174). -/
noncomputable def locPinnedMatrix (κ : Lattice → ℝ) (t w : ℕ) [NeZero t] [NeZero w] :
    Matrix {x : Site t w // x ≠ 0} {x : Site t w // x ≠ 0} ℝ :=
  let T := Periods.square t w
  Bg.pinnedMatrix (foldKernel T.lift T.proj (convKer κ)) 0

end SigmaModel
