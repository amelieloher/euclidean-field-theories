module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Defs

/-!
# Carriers shared by all definitions

Every architect uses these names. Nothing else may define a lattice or a torus type.
`Site` is `ℤ³` (paper: `\Z^3`, line 145), `Field` a real field on it: a spin configuration, or a source `h` (line 194). `TorusSite N` is the discrete torus of side
`N` (paper: `\T_n`, line 761), `TorusField N` a real field on it. Measurable structure: the product σ-algebra of Mathlib (`MeasurableSpace.pi`); on `TorusField N`
the measure `volume` is Lebesgue measure on `ℝ^(N³)`. Laws on a finite set of sites `Λ : Finset Site` are laws on `Λ → ℝ`; general finite ferromagnets (line 744)
live on an arbitrary `Fintype`.
-/

@[expose] public section

namespace Phi44Eps

/-- The lattice `ℤ³`. -/
abbrev Site := Fin 3 → ℤ

/-- A real field (spin configuration or source) on `ℤ³`. -/
abbrev Field := Site → ℝ

/-- For `N > 0`, the sites of the discrete torus of side `N`, `(ℤ/Nℤ)³`. -/
abbrev TorusSite (N : ℕ) := Fin 3 → ZMod N

/-- For `N > 0`, a real field on the discrete torus of side `N`. -/
abbrev TorusField (N : ℕ) := TorusSite N → ℝ

end Phi44Eps
