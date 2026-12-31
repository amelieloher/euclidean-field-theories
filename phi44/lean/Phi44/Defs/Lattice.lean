module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Defs

/-!
# Carriers shared by all definitions

Every definitions and statements architect uses these names. Nothing else may define a lattice or a torus type.
`Site` is ℤ⁴ (paper: `\Z^4`), `Field` a real field on it (a spin configuration). `TorusSite N` is the discrete torus of side `N`
(paper: the tori `Λ_m` of side `L/ℓ_m`, line 590), `TorusField N` a real field on it. Measurable structure: the product σ-algebra
of Mathlib (`MeasurableSpace.pi`), which is the σ-algebra of the paper's Gibbs measures; on `TorusField N` the measure `volume` is
Lebesgue measure on `ℝ^(N⁴)`.
-/

@[expose] public section

namespace Phi44

/-- The lattice `ℤ⁴`. -/
abbrev Site := Fin 4 → ℤ

/-- A real field (spin configuration) on `ℤ⁴`. -/
abbrev Field := Site → ℝ

/-- For `N > 0`, the sites of the discrete torus of side `N`, `(ℤ/Nℤ)⁴`. -/
abbrev TorusSite (N : ℕ) := Fin 4 → ZMod N

/-- For `N > 0`, a real field on the discrete torus of side `N`. -/
abbrev TorusField (N : ℕ) := TorusSite N → ℝ

end Phi44
