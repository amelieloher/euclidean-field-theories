module

public import Phi44.Defs.P1.Critical
public import Phi44.Defs.P1b.Dynamics
public import Phi44.Defs.P1b.Gradient

/-!
# The critical dynamics and the mobility `η_∞` (paper, lines 199–201 and 270)

The shared objects of Theorems D, E and Proposition 1.3 built from the critical mass `λ_c(g)` (`Phi44.criticalMass`) and the
law `μ` of the critical field (`Phi44.criticalLaw`) of `Phi44.Defs.P1.Critical`.

* `IsCriticalLangevin g ξ φ P`: `φ` solves e.langevin (line 199) at the mass `λ_c(g)`, from the critical field independent of the
  white noise `ξ` (line 201), in the uniqueness class of Lemma 13.1.
* `criticalMobility g = η_∞(g)`: the mobility of `μ`, the infimum of line 270. One Lean object, shared by Theorems D and E and
  Proposition 1.3 (and by every later statement that mentions `η_∞`).

Why the infimum is the paper's `η_∞`. Theorem D introduces `η_∞` as the mobility of the scaling limit; the proofs define it by
`η_∞^{-1} = lim_{R→∞} α_R(0)` (Theorem 13.11, line 4887); and line 270 states, from the optimality of (e.BLthree), that it is
the infimum of `‖∂F‖²/‖∂ΠF‖²` over `F ∈ dom ∂` with `∂ΠF ≠ 0`. The infimum depends on `μ` alone and needs neither the dynamics nor a limit.
It is a literal `sInf` of a set of nonnegative reals: junk value `0` if the set is empty. Every statement that reads it asserts
`η_∞ > 0`, which forces the set to be nonempty. The identity with the dynamics is content of the theorems:
Theorem D (the scaling limit has mobility `η_∞`), Proposition 1.3 (`η(R) → η_∞`), the optimality in Theorem E, and the
intermediate statement `Phi44.MobilityEqLimit.Stmt`.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace Phi44

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `φ` is a solution of the Langevin dynamics e.langevin at the critical mass `λ_c(g)` (line 199), driven by the white noise
`ξ` on `[0,∞) × ℤ⁴`, whose initial field is the critical field independent of `ξ` (line 201), in the class of Lemma 13.1. -/
def IsCriticalLangevin (g : ℝ) (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field) (P : Measure Ω) : Prop :=
  IsLangevinSolution (criticalMass g) g (criticalLaw g) ξ φ P

/-- The mobility `η_∞(g)` of the critical field (Theorem D, line 209; line 270): `mobility (criticalLaw g)`. -/
def criticalMobility (g : ℝ) : ℝ :=
  mobility (criticalLaw g)

end Phi44
