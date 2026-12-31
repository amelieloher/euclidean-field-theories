module

public import KPZ.Defs.Mollifier
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# The disk problem: `u_R`, `𝔞(v)` and the exit radius `R_e`

Section 2.2 and (2.11)–(2.13).

Section 2.2: "For small `v`, with `w = vρ_d` not periodised, we set
`u_R = -min{∫_{B_1}(|∇f|² - w f²) : f - 1 ∈ H¹₀(B_1)}`, `𝔞(v) = u_ε`."

Mathlib has no Sobolev space `H¹₀`. The infimum is taken over `f = 1 + φ` with `φ` smooth and
compactly supported in the open unit disk; it equals the infimum over `1 + H¹₀(B_1)` because
`C_c^∞(B_1)` is dense in `H¹₀(B_1)` and the energy is continuous in `H¹` (`w` is bounded).
`H¹₀(B_1)` is represented by the closure of the jets `(φ, ∇φ)`, `φ ∈ C_c^∞(B_1)`, in
`L²(B_1) × L²(B_1; ℝ²)` (`DiskJet`, `smoothDiskJets`, `diskJetEnergy`). `Foundations.DiskInfimum`
states that the two infima agree and that one set of energies is bounded below exactly when the
other is. Existence and properties of the minimiser are part of Proposition 5.4.

The radius `R` enters only through `d = ε/R`, so `u_R` is `referenceCoupling η d v` with
`d = ε/R`, and `𝔞(v) = u_ε` is `cutoffCoupling η v = referenceCoupling η 1 v`.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ContDiff

namespace KPZ

/-- The energy `∫_{B_1} (|∇f|² - w f²)` of `f` in the open unit disk, `w = v ρ_d`.

Section 2.2, (2.11). -/
def diskEnergy (η : Mollifier) (d v : ℝ) (f : Plane → ℝ) : ℝ :=
  ∫ z in Metric.ball (0 : Plane) 1, (‖gradient f z‖ ^ 2 - pairPotential η d v z * f z ^ 2)

/-- `C_c^∞(B_1)`: smooth functions whose support is a compact subset of the open unit disk
(the support is closed in the plane, hence compact if it lies in the open disk, so
`tsupport φ ⊆ B_1` suffices). -/
def smoothDiskVariations : Set (Plane → ℝ) :=
  {φ | ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ Metric.ball 0 1}

/-- The reference coupling `u_R = -inf {∫_{B_1}(|∇f|² - w f²) : f - 1 ∈ C_c^∞(B_1)}` at cutoff
`d = ε/R`, with `w = v ρ_d` not periodised.

Section 2.2 and (2.11). The infimum is finite in the range of Proposition 5.4; where the set of
energies is unbounded below, Lean's `sInf` is `0`. -/
def referenceCoupling (η : Mollifier) (d v : ℝ) : ℝ :=
  -sInf ((fun φ => diskEnergy η d v (1 + φ)) '' smoothDiskVariations)

/-- The coupling at the cutoff radius, `𝔞(v) = u_ε` (`R = ε`, so `d = 1`).

Section 2.2, (2.11). By Proposition 5.4 it is finite and real analytic on
`[0, v₁]` with `v ≤ 𝔞(v) ≤ v + Cv²`. -/
def cutoffCoupling (η : Mollifier) (v : ℝ) : ℝ := referenceCoupling η 1 v

/-- The exit radius `R_e = ε exp{2π/𝔞(v) - 2π/u⋆}`.

Section 2.2, (2.13). -/
def exitRadius (η : Mollifier) (v uStar ε : ℝ) : ℝ :=
  ε * Real.exp (2 * Real.pi / cutoffCoupling η v - 2 * Real.pi / uStar)

/-- The cutoff in units of `R_e`, `ε/R_e = exp{2π/u⋆ - 2π/𝔞(v)}` (by (2.13)).

Section 2.3: "the cutoff `ε/R_e` is determined by `v` and `u⋆` through (2.13)". This is
the `d` of all statements made in units of `R_e` (Section 9, Section 9.1). -/
def exitCutoff (η : Mollifier) (v uStar : ℝ) : ℝ :=
  Real.exp (2 * Real.pi / uStar - 2 * Real.pi / cutoffCoupling η v)

/-- Lebesgue measure on the open unit disk. -/
def diskVolume : Measure Plane :=
  (volume : Measure Plane).restrict (Metric.ball 0 1)

/-- Pairs (value, gradient) in `L²(B_1) × L²(B_1; ℝ²)`; `H¹₀(B_1)` is the closure of the jets of
`C_c^∞(B_1)` in this space (`smoothDiskJets`). -/
abbrev DiskJet := Lp ℝ 2 diskVolume × Lp Plane 2 diskVolume

/-- The jets `(φ, ∇φ)` of the smooth variations `φ ∈ C_c^∞(B_1)`. -/
def smoothDiskJets : Set DiskJet :=
  {q | ∃ φ ∈ smoothDiskVariations,
    ((q.1 : Plane → ℝ) =ᵐ[diskVolume] φ) ∧
    ((q.2 : Plane → Plane) =ᵐ[diskVolume] gradient φ)}

/-- The energy `∫_{B_1} (|∇f|² - w f²)` of `f = 1 + φ` for the jet `q = (φ, ∇φ)`.
See Section 2.2 and (2.11). -/
def diskJetEnergy (η : Mollifier) (d v : ℝ) (q : DiskJet) : ℝ :=
  ∫ z, (‖q.2 z‖ ^ 2 - pairPotential η d v z * (1 + q.1 z) ^ 2) ∂diskVolume

end KPZ
