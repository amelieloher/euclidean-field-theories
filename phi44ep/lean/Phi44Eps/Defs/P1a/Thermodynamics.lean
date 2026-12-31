module

public import Phi44Eps.Defs.P1a.Critical
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Pressure, magnetisation and the critical exponents

Paper `paper/phi44eps.tex`, lines 324–349 (Theorem E), 4630–4637 (e.magn.pressure).

* `pressure ε g lam D h`: the limit over the boxes `[-n,n]³` of `|Q|⁻¹ log ∫ exp(-H(φ) - ½⟨φ,Dφ⟩ + h∑φ) dφ` (line 325 for `D = 0`, `h = 0`; e.magn.pressure for `D = D_R`). For
  `g = ∞` the integral is the sum over the signs `σ`, `φ = √b σ`, `b = -lam`, of `exp(-½⟨φ,(A+D)φ⟩ + h∑φ)` (lines 162, 338, 4637). There the mass term is left out of the
  energy: on the signs it is the constant `-b²/2` per site, which would change the pressure as a function of `b`. The second derivative in `lam` is that in `b`.
* `magnetisation ε g lam D h`: the mean of `φ(0)` in the uniform field `h > 0` (line 328); `spontMagnetisation` its limit `h ↓ 0`.
* `exponentNu ε` is `ν` and `isothermAmplitude ε` is `M_*`: the limits in Theorem E for the reference coupling `g = 1`. Theorem E asserts that they exist and that every coupling
  has the same ones.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps

/-- The interaction kernel of the integral in the pressure: `-(A + lam + D)` for `g < ∞`, `-(A + D)` for `g = ∞` (e.ferro.JR, line 751). -/
def pressureKernel (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (D : Site → ℝ) : Site → ℝ :=
  open Classical in interactionKernel ε (if g = ⊤ then 0 else lam) D

/-- The pressure in the box `[-n,n]³`. -/
def boxPressure (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (D : Site → ℝ) (h : ℝ) (n : ℕ) : ℝ :=
  ((box n).card : ℝ)⁻¹ * Real.log (ferroPartition g (-lam) (kernelMatrix (pressureKernel ε g lam D) (box n)) fun _ => h).toReal

/-- The pressure `p(λ)` for `D = 0`, `h = 0` (line 325), and `p_R(λ,h)` for `D = cutKernel ε R` (e.magn.pressure, line 4633). -/
def pressure (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (D : Site → ℝ) (h : ℝ) : ℝ := limUnder atTop (boxPressure ε g lam D h)

/-- The specific heat `p''(λ)` (line 327); for the Ising model the second derivative in `b = -λ`. -/
def specificHeat (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) : ℝ := iteratedDeriv 2 (fun l => pressure ε g l 0 0) lam

/-- The magnetisation `M(λ,h)` for `D = 0` (line 328), and `M_R(λ,h)` for `D = cutKernel ε R` (line 4630): the mean of `φ(0)` in the uniform field `h`. -/
def magnetisation (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (D : Site → ℝ) (h : ℝ) : ℝ := fieldMean (latticeLaw ε g lam D fun _ => h) 0

/-- The spontaneous magnetisation `M(λ) = lim_{h↓0} M(λ,h)` (line 328). -/
def spontMagnetisation (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) : ℝ := limUnder (𝓝[>] 0) (magnetisation ε g lam 0)

/-- The exponent `ν` (Theorem E, line 330): `α⁻¹ lim_{t↓0} log χ(λ_c + t)/log(1/t)` for `g = 1`. -/
def exponentNu (ε : ℝ) : ℝ :=
  (limUnder (𝓝[>] 0) fun t : ℝ => Real.log (susceptibility ε 1 (criticalMass ε 1 + t) 0).toReal / Real.log (1 / t)) / alphaExp ε

/-- The amplitude `M_* = lim_{h↓0} h^{-(3-α)/(3+α)} M(λ_c,h)` of the critical isotherm (Theorem E, line 330), for `g = 1`. -/
def isothermAmplitude (ε : ℝ) : ℝ :=
  limUnder (𝓝[>] 0) fun h : ℝ => h ^ (-((3 - alphaExp ε) / (3 + alphaExp ε))) * magnetisation ε 1 (criticalMass ε 1) 0 h

end Phi44Eps
