module

public import Phi44Eps.Defs.P1a.Thermodynamics
public import Mathlib.Data.EReal.Operations

/-!
# The pressures with and without cutoff in units of the length `R`

Paper `paper/phi44eps.tex`, lines 4687–4708 (e.magn.f, e.magn.psi), 4702 (`η`), 4860 (e.magn.mass), 4940 (the exit length), 4981 (e.magn.ell).

The pressure `p_R(λ,h)` (e.magn.pressure), the magnetisations `M_R(λ,h)`, `M(λ,h)`, `M(λ)` and the specific heat are those of `P1a/Thermodynamics.lean`, with `D = cutKernel ε R` for
the cutoff `R` and `D = 0` for `R = ∞`.

* `pressureConjugate` is the Legendre transform `f*(w) = sup_{k ≥ 0} (kw - f(k))` and `meanFieldFunction` is `ψ(w) = d₁w²/2 - f*(w)`, both with values in `EReal`. For the
  Ising model the magnetisation is at most `√b`, so `f` grows at most linearly and `f*(w) = +∞`, `ψ(w) = -∞` for large `w`. A real-valued supremum would be `0` there, and the
  bound e.magn.far would be false.
* `nearCriticalMass ε g t` is `λ_t = λ_c + (1+g)t`, and `λ_c + t` for `g = ∞`, that is `b = b_c - t`.
* `exitLength` is the first length `R ≥ R_*` with `|y_R - 1| = δ` at the mass `λ_t`. The statements assert that it is attained.
-/

@[expose] public noncomputable section

open scoped ENNReal

namespace Phi44Eps

section Pressure

variable (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ)

/-- The uniform field `R^{-(3+α)/2} k`, which has the value `k` in units of `R` (e.magn.f, line 4690). -/
def fieldAtLength (k : ℝ) : ℝ := R ^ (-((3 + alphaExp ε) / 2)) * k

/-- `f(k) = R³ (p_R(λ, R^{-(3+α)/2} k) - p_R(λ,0))` (e.magn.f, line 4690). -/
def pressureGain (k : ℝ) : ℝ :=
  R ^ 3 * (pressure ε g lam (cutKernel ε R) (fieldAtLength ε R k) - pressure ε g lam (cutKernel ε R) 0)

/-- `w_k = R^{(3-α)/2} M(λ, R^{-(3+α)/2} k)` for `k > 0`, and `w_0 = R^{(3-α)/2} M(λ)` (e.magn.f, lines 4690–4694): the magnetisation without cutoff in units of `R`. -/
def scaledMagnetisation (k : ℝ) : ℝ :=
  open Classical in
  R ^ ((3 - alphaExp ε) / 2) * if k = 0 then spontMagnetisation ε g lam else magnetisation ε g lam 0 (fieldAtLength ε R k)

/-- `f*(w) = sup_{k ≥ 0} (kw - f(k))` (e.magn.psi, line 4696), in `(-∞, ∞]`. -/
def pressureConjugate (w : ℝ) : EReal := ⨆ k : {k : ℝ // 0 ≤ k}, ((k * w - pressureGain ε g lam R k : ℝ) : EReal)

/-- `ψ(w) = d₁w²/2 - f*(w)` (e.magn.psi, line 4696), in `[-∞, ∞)`. -/
def meanFieldFunction (w : ℝ) : EReal := ((cutMass ε 1 / 2 * w ^ 2 : ℝ) : EReal) - pressureConjugate ε g lam R w

/-- `η = d₁(1 - 1/y_R)` (Lemma 13.2, line 4702). -/
def massExcess : ℝ := cutMass ε 1 * (1 - 1 / runningMass ε g lam R)

end Pressure

section Exit

/-- `λ_t = λ_c + (1+g)t`, and `b = b_c - t`, that is `λ_c + t`, for the Ising model (e.magn.mass, line 4860). -/
def nearCriticalMass (ε : ℝ) (g : ℝ≥0∞) (t : ℝ) : ℝ :=
  open Classical in criticalMass ε g + (if g = ⊤ then 1 else 1 + g.toReal) * t

/-- The lengths `R ≥ R_*` with `|y_R - 1| = δ` at the mass `λ_t` (line 4940). -/
def exitSet (Rstar δ ε : ℝ) (g : ℝ≥0∞) (t : ℝ) : Set ℝ :=
  {R | Rstar ≤ R ∧ |runningMass ε g (nearCriticalMass ε g t) R - 1| = δ}

/-- The exit length `R_t`: the first length `R ≥ R_*` with `|y_R - 1| = δ` at the mass `λ_t`, "if there is one" (line 4940). -/
def exitLength (Rstar δ ε : ℝ) (g : ℝ≥0∞) (t : ℝ) : ℝ := sInf (exitSet Rstar δ ε g t)

/-- `ℓ(ϱ) = 1 + (g̲/ε)(ϱ^ε - 1)` with `g̲ = min(g,1)` (e.magn.ell, line 4981), for `ϱ ≥ 1`, `ε > 0`. -/
def crossoverFactor (ε : ℝ) (g : ℝ≥0∞) (ρ : ℝ) : ℝ := 1 + (min g 1).toReal / ε * (ρ ^ ε - 1)

end Exit

/-! ### Checks -/

/-- `f(0) = 0` (line 4694). -/
theorem pressureGain_zero (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) : pressureGain ε g lam R 0 = 0 := by
  simp [pressureGain, fieldAtLength]

theorem le_pressureConjugate (ε : ℝ) (g : ℝ≥0∞) (lam R w : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    ((k * w - pressureGain ε g lam R k : ℝ) : EReal) ≤ pressureConjugate ε g lam R w :=
  le_iSup (fun k : {k : ℝ // 0 ≤ k} => ((k * w - pressureGain ε g lam R k : ℝ) : EReal)) ⟨k, hk⟩

/-- `f* ≥ 0`, so `f*` never takes the value `-∞` and `ψ` never the value `+∞`. -/
theorem pressureConjugate_nonneg (ε : ℝ) (g : ℝ≥0∞) (lam R w : ℝ) : 0 ≤ pressureConjugate ε g lam R w := by
  have h := le_pressureConjugate ε g lam R w le_rfl
  simpa [pressureGain_zero] using h

/-- `ψ(w) ≤ d₁w²/2`. -/
theorem meanFieldFunction_le (ε : ℝ) (g : ℝ≥0∞) (lam R w : ℝ) : meanFieldFunction ε g lam R w ≤ ((cutMass ε 1 / 2 * w ^ 2 : ℝ) : EReal) := by
  have h := EReal.sub_le_sub (le_refl ((cutMass ε 1 / 2 * w ^ 2 : ℝ) : EReal)) (pressureConjugate_nonneg ε g lam R w)
  simpa [meanFieldFunction] using h

/-- Where the supremum in `f*(w)` is finite, `ψ(w)` is the real number of the paper. -/
theorem meanFieldFunction_eq_coe {ε : ℝ} {g : ℝ≥0∞} {lam R w a : ℝ} (h : pressureConjugate ε g lam R w = a) :
    meanFieldFunction ε g lam R w = ((cutMass ε 1 / 2 * w ^ 2 - a : ℝ) : EReal) := by
  rw [meanFieldFunction, h, ← EReal.coe_sub]

/-- `λ_0 = λ_c`. -/
theorem nearCriticalMass_zero (ε : ℝ) (g : ℝ≥0∞) : nearCriticalMass ε g 0 = criticalMass ε g := by
  simp [nearCriticalMass]

/-- `η = d₁ - 1/χ̄_R` (line 4727). -/
theorem massExcess_eq {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ} (hd : cutMass ε 1 ≠ 0) :
    massExcess ε g lam R = cutMass ε 1 - 1 / scaledChi ε g lam R := by
  rw [massExcess, runningMass_eq_mul_scaledChi]
  field_simp

/-- `ℓ(1) = 1`. -/
theorem crossoverFactor_one (ε : ℝ) (g : ℝ≥0∞) : crossoverFactor ε g 1 = 1 := by simp [crossoverFactor]

end Phi44Eps
