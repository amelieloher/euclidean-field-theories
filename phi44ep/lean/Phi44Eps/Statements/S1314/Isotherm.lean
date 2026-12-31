module

public import Phi44Eps.Defs.S1314.MeanField
public import Phi44Eps.Defs.S5.Moments

/-!
# The magnetisation at the critical point: Proposition 13.3(i) and the critical isotherm

Paper `paper/phi44eps.tex`, lines 4790–4835 and 4837–4853. Part (ii) of Proposition 13.3 is in `Magnetisation.lean`, with the weak region.

The constants of these statements do not contain `δ`, `g_w` or `R_*`: the proofs fix them (line 4788) and use Theorem A and Lemma 13.2 for this choice. So each statement has the form
"there are `C` and `ε₀ > 0` such that for `0 < ε < ε₀`"; `h₀ = R_*^{-3}` in the paper.
-/

@[expose] public section

open Filter
open scoped ENNReal Topology

namespace Phi44Eps

/-- **Proposition 13.3(i)** (`p.magn.bounds`, line 4790), first sentence. Paper: "If `λ ≥ λ_c`, then `M(λ) = 0`."

Form. The limit `h ↓ 0` that defines `M(λ)` is asserted, so that the value `0` is that of the limit. -/
def CriticalMagnetisation.partVanishing.Stmt : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) → criticalMass ε g ≤ lam →
    Tendsto (magnetisation ε g lam 0) (𝓝[>] 0) (𝓝 0) ∧ spontMagnetisation ε g lam = 0

/-- **Proposition 13.3(i)** (`p.magn.bounds`, line 4790), second sentence, e.magn.isotherm. Paper: "There is an absolute `h₀ > 0` such that, for `0 < h ≤ h₀` and with the coupling `g_R` of the
critical field at the length `R = h^{-2/(3+α)}`, `M(λ_c,h) = h^{(3-α)/(3+α)} g_R^{-1/3} (1 + O(g_R^{1/6}))`."

Form. The quotient of the two sides differs from one by at most `C g_R^{1/6}`; `C` does not depend on `ε`, `g`, `h`. The law in the field `h` exists, `χ_R < ∞` and `g_R > 0`, so that
the formula is the paper's. -/
def CriticalMagnetisation.partIsotherm.Stmt : Prop :=
  ∃ h₀ C ε₀ : ℝ, 0 < h₀ ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ g : ℝ≥0∞, 0 < g → ∀ h R : ℝ, 0 < h → h ≤ h₀ → R = h ^ (-(2 / (3 + alphaExp ε))) →
    LatticeLawExists ε g (criticalMass ε g) 0 (fun _ => h) ∧ cutSusceptibility ε g (criticalMass ε g) R < ⊤ ∧
    0 < runningCoupling ε g (criticalMass ε g) R ∧
    |magnetisation ε g (criticalMass ε g) 0 h /
        (h ^ ((3 - alphaExp ε) / (3 + alphaExp ε)) * runningCoupling ε g (criticalMass ε g) R ^ (-(1 / 3 : ℝ))) - 1| ≤
      C * runningCoupling ε g (criticalMass ε g) R ^ (1 / 6 : ℝ)

/-- **The magnetisation at the fixed point** (unnumbered fact, line 4840). Paper: "By (e.fix.rate) with the uniform source `k > 0` the limit
`m_*(k) = lim_{R→∞} R^{(3-α)/2} M_R(λ_c, R^{-(3+α)/2} k)` exists, and it depends only on `ε` and `k`."

Form. "It depends only on `ε` and `k`": for each `ε` and `k` there is one number for all couplings `0 < g ≤ ∞`. The number is not used outside of the next statement. -/
def FixedPointMagnetisation.Stmt : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ k : ℝ, 0 < k → ∃ m : ℝ, ∀ g : ℝ≥0∞, 0 < g →
    Tendsto (fun R : ℝ => R ^ ((3 - alphaExp ε) / 2) * magnetisation ε g (criticalMass ε g) (cutKernel ε R) (fieldAtLength ε R k)) atTop (𝓝 m)

/-- **The critical isotherm** (e.thm.Eh, line 341, proved at lines 4837–4853; intermediate statement: the last clause of Theorem E). Paper: "such that at `λ_c` the magnetisation
`M(λ_c,h)` in a uniform field `h` satisfies `h^{-(3-α)/(3+α)} M(λ_c,h) → M_*` as `h ↓ 0`", with `M_* = (9/(2π²ε))^{1/3} (1 + O(ε^{1/6}))`, for every `0 < g ≤ ∞`.

Form. `M_*` is the number `isothermAmplitude ε` of Theorem E, the limit for `g = 1`. The two clauses are the clauses of `CriticalExponents.Stmt` about `M_*`. -/
def CriticalIsotherm.Stmt : Prop :=
  ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    |isothermAmplitude ε / (9 / (2 * Real.pi ^ 2 * ε)) ^ (1 / 3 : ℝ) - 1| ≤ C * ε ^ (1 / 6 : ℝ) ∧
    ∀ g : ℝ≥0∞, 0 < g →
      Tendsto (fun h : ℝ => h ^ (-((3 - alphaExp ε) / (3 + alphaExp ε))) * magnetisation ε g (criticalMass ε g) 0 h) (𝓝[>] 0) (𝓝 (isothermAmplitude ε))

/-! ### Checks -/

/-- With `R = h^{-2/(3+α)}` the field `h` has the value `k = 1` in units of `R` (line 4815). -/
theorem fieldAtLength_one {ε h R : ℝ} (hε : 0 ≤ ε) (hh : 0 < h) (hR : R = h ^ (-(2 / (3 + alphaExp ε)))) : fieldAtLength ε R 1 = h := by
  have h3 : (3 + alphaExp ε) ≠ 0 := by unfold alphaExp; linarith
  rw [fieldAtLength, mul_one, hR, ← Real.rpow_mul hh.le]
  have e : -(2 / (3 + alphaExp ε)) * -((3 + alphaExp ε) / 2) = 1 := by field_simp
  rw [e, Real.rpow_one]

/-- With `R = h^{-2/(3+α)}`, `R^{-(3-α)/2} = h^{(3-α)/(3+α)}` (line 4844). -/
theorem rpow_length_eq {ε h R : ℝ} (hε : 0 ≤ ε) (hh : 0 < h) (hR : R = h ^ (-(2 / (3 + alphaExp ε)))) :
    R ^ (-((3 - alphaExp ε) / 2)) = h ^ ((3 - alphaExp ε) / (3 + alphaExp ε)) := by
  have h3 : (3 + alphaExp ε) ≠ 0 := by unfold alphaExp; linarith
  rw [hR, ← Real.rpow_mul hh.le]
  congr 1
  field_simp

end Phi44Eps
