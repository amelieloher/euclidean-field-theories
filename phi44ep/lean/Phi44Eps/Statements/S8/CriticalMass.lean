module

public import Phi44Eps.Defs.P1a.Critical
public import Phi44Eps.Defs.S7.WeakRegion

/-!
# The critical mass: Proposition 8.3

Paper `paper/phi44eps.tex`, lines 2438–2477.
-/

@[expose] public section

open Filter
open scoped ENNReal

namespace Phi44Eps

/-- `R` is the first length `≥ R_*` with `|y_R - 1| = δ`: the length `R_∓(λ)` of Proposition 8.3(ii), the "exit length" of line 4940. (A length with `χ_R = ∞` is not one of these, since then the real number `y_R` is `0`, and `δ < 1`.) -/
def IsExitLength (K : StaticConstants) (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) : Prop := IsLeast {S : ℝ | K.Rstar ≤ S ∧ |runningMass ε g lam S - 1| = K.δ} R

/-- **Proposition 8.3(i), The critical mass** (`p.crit.flow`, line 2441). Paper: "Let `0 ≤ ε < ε_*` and `0 < g ≤ ∞`. At `λ = λ_c` the law is weak on `[R_*,∞)`, and `1 ≤ y_R ≤ 1 + C g_R` for every `R ≥ R_*`. At no other mass does
`|y_R - 1| ≤ δ` hold for all `R ≥ R_*`."

Form. `C` is absolute. In the last sentence "`|y_R - 1| ≤ δ`" contains `χ_R < ∞` (`InStrip`). In the Ising model the masses are `λ = -b < 0`. That `λ_c` is the paper's number, and that all objects at `λ_c` are the paper's, is asserted. -/
def CriticalMassFlow.partCritical.Stmt : Prop :=
  ∀ᶠ Cw in atTop, ∃ C : ℝ, ForStaticConstants Cw fun K => ∃ εstar > 0, ∀ ε : ℝ, 0 ≤ ε → ε < εstar → ∀ g : ℝ≥0∞, 0 < g →
    CriticalObjectsWellDefined ε g ∧ IsFerroParam g (-criticalMass ε g) ∧
    WeakOn K ε g (criticalMass ε g) (Set.Ici K.Rstar) ∧
    (∀ R : ℝ, K.Rstar ≤ R →
      1 ≤ runningMass ε g (criticalMass ε g) R ∧ runningMass ε g (criticalMass ε g) R ≤ 1 + C * runningCoupling ε g (criticalMass ε g) R) ∧
    ∀ lam : ℝ, IsFerroParam g (-lam) → InStrip K.δ ε g lam (Set.Ici K.Rstar) → lam = criticalMass ε g

/-- **Proposition 8.3(ii), The critical mass** (`p.crit.flow`, line 2441). Paper: "If `λ > λ_c` and `y_{R_*} ≥ 1-δ`, then there is a first length `R_-(λ) ≥ R_*` with `y_R = 1-δ`. If `λ < λ_c` and `y_{R_*} ≤ 1+δ`, then there is a first length
`R_+(λ) ≥ R_*` with `y_R = 1+δ`. The law is weak on `[R_*,R_-(λ)]` and on `[R_*,R_+(λ)]`, respectively."

Form.
* The first length with `|y_R - 1| = δ` is asserted, with the value of `y_R` there. This is slightly stronger than "first length with `y_R = 1 ∓ δ`" (`y_R` does not reach the other end before), it is what the proof shows, and it is how line 4940 reads
  the statement.
* `λ < λ_c`: the condition `y_{R_*} ≤ 1+δ` contains `χ_{R_*} < ∞`. This is a hypothesis in Lean, because the real number `y_{R_*}` is `0` if `χ_{R_*} = ∞`. For `λ > λ_c` it holds automatically. -/
def CriticalMassFlow.partExit.Stmt : Prop :=
  ∀ᶠ Cw in atTop, ForStaticConstants Cw fun K => ∃ εstar > 0, ∀ ε : ℝ, 0 ≤ ε → ε < εstar → ∀ g : ℝ≥0∞, 0 < g →
    CriticalObjectsWellDefined ε g ∧
    ∀ lam : ℝ, IsFerroParam g (-lam) →
      (criticalMass ε g < lam → 1 - K.δ ≤ runningMass ε g lam K.Rstar →
        ∃ R : ℝ, IsExitLength K ε g lam R ∧ runningMass ε g lam R = 1 - K.δ ∧ WeakOn K ε g lam (Set.Icc K.Rstar R)) ∧
      (lam < criticalMass ε g → cutSusceptibility ε g lam K.Rstar < ⊤ → runningMass ε g lam K.Rstar ≤ 1 + K.δ →
        ∃ R : ℝ, IsExitLength K ε g lam R ∧ runningMass ε g lam R = 1 + K.δ ∧ WeakOn K ε g lam (Set.Icc K.Rstar R))

/-! ### Checks -/

/-- The exit length is unique. -/
theorem IsExitLength.unique {K : StaticConstants} {ε : ℝ} {g : ℝ≥0∞} {lam R R' : ℝ} (h : IsExitLength K ε g lam R) (h' : IsExitLength K ε g lam R') : R = R' :=
  IsLeast.unique h h'

/-- With `y_R = 1 - δ` at the exit length `R`, it is also the first length with `y_R = 1 - δ`, as the paper says. -/
theorem IsExitLength.isLeast_eq {K : StaticConstants} {ε : ℝ} {g : ℝ≥0∞} {lam R a : ℝ} (h : IsExitLength K ε g lam R) (hR : runningMass ε g lam R = a)
    (ha : |a - 1| = K.δ) : IsLeast {S : ℝ | K.Rstar ≤ S ∧ runningMass ε g lam S = a} R :=
  ⟨⟨h.1.1, hR⟩, fun _ hS => h.2 ⟨hS.1, by rw [hS.2, ha]⟩⟩

end Phi44Eps
