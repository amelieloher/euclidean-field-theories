module

public import KPZ.Defs.SHF.Parameters

/-!
# Statements: the parameters of the critical window (SHF paper)

Source: `paper-shf/sections/01-introduction.tex:55-62`, `02-setting.tex:78`.

* `InteractionLog.Stmt`: `I_ρ ≤ -log 2` (`02-setting.tex:78`: `ρ` is supported in the disk of
  radius `1/4`).
* `ThetaStar.Stmt`: `θ_* = -c_ρ ≥ 4 log 2 - 2γ_E` (`02-setting.tex:78`).
* `ScatteringLength.Stmt`: `R̄ = R_*(θ) e^{I_ρ}` (`01-introduction.tex:62`).
* `TsaiInClass.Stmt`: Tsai's tuning (e.intro.tsai) gives, from some index on, a sequence of the
  class `𝒮(θ)` (`02-setting.tex:78`: the tuning gives the limit (e.intro.Rtheta)).
-/

@[expose] public section

open Filter Topology

namespace KPZ.SHF

/-- `I_ρ ≤ -log 2` (`02-setting.tex:78`). -/
def InteractionLog.Stmt : Prop :=
  ∀ η : Mollifier, interactionLog η ≤ -Real.log 2

/-- `θ_* ≥ 4 log 2 - 2γ_E` (`02-setting.tex:78`). -/
def ThetaStar.Stmt : Prop :=
  ∀ η : Mollifier, 4 * Real.log 2 - 2 * Real.eulerMascheroniConstant ≤ thetaStar η

/-- `R̄ = R_*(θ) e^{I_ρ}` (`01-introduction.tex:62`). -/
def ScatteringLength.Stmt : Prop :=
  ∀ (η : Mollifier) (θ : ℝ), scatteringLength θ = unitLength η θ * Real.exp (interactionLog η)

/-- Tsai's tuning lies in `𝒮(θ)` from some index on (`02-setting.tex:78`). The strengths of
(e.intro.tsai) are positive only for small `ε`, so the class is reached after finitely many
terms. -/
def TsaiInClass.Stmt : Prop :=
  ∀ (η : Mollifier) (θ : ℝ) (ε v : ℕ → ℝ), IsTsaiTuned η θ ε v →
    ∃ k₀ : ℕ, IsCriticalSequence η θ (fun k => ε (k + k₀)) (fun k => v (k + k₀))

end KPZ.SHF
