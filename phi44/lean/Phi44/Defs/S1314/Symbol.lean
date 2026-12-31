module

public import Phi44.Defs.S1314.TorusDynamics
public import Phi44.Defs.S12.Response
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.ZMod.ValMinAbs

/-!
# The symbol `𝒜_R`, its limit `𝒜_∞`, `α_R(p)` and `‖W_R(p)‖²` on `ℤ⁴`; waves and `ℋ(p)` on a torus (paper, lines 4501–4554)

On `ℤ⁴` (line 4550): "On `ℤ⁴`, by Lemma 13.7, `𝒜_R(p)` is the limit of torus values and increases with `R^{-2}`. Let
`𝒜_∞(p) := lim_{R→∞} 𝒜_R(p)` and `α_R(p) := R²(𝒜_R(p) − 𝒜_∞(p))`." Lemma 13.7 (line 4678): `‖W_R(p)‖² := (R³/2) ∂α_R(p)/∂R`.
Here `𝒜_R(p)` is `Phi44.dynSymbol φ P R p` of the critical dynamics (e.AR, `Phi44.Defs.P1b.Dynamics`), complex as written
there; we use its real part (it is real by `Phi44.CriticalSymbolExpansion.Stmt` and Lemma 13.8).

* `symbolAtInfinity φ P p = 𝒜_∞(p)`: as `𝒜_R(p)` decreases in `R` (it increases with `R^{-2}`, Lemma 13.7), its limit is
  `inf_{R>0} 𝒜_R(p)`; the definition is this infimum (no choice of a limit), and Lemma 13.7 states the monotonicity,
  the lower bound `𝒜_R(p) ≥ R^{-2} > 0` and the convergence.
* `alphaSymbol φ P R p = α_R(p)`, `responseSqNormZ4 φ P R p = ‖W_R(p)‖² = (R³/2) ∂_R α_R(p)` (`deriv`, junk `0` if not
  differentiable; Lemma 13.7 states the derivative).

On the torus of side `L` (line 4501): `𝖳_x` is the shift `(𝖳_xF)(φ) = F(φ(· + x))`, and for real `p`
`ℋ(p) = −𝓛 + λ_M + 3gφ(0)² + ∑_k (2 − e^{ip_k}𝖳_{e_k} − e^{-ip_k}𝖳_{e_k}^{-1})` (e.Hp). Its quadratic form (line 4546: "the `k`-th
term of the sum is `(1 − e^{ip_k}𝖳_{e_k})^*(1 − e^{ip_k}𝖳_{e_k})`", and `⟨F, −𝓛F⟩ = ‖∂F‖²`) is
`⟨F, ℋ(p)F⟩ = ‖∂F‖² + 𝔼[(λ + 3gφ(0)²)|F|²] + ∑_k ‖F − e^{ip_k}𝖳_{e_k}F‖²` (`hpForm`), on the form domain `HpFormDomain`: `F`
with a square-integrable weak gradient and `φ(0)F ∈ L²`.

* The waves `X`, `Y_j` are `wave`, `waveCoeff` (`Phi44.Defs.S8b.Waves`).
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology ComplexConjugate

namespace Phi44

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### `ℤ⁴` -/

/-- `𝒜_∞(p) = lim_{R→∞} 𝒜_R(p)` for the critical field (line 4550), with `𝒜_R(p) = Re dynSymbol φ P R p`, written as
`inf_{R>0} 𝒜_R(p)` (module docstring). -/
def symbolAtInfinity (φ : ℝ → Ω → Field) (P : Measure Ω) (p : Fin 4 → ℝ) : ℝ :=
  ⨅ R : Set.Ioi (0 : ℝ), (dynSymbol φ P R p).re

/-- `α_R(p) = R²(𝒜_R(p) − 𝒜_∞(p))` for the critical field (line 4550). -/
def alphaSymbol (φ : ℝ → Ω → Field) (P : Measure Ω) (R : ℝ) (p : Fin 4 → ℝ) : ℝ :=
  R ^ 2 * ((dynSymbol φ P R p).re - symbolAtInfinity φ P p)

/-- `‖W_R(p)‖² = (R³/2) ∂α_R(p)/∂R` for the critical field (Lemma 13.7, line 4678). -/
def responseSqNormZ4 (φ : ℝ → Ω → Field) (P : Measure Ω) (R : ℝ) (p : Fin 4 → ℝ) : ℝ :=
  R ^ 3 / 2 * deriv (fun r => alphaSymbol φ P r p) R

/-- The tail `P(N ≥ n) = ∑_{k≥n} e^{-a}a^k/k!` of a Poisson variable `N` of mean `a` (e.walkbound, line 4478; used at line 4689). -/
def poissonTail (a : ℝ) (n : ℕ) : ℝ :=
  ∑' k : ℕ, if n ≤ k then Real.exp (-a) * a ^ k / (k.factorial : ℝ) else 0

/-- The sup norm `|x|_∞ = max_k |x_k|` of a site of `ℤ⁴`. -/
def siteNormInf (x : Site) : ℕ := Finset.univ.sup fun k => (x k).natAbs

/-! ### Waves, shifts and `ℋ(p)` on the torus -/

variable (L : ℕ) [NeZero L]

/-- The representative `p ∈ (−π, π]⁴` of the momentum `2πj/N` of the torus of side `N` (the Brillouin zone, line 4676: "momenta
`p_M → p ∈ [−π, π]⁴` of the tuned tori"); `torusMomentum` is the representative in `[0, 2π)⁴`. -/
def torusMomentumBZ {N : ℕ} (j : TorusSite N) : Fin 4 → ℝ := fun k => 2 * Real.pi * (ZMod.valMinAbs (j k) : ℝ) / N

/-- The shift `𝖳_y` of a function of the field: `(𝖳_yF)(φ) = F(φ(· + y))` (line 4501). -/
def torusShift {β : Type*} (y : TorusSite L) (F : TorusField L → β) : TorusField L → β :=
  fun φ => F fun x => φ (x + y)

/-- `F` lies in the form domain of `ℋ(p)` with weak gradient `G`: `F` has a square-integrable weak gradient `G` for `μ`, and
`φ(0)F ∈ L²(μ)`. -/
def HpFormDomain (μ : Measure (TorusField L)) (F : TorusField L → ℂ) (G : TorusField L → TorusSite L → ℂ) : Prop :=
  IsWeakGrad μ F G ∧ MemLp (fun φ => (φ 0 : ℂ) * F φ) 2 μ

/-- The quadratic form of `ℋ(p)` at a real momentum `p` (e.Hp, line 4501, with the mass `mass` and the coupling `g`), at a
function `F` with weak gradient `G`: `‖∂F‖² + 𝔼[(mass + 3gφ(0)²)|F|²] + ∑_k ‖F − e^{ip_k}𝖳_{e_k}F‖²`. At the momenta of the
torus `p = torusMomentum j`. -/
def hpForm (μ : Measure (TorusField L)) (mass g : ℝ) (p : Fin 4 → ℝ) (F : TorusField L → ℂ)
    (G : TorusField L → TorusSite L → ℂ) : ℝ :=
  (sqNormField μ G).toReal + (∫ φ, (mass + 3 * g * φ 0 ^ 2) * ‖F φ‖ ^ 2 ∂μ) +
    ∑ k : Fin 4, (sqNorm μ fun φ =>
      F φ - Complex.exp (Complex.I * (p k : ℂ)) * torusShift L (unitSite k) F φ).toReal

/-- `𝔼[F]`, a complex mean. -/
def meanC {ι : Type*} (μ : Measure (ι → ℝ)) (F : (ι → ℝ) → ℂ) : ℂ := ∫ φ, F φ ∂μ

end Phi44
