module

public import Phi44Eps.Defs.P1b.DynamicExponentDefs
public import Phi44Eps.Defs.S5.Volume

/-!
# The dynamics on a torus and the response kernel (paper, lines 5673, 5719–5727, 5779–5809)

* `IsTorusDynamics ε g lam n W φ P`: `φ` is the stationary dynamics on the torus of side `n` with the mass `lam` (line 5673): it solves e.langevin with `lam` in place of
  `λ_c`, driven by a white noise on the torus, and starts from the law with the density proportional to `e^{-H}`. `IsTorusDynamicsLaw` of P1b is the law of its paths.
* `responseKernel φ P κ x y = Γ_κ(x-y) = ∫₀^∞ e^{-κt} (-∂ₜ 𝔼[φ(0,x)φ(t,y)]) dt` (e.response, line 5724), for any process `φ` with values in the fields on a set `X`:
  one definition for tori and for `ℤ³`. That it is a function of `x - y` is a part of Lemma 15.7.
* `HasResponse φ P κ`: the expectations, the derivatives and the integrals in this formula exist (rule J).
* `IsNonnegativeResponse κ Γ`: the claims of Lemma 15.7 for a kernel `Γ` on a group `X` of sites: nonnegative, a function of the difference, even, with a sum in `(0, 1/κ]`.
* `responseForm φ P κ v = Γ_κ[v] = ∑_{x,y} v(x) Γ_κ(x-y) v(y)` (line 5779). On a torus the later sections use the number `torusSpinResponse ε g lam n κ v` of P1b, the minimum
  of the energy; `VariationalFormulas.partMinimum.Stmt` says that it is `Γ_κ[v]`.
* On `ℤ³` the numbers `1/a(κ)`, `a(κ)`, `L(κ)` are `dynMobility`, `invMobility`, `relaxLength` of P1b, defined by e.mobility and e.length. On a torus the paper defines them by the
  response of the zero wave (lines 5804–5809): `L(κ) = responseLength ε Γ κ` and `a(κ) = responseInvMobility Γ κ` for `Γ κ = torusSpinResponse ε g lam n κ (zeroWave n)`.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace Phi44Eps

variable {Ω X : Type*} [MeasurableSpace Ω]

/-- `φ` is the stationary dynamics on the torus of side `n` with the mass `lam` and the finite coupling `g` (line 5673), driven by the white noise `W` on the torus. -/
def IsTorusDynamics (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (n : ℕ) [NeZero n] (W : TorusSite n → ℝ≥0 → Ω → ℝ) (φ : ℝ≥0 → Ω → TorusField n) (P : Measure Ω) : Prop :=
  IsLangevinFrom (torusInteraction n ε) lam g.toReal (torusLaw n ε g lam 0 0) W φ P

/-- The response kernel `Γ_κ(x-y) = ∫₀^∞ e^{-κt} (-∂ₜ 𝔼[φ(0,x) φ(t,y)]) dt` (e.response, line 5724). -/
def responseKernel (φ : ℝ≥0 → Ω → X → ℝ) (P : Measure Ω) (κ : ℝ) (x y : X) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-κ * t) * -deriv (timeCorr φ P x y) t

/-- The conditions under which `responseKernel φ P κ` is the paper's object (rule J): the products `φ(0,x)φ(t,y)` are integrable, their expectation is differentiable at every
`t > 0`, and the integral over `t` converges absolutely. -/
structure HasResponse (φ : ℝ≥0 → Ω → X → ℝ) (P : Measure Ω) (κ : ℝ) : Prop where
  integrable : ∀ (t : ℝ≥0) (x y : X), Integrable (fun ω => φ 0 ω x * φ t ω y) P
  differentiableAt : ∀ (x y : X) (t : ℝ), 0 < t → DifferentiableAt ℝ (timeCorr φ P x y) t
  integrableOn : ∀ x y : X, IntegrableOn (fun t => Real.exp (-κ * t) * -deriv (timeCorr φ P x y) t) (Set.Ioi 0)

/-- The claims of Lemma 15.7 (line 5726) for a kernel `Γ(x,y)` on a group of sites: it is nonnegative, a function of `x - y`, and even; its rows are summable, and
`0 < ∑ₓ Γ_κ(x) ≤ 1/κ`. -/
structure IsNonnegativeResponse [AddGroup X] (κ : ℝ) (Γ : X → X → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ Γ x y
  translation : ∀ x y z, Γ (x + z) (y + z) = Γ x y
  symm : ∀ x y, Γ x y = Γ y x
  summable : Summable (Γ 0)
  sum_pos : 0 < ∑' x, Γ 0 x
  sum_le : ∑' x, Γ 0 x ≤ 1 / κ

/-- `Γ_κ[v] = ∑_{x,y} v(x) Γ_κ(x-y) v(y)` (line 5779), for `v ∈ ℓ¹`. The double series converges absolutely, because `Γ_κ` is bounded and `v` is summable. -/
def responseForm (φ : ℝ≥0 → Ω → X → ℝ) (P : Measure Ω) (κ : ℝ) (v : X → ℝ) : ℝ :=
  ∑' p : X × X, v p.1 * responseKernel φ P κ p.1 p.2 * v p.2

/-! ### Checks -/

/-- `Γ_κ` as a function of one variable is even. -/
theorem IsNonnegativeResponse.even {X : Type*} [AddCommGroup X] {κ : ℝ} {Γ : X → X → ℝ} (h : IsNonnegativeResponse κ Γ) (x : X) : Γ 0 (-x) = Γ 0 x := by
  have h1 := h.translation 0 (-x) x
  rw [zero_add, neg_add_cancel] at h1
  rw [← h1, h.symm]

/-- The entry `(x,y)` is the value of the row of `0` at `y - x`. -/
theorem IsNonnegativeResponse.eq_row {X : Type*} [AddCommGroup X] {κ : ℝ} {Γ : X → X → ℝ} (h : IsNonnegativeResponse κ Γ) (x y : X) : Γ x y = Γ 0 (y - x) := by
  have h1 := h.translation 0 (y - x) x
  rwa [zero_add, sub_add_cancel] at h1

/-- On a finite set `Γ_κ[v]` is the finite double sum. -/
theorem responseForm_eq_sum [Fintype X] (φ : ℝ≥0 → Ω → X → ℝ) (P : Measure Ω) (κ : ℝ) (v : X → ℝ) :
    responseForm φ P κ v = ∑ x, ∑ y, v x * responseKernel φ P κ x y * v y := by
  rw [responseForm, tsum_fintype, Fintype.sum_prod_type]

end Phi44Eps
