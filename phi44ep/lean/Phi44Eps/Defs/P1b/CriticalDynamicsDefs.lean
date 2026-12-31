module

public import Phi44Eps.Defs.Core.FreeState
public import Phi44Eps.Defs.P1a.Critical
public import Phi44Eps.Defs.P1b.Langevin
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.PNat.Basic
public import Mathlib.Order.Filter.Curry

/-!
# The critical dynamics, the critical limit and the mobility (paper, lines 355–375, 5452–5480, 5790–5809)

* `latticeInteraction ε`, `torusInteraction n ε`: the matrices `A(x,y)` of `A = (−Δ)^{α/2}` on `ℤ³` and on the torus of side `n`.
* `IsCriticalDynamics ε g W φ P`: `φ` is a solution of e.langevin (line 361) at the mass `λ_c`, in the class of Theorem F, driven by the
  white noise `W`, whose initial field is the critical field and is independent of `W`.
* `IsTorusDynamicsLaw ε g lam n Q`: `Q` is the law of the stationary dynamics on the torus of side `n` with the mass `lam`, continued
  periodically to `ℤ³` (lines 5673–5674).
* `criticalLimit ε g`: the filter of the *critical limit* of line 5459, on the pairs `(λ, n)` of a mass and a side. An event holds eventually along it
  if and only if it holds close to criticality: there are `λ₁ > λ_c` and `n₀(λ) < ∞` such that it holds for `λ_c < λ < λ₁` and `n ≥ n₀(λ)`
  (`eventually_criticalLimit_iff`). This is Mathlib's iterated filter `Filter.curry`. For `g = ∞` the mass is `λ = −b`. The words "close to
  criticality" of Section 15 are `Phi44Eps.CloseToCriticality`, defined there by this filter.
* The conditions under which `criticalMass ε g` and `criticalLaw ε g` are the paper's objects (rule J) are those of Theorems A to E,
  `Phi44Eps.CriticalObjectsWellDefined`.
* `mobilityRatio φ P κ n`, `dynMobility φ P κ = 1/a(κ)`, `invMobility φ P κ = a(κ)` (e.mobility, line 366) and `relaxLength ε φ P κ = L(κ)`
  (e.length, line 374), for any process `φ` on `ℤ³`. `HasMobility φ P κ` says that all of these are the paper's objects at the rate `κ`
  and that `0 < 1/a(κ) ≤ 1`; Theorem F asserts it for the critical dynamics, and Theorem G again.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Phi44Eps

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### The dynamics on `ℤ³` and on tori -/

/-- The matrix `A(x,y)` of `A = (−Δ)^{α/2}` on `ℤ³` (line 145). -/
def latticeInteraction (ε : ℝ) (x y : Site) : ℝ := kineticKernel ε (x - y)

/-- The matrix `A(x,y)` of `A = (−Δ)^{α/2}` on the torus of side `n` (line 5453). -/
def torusInteraction (n : ℕ) [NeZero n] (ε : ℝ) (x y : TorusSite n) : ℝ := torusKineticKernel n ε (x - y)

/-- `φ` is the critical dynamics (Theorem F, lines 357–363): it solves e.langevin at the mass `λ_c` with the finite coupling `g`, in the
class of line 364, driven by the white noise `W`, and starts from the critical field, independent of `W`. -/
def IsCriticalDynamics (ε : ℝ) (g : ℝ≥0∞) (W : Site → ℝ≥0 → Ω → ℝ) (φ : ℝ≥0 → Ω → Field) (P : Measure Ω) : Prop :=
  IsLangevinFrom (latticeInteraction ε) (criticalMass ε g) g.toReal (criticalLaw ε g) W φ P

/-- `Q` is the law of the paths of the stationary dynamics on the torus of side `n` with the mass `lam` and the finite coupling `g`, as a
periodic field on `ℤ³` (lines 5673–5674): e.langevin on the torus, started from the law with the density proportional to `e^{-H}`. -/
def IsTorusDynamicsLaw (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (n : ℕ) [NeZero n] (Q : Measure C(ℝ≥0, Field)) : Prop :=
  IsLangevinPathLaw (torusInteraction n ε) lam g.toReal (torusLaw n ε g lam 0 0) (fun φ x => φ (torusProj n x)) Q

/-! ### The critical limit -/

/-- The *critical limit* (line 5459): first the side `n` of the torus tends to infinity at a mass `λ > λ_c`, then `λ ↓ λ_c`, as a filter on
the pairs `(λ, n)`. For `g = ∞` this is `b = −λ ↑ b_c`. -/
def criticalLimit (ε : ℝ) (g : ℝ≥0∞) : Filter (ℝ × ℕ+) :=
  (𝓝[>] criticalMass ε g).curry atTop

/-- "Close to criticality" as in line 5459: a statement holds eventually along `criticalLimit ε g` if and only if there are a mass
`λ₁ > λ_c` and numbers `n₀(λ)` such that it holds whenever `λ_c < λ < λ₁` and `n ≥ n₀(λ)`. -/
theorem eventually_criticalLimit_iff {ε : ℝ} {g : ℝ≥0∞} {p : ℝ × ℕ+ → Prop} :
    (∀ᶠ q in criticalLimit ε g, p q) ↔ ∃ lam₁ > criticalMass ε g, ∃ n₀ : ℝ → ℕ+,
      ∀ lam, criticalMass ε g < lam → lam < lam₁ → ∀ n ≥ n₀ lam, p (lam, n) := by
  rw [criticalLimit, eventually_curry_iff, eventually_nhdsWithin_iff]
  constructor
  · intro h
    obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 h
    have key : ∀ lam, ∃ n₀ : ℕ+, criticalMass ε g < lam → lam < u → ∀ n ≥ n₀, p (lam, n) := by
      intro lam
      by_cases hl : criticalMass ε g < lam ∧ lam < u
      · obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hsub ⟨hlu.1.trans hl.1, hl.2⟩ hl.1)
        exact ⟨n₀, fun _ _ => hn₀⟩
      · exact ⟨1, fun h1 h2 => (hl ⟨h1, h2⟩).elim⟩
    choose n₀ hn₀ using key
    exact ⟨u, hlu.2, n₀, hn₀⟩
  · rintro ⟨lam₁, h1, n₀, h⟩
    filter_upwards [Iio_mem_nhds h1] with lam hlt hgt
    exact eventually_atTop.2 ⟨n₀ lam, h lam hgt hlt⟩

/-! ### The mobility -/

/-- `𝔼[φ(0,Q) φ(t,Q)]` with `φ(t,Q) = ∑_{x ∈ Q} φ(t,x)` (lines 355, 366). -/
def blockCorr (φ : ℝ≥0 → Ω → Field) (P : Measure Ω) (Q : Finset Site) (t : ℝ) : ℝ :=
  observableCorr φ P (fun ψ => ∑ x ∈ Q, ψ x) (fun ψ => ∑ x ∈ Q, ψ x) t

/-- The number under the limit in (e.mobility), line 366:
`κ |𝒬_n|⁻¹ ∫₀^∞ e^{-κt} (−∂ₜ 𝔼[φ(0,𝒬_n) φ(t,𝒬_n)]) dt`, with `𝒬_n = [-n,n]³ ∩ ℤ³`. -/
def mobilityRatio (φ : ℝ≥0 → Ω → Field) (P : Measure Ω) (κ : ℝ) (n : ℕ) : ℝ :=
  κ / (box n).card * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-κ * t) * -deriv (blockCorr φ P (box n)) t

/-- The mobility `1/a(κ)` at the rate `κ` (e.mobility, line 366): the limit of `mobilityRatio φ P κ n` as `n → ∞`. -/
def dynMobility (φ : ℝ≥0 → Ω → Field) (P : Measure Ω) (κ : ℝ) : ℝ :=
  limUnder atTop (mobilityRatio φ P κ)

/-- The inverse mobility `a(κ)` (e.mobility, line 366). -/
def invMobility (φ : ℝ≥0 → Ω → Field) (P : Measure Ω) (κ : ℝ) : ℝ :=
  (dynMobility φ P κ)⁻¹

/-- The length `L(κ) = (κ a(κ))^{-1/α}` that relaxes at the rate `κ` (e.length, line 374). -/
def relaxLength (ε : ℝ) (φ : ℝ≥0 → Ω → Field) (P : Measure Ω) (κ : ℝ) : ℝ :=
  (κ * invMobility φ P κ) ^ (-1 / alphaExp ε)

/-- The last claim of Theorem F (lines 364–369) for a process `φ` and a rate `κ`, with the conditions that make the formula
(e.mobility) literal: the products `φ(0,x) φ(t,y)` are integrable, the correlations of the cubes are differentiable at every `t > 0`, the
integrals over `t` converge, the limit exists, and `0 < 1/a(κ) ≤ 1`. -/
structure HasMobility (φ : ℝ≥0 → Ω → Field) (P : Measure Ω) (κ : ℝ) : Prop where
  integrable : ∀ (t : ℝ≥0) (x y : Site), Integrable (fun ω => φ 0 ω x * φ t ω y) P
  differentiableAt : ∀ (n : ℕ) (t : ℝ), 0 < t → DifferentiableAt ℝ (blockCorr φ P (box n)) t
  integrableOn : ∀ n : ℕ, IntegrableOn (fun t => Real.exp (-κ * t) * -deriv (blockCorr φ P (box n)) t) (Set.Ioi 0)
  tendsto : Tendsto (mobilityRatio φ P κ) atTop (𝓝 (dynMobility φ P κ))
  pos : 0 < dynMobility φ P κ
  le_one : dynMobility φ P κ ≤ 1

/-- Check: `L(κ)^{-α} = κ a(κ)` (line 374), so that `κ` is the rate `L(κ)^{-α}/a(κ)`. -/
theorem HasMobility.relaxLength_rpow {φ : ℝ≥0 → Ω → Field} {P : Measure Ω} {κ ε : ℝ} (h : HasMobility φ P κ) (hκ : 0 < κ)
    (hε : 0 ≤ ε) : relaxLength ε φ P κ ^ (-alphaExp ε) = κ * invMobility φ P κ := by
  have hα : alphaExp ε ≠ 0 := by unfold alphaExp; positivity
  have h0 : 0 ≤ κ * invMobility φ P κ := mul_nonneg hκ.le (inv_nonneg.2 h.pos.le)
  rw [relaxLength, ← Real.rpow_mul h0, div_mul_eq_mul_div, neg_mul_neg, one_mul, div_self hα, Real.rpow_one]

end Phi44Eps
