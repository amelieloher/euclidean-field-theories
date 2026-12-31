module

public import Phi44Eps.Defs.S5.Moments

/-!
# Background: correlation inequalities for general spins (survey rows F4, F9, F14)

General theorems on finite products of single-spin measures on `ℝ`, cited in `paper/phi44eps.tex` at lines 782 (Griffiths), 917 (FKG) and 2397 (two copies). They hold for signs
and for quartic spins at once, so the statements of Section 5 (`CorrelationInequalities.partGriffiths`, `ArbitraryField.partMonotone`, `NonnegativeField`) follow without an
approximation by blocks of signs: take `ρ x = singleSpin g b`, whose product measure with the weight `exp (ferroExponent J h φ)` is `ferroMeasure g b J h`.

The index set `X` is any finite type, and the single-spin measures `ρ x` may differ from site to site.
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal

namespace Phi44Eps

/-- **The four functions theorem on `ℝ^X`** (F9; Ahlswede–Daykin, in the form of Preston and Holley). If `a(φ) b(ψ) ≤ c(φ ∧ ψ) d(φ ∨ ψ)` for all `φ`, `ψ`, then
`∫a ∫b ≤ ∫c ∫d` for every product of `σ`-finite measures. The functions may take the value `∞`.

Used for `ProductFKG`. Route: induction on the number of sites; Tonelli. For one site symmetrise `∬ a(s) b(t)` in `s < t`: with `P = c(s)d(t)`, `Q = c(t)d(s)`, `A = a(s)b(t)`,
`B = a(t)b(s)` one has `A ≤ P`, `B ≤ P`, `AB ≤ PQ`, hence `A + B ≤ P + Q`; the diagonal is the case `s = t`. The marginals of the four functions satisfy the hypothesis again.
Port: phi44 `Proofs/S9/FKG*`. Size 400. -/
def ProductFourFunctions.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (ρ : X → Measure ℝ) [∀ x, SigmaFinite (ρ x)] (a b c d : (X → ℝ) → ℝ≥0∞),
    Measurable a → Measurable b → Measurable c → Measurable d → (∀ φ ψ, a φ * b ψ ≤ c (φ ⊓ ψ) * d (φ ⊔ ψ)) →
      (∫⁻ φ, a φ ∂Measure.pi ρ) * ∫⁻ φ, b φ ∂Measure.pi ρ ≤ (∫⁻ φ, c φ ∂Measure.pi ρ) * ∫⁻ φ, d φ ∂Measure.pi ρ

/-- **The inequality FKG for a log-supermodular weight** (F9; used in Lemma 5.5(i), line 917, for functions in `L²`). `∫F₁w ∫F₂w ≤ ∫w ∫F₁F₂w` for nondecreasing `F₁`, `F₂` as
soon as the four integrals exist. For `F₁, F₂ ∈ L²` of a probability measure with the density `w/∫w` this is `cov(F₁,F₂) ≥ 0`.

The weight `exp (ferroExponent J h φ)` of a ferromagnet is log-supermodular in every field: `(φ∧ψ)(x)(φ∧ψ)(y) + (φ∨ψ)(x)(φ∨ψ)(y) ≥ φ(x)φ(y) + ψ(x)ψ(y)`, with equality for `x = y`.
Route: for bounded `F_i` add constants, so that `F_i ≥ 0`, and apply `ProductFourFunctions` to `F₁w, F₂w, w, F₁F₂w`; then truncate at `±K` (monotone), with dominated convergence.
Uses `ProductFourFunctions`. Size 250. -/
def ProductFKG.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (ρ : X → Measure ℝ) [∀ x, SigmaFinite (ρ x)] (w F₁ F₂ : (X → ℝ) → ℝ),
    Measurable w → (∀ φ, 0 ≤ w φ) → (∀ φ ψ, w φ * w ψ ≤ w (φ ⊓ ψ) * w (φ ⊔ ψ)) →
    Measurable F₁ → Measurable F₂ → Monotone F₁ → Monotone F₂ →
    Integrable w (Measure.pi ρ) → Integrable (fun φ => F₁ φ * w φ) (Measure.pi ρ) → Integrable (fun φ => F₂ φ * w φ) (Measure.pi ρ) →
    Integrable (fun φ => F₁ φ * F₂ φ * w φ) (Measure.pi ρ) →
      (∫ φ, F₁ φ * w φ ∂Measure.pi ρ) * ∫ φ, F₂ φ * w φ ∂Measure.pi ρ ≤ (∫ φ, w φ ∂Measure.pi ρ) * ∫ φ, F₁ φ * F₂ φ * w φ ∂Measure.pi ρ

section Even

variable {X : Type*} [Fintype X]

/-- The weight `exp (½⟨φ,Jφ⟩ + ⟨h,φ⟩)` has moments of all orders for the product of the single-spin measures `ρ x`. -/
def HasSpinMoments (ρ : X → Measure ℝ) (J : Matrix X X ℝ) (h : X → ℝ) : Prop :=
  ∀ (m : ℕ) (x : Fin m → X), Integrable (fun φ : X → ℝ => (∏ i, φ (x i)) * Real.exp (ferroExponent J h φ)) (Measure.pi ρ)

/-- Each single-spin measure is invariant under `s ↦ -s`. -/
def IsEvenSpin (ρ : X → Measure ℝ) : Prop := ∀ x, (ρ x).map (fun s => -s) = ρ x

end Even

/-- **Ginibre's inequality** (F4, F14). For two independent copies `φ, ψ` of a ferromagnet with even single-spin measures, in a field `h ≥ 0`, the mean of a product of factors
`φ(x)+ψ(x)` and `φ(y)-ψ(y)` is nonnegative. Used for `EvenSpinGriffiths` and for `𝒯_{ij}[f] ≥ 0` in the proof of Lemma 8.2 (lines 2397–2405) and of Lemma 13.4 (line 4902),
where `f` is a monomial in even powers of `φ_±(a) = (φ(a) ± ψ(a))/√2`. Applied to the sites other than `0` it gives the coefficients `c_ij ≥ 0` in (e.magn.onesite) and the
inequality of Cauchy and Schwarz in lines 2431–2434.

Route: `⟨φ,Jφ⟩ + ⟨ψ,Jψ⟩ = ½∑ J(x,y)[(φ+ψ)(x)(φ+ψ)(y) + (φ-ψ)(x)(φ-ψ)(y)]`, so the off-diagonal part of the exponent and `⟨h,φ+ψ⟩` are polynomials in `φ±ψ` with nonnegative
coefficients. Expand the exponential. The integral factorises over the sites, with the even measure `e^{J(x,x)s²/2}ρ(ds)` at `x`, and
`∬(s+t)^m(s-t)^n` is zero unless `m` and `n` are both even (exchange `s` and `t`; change both signs). The expansion converges absolutely: since `ρ` is even, the integrability with `J`, `h`
gives that with `|φ|`, `|ψ|`. Port: V1 `Griffiths/Tilt`, `Griffiths/Symmetry`, `Griffiths/Polynomial` (one even measure for all sites). Size 500. -/
def GinibreInequality.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (ρ : X → Measure ℝ) [∀ x, SigmaFinite (ρ x)] (J : Matrix X X ℝ) (h : X → ℝ),
    IsEvenSpin ρ → IsFerromagnetic J → (∀ x, 0 ≤ h x) → HasSpinMoments ρ J h →
    ∀ (m n : ℕ) (x : Fin m → X) (y : Fin n → X),
      let G : (X → ℝ) × (X → ℝ) → ℝ := fun ψ =>
        (∏ i, (ψ.1 (x i) + ψ.2 (x i))) * (∏ j, (ψ.1 (y j) - ψ.2 (y j))) * (Real.exp (ferroExponent J h ψ.1) * Real.exp (ferroExponent J h ψ.2))
      Integrable G ((Measure.pi ρ).prod (Measure.pi ρ)) ∧ 0 ≤ ∫ ψ, G ψ ∂(Measure.pi ρ).prod (Measure.pi ρ)

/-- **The inequalities of Griffiths for even spins** (F4; Lemma 5.1, lines 782–784, and line 958 for `h ≥ 0`). The moments are nonnegative, and products of spins are positively
correlated, for every ferromagnet with even single-spin measures in a field `h ≥ 0`. The entries on the diagonal of `J` are arbitrary.

It gives `GriffithsInequalities (ferroLaw g b J h)`. The monotonicity in `J` and `h` follows with `FerroLawDerivative`: the derivative of a moment in `J(x,y)` or `h(x)` is a covariance of
products. (The monotonicity in `b` of the Ising model is that in the couplings of the signs `φ/√b`.)

Route: the first claim is the same expansion for one copy. For the second, twice the difference of the two sides is the mean of `(φ^A - ψ^A)(φ^B - ψ^B)` for two copies, and with
`φ = ½((φ+ψ)+(φ-ψ))`, `ψ = ½((φ+ψ)-(φ-ψ))` both factors are polynomials in `φ±ψ` with nonnegative coefficients. Uses `GinibreInequality`. Size 300. -/
def EvenSpinGriffiths.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (ρ : X → Measure ℝ) [∀ x, SigmaFinite (ρ x)] (J : Matrix X X ℝ) (h : X → ℝ),
    IsEvenSpin ρ → IsFerromagnetic J → (∀ x, 0 ≤ h x) → HasSpinMoments ρ J h →
    ∀ (m n : ℕ) (x : Fin m → X) (y : Fin n → X),
      let I : ((X → ℝ) → ℝ) → ℝ := fun F => ∫ φ, F φ * Real.exp (ferroExponent J h φ) ∂Measure.pi ρ
      0 ≤ I (fun φ => ∏ i, φ (x i)) ∧
      I (fun φ => ∏ i, φ (x i)) * I (fun φ => ∏ j, φ (y j)) ≤ I (fun _ => 1) * I fun φ => (∏ i, φ (x i)) * ∏ j, φ (y j)

/-! ### Checks -/

/-- The single-spin measures of the paper are even. -/
theorem isEvenSpin_singleSpin {X : Type*} (g : ℝ≥0∞) (b : ℝ) : IsEvenSpin fun _ : X => singleSpin g b := by
  intro _
  have hm : Measurable fun s : ℝ => -s := measurable_neg
  unfold singleSpin
  split_ifs with hg
  · simp only [Measure.map_add _ _ hm, Measure.map_dirac' hm, neg_neg]
    exact add_comm _ _
  · ext s hs
    have hF : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (-(g.toReal / 4 * x ^ 4))) := by fun_prop
    rw [Measure.map_apply hm hs, withDensity_apply _ (hm hs), withDensity_apply _ hs, ← lintegral_indicator (hm hs), ← lintegral_indicator hs,
      ← lintegral_neg_eq_self]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ s <;> simp [Set.indicator, hx, Even.neg_pow (by decide : Even 4)]

end Phi44Eps
