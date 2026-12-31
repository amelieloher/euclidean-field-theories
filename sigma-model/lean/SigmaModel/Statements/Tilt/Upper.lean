module

public import SigmaModel.Defs.Tilt.Profile
public import SigmaModel.Statements.Entropy.Analytic
public import SigmaModel.Statements.Entropy.Stable
public import SigmaModel.Statements.Excess.Bands

/-!
# l.tilt.upper, u.tilt.cumulantdiam, u.tilt.cumulantsum, u.tilt.realremainder
P2:L5232–5283. The reference microscopic side is m L^J, and the block
side L^J lies between two fixed multiples of rBeta. The uniform moment
bounds are the input from p.cal.scalar (P2:L5251).
-/

@[expose] public section

open MeasureTheory SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel

/-- The arithmetic microscopic averages at fixed reversed level j.
This relation reads the formula P2:L4820–4824 on the legal regular grids. -/
def Tilt.MicroscopicRead (n L J m j : ℕ) (β : ℝ)
    (X : Config (Site (m*L^J) (m*L^J)) n → Site (m*L^j) (m*L^j) → Amb n) : Prop :=
  ∀ q z, X q z = (β ^ spinNu n 1 / ((L^(J-j) : ℕ) : ℝ)^2) •
    ∑ y ∈ square (placed L (J-j) z (0 : Site 0 0)) (L^(J-j)), (q y : Amb n)

/-- Uniform mixed cumulants on fixed offsets, with repetitions indexed by
Fin p. The geometric band cut uses the actual reference microscopic period.
P2:L5247–5254. -/
def TiltCumulantDiameter.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ β₀ : ℝ, 1 ≤ β₀ ∧
  ∀ L : ℕ, 2 ≤ L → ∀ (a b : ℝ), 0 < a → 0 < b →
  ∀ (M : ℕ → ℝ) (j : ℕ) (A : Finset (Site 0 0))
    (U : ℝ) (p : ℕ), 0 ≤ U → 1 ≤ p →
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
  ∀ u : A × Fin n → ℂ, (∀ a, ‖u a‖ ≤ U) →
  ∀ (β : ℝ), β₀ ≤ β → ∀ J ≥ j, a * rBeta n β ≤ (L^J : ℕ) →
    (L^J : ℝ) ≤ b * rBeta n β →
  ∀ m : ℕ, 3 ≤ m → ∀ [NeZero (m*L^J)] [NeZero (m*L^j)] [NeZero m],
  ∀ X, Tilt.MicroscopicRead n L J m j β X →
    let P := torusLaw β (m*L^J) (m*L^J) n
    (∀ z k, Integrable (fun q => ‖X q z‖ ^ k) P ∧
      (∫ q, ‖X q z‖ ^ k ∂P) ≤ M k) →
    ∀ x : Fin p → Site m m,
      ‖Bg.jointCumulant P (fun i => complexTest L j A X u (x i))‖ ≤
        C * Real.exp (-c * (⨆ i : Fin p, ⨆ k : Fin p, (siteDist (x i) (x k) : ℝ)))

/-- Sum over separated sets, including the empty set and the order-one
case (P2:L5255–5259). The same moment input as the diameter bound is used. -/
def TiltCumulantSum.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ β₀ : ℝ, 1 ≤ β₀ ∧
  ∀ L : ℕ, 2 ≤ L → ∀ (a b : ℝ), 0 < a → 0 < b →
  ∀ (M : ℕ → ℝ) (j : ℕ) (A : Finset (Site 0 0))
    (U : ℝ) (p : ℕ), 0 ≤ U → 1 ≤ p →
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
  ∀ u : A × Fin n → ℂ, (∀ a, ‖u a‖ ≤ U) →
  ∀ (β : ℝ), β₀ ≤ β → ∀ J ≥ j, a * rBeta n β ≤ (L^J : ℕ) →
    (L^J : ℝ) ≤ b * rBeta n β →
  ∀ m : ℕ, 3 ≤ m → ∀ [NeZero (m*L^J)] [NeZero (m*L^j)] [NeZero m],
  ∀ X, Tilt.MicroscopicRead n L J m j β X →
    let P := torusLaw β (m*L^J) (m*L^J) n
    (∀ z k, Integrable (fun q => ‖X q z‖ ^ k) P ∧
      (∫ q, ‖X q z‖ ^ k ∂P) ≤ M k) →
    ∀ (I : Finset (Site m m)) (s : ℝ), 0 ≤ s →
      (∀ x ∈ I, ∀ y ∈ I, x ≠ y → s ≤ siteDist x y) →
      let Z := complexTest L j A X u
      ‖Bg.jointCumulant P (fun _ : Fin p => fun q => ∑ x ∈ I, Z x q) -
        ∑ x ∈ I, Bg.jointCumulant P (fun _ : Fin p => Z x)‖ ≤
          C * I.card * Real.exp (-c*s)

/-- Axial sub-Gaussian bound P2:L5276–5279 for nonnegative weights.
Here Y is an actual linear magnetic test on the microscopic spins. -/
def TiltAxialBound.Stmt : Prop :=
  ∀ (n R : ℕ), 3 ≤ n → 3 ≤ R → ∀ [NeZero R],
  ∀ β : ℝ, 0 ≤ β → ∀ (e : Sph n) (w : Site R R → ℝ), (∀ x, 0 ≤ w x) →
    let P := torusLaw β R R n
    let Y := fun q : Config (Site R R) n =>
      ∑ x, w x * inner ℝ (e : Amb n) (q x : Amb n)
    ∀ t : ℝ, Real.log (∫ q, Real.exp (t * Y q) ∂P) ≤
      t^2 * ProbabilityTheory.variance Y P / 2

/-- Extensive upper cumulant expansion P2:L5233–5241.
Constants precede beta, period, anchor set, separation and t. -/
def TiltMicroscopicUpper.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ β₀ : ℝ, 1 ≤ β₀ ∧
  ∀ L : ℕ, 2 ≤ L → ∀ (a b : ℝ), 0 < a → 0 < b →
  ∀ (M : ℕ → ℝ) (j : ℕ) (A : Finset (Site 0 0)), A.Nonempty →
  ∀ (u : A × Fin n → ℝ), AdmissibleProfile u → ∀ p : ℕ, 1 ≤ p →
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
  ∀ (β : ℝ), β₀ ≤ β → ∀ J ≥ j, a * rBeta n β ≤ (L^J : ℕ) →
    (L^J : ℝ) ≤ b * rBeta n β →
  ∀ m : ℕ, 3 ≤ m → ∀ [NeZero (m*L^J)] [NeZero (m*L^j)] [NeZero m],
  ∀ X, Tilt.MicroscopicRead n L J m j β X →
    let P := torusLaw β (m*L^J) (m*L^J) n
    (∀ z k, Integrable (fun q => ‖X q z‖ ^ k) P ∧
      (∫ q, ‖X q z‖ ^ k ∂P) ≤ M k) →
    ∀ (I : Finset (Site m m)) (s t : ℝ), 0 ≤ s → 0 < t → t ≤ 1 →
      (∀ x ∈ I, ∀ y ∈ I, x ≠ y → s ≤ siteDist x y) →
      let Z := test L j A X u
      Real.log (∫ q, Real.exp (t * ∑ x ∈ I, Z x q) ∂P) ≤
        (∑ x ∈ I, ∑ k ∈ Finset.Icc 1 p,
          t^k / (k.factorial : ℝ) * Bg.jointCumulant P (fun _ : Fin k => Z x)) +
        C * I.card * (t^(p+1) + Real.exp (-c*s))

/-- Separated-set MGF on the actual reference experiment, P2:L5232–5241.
The microscopic version supplies the estimate after projecting to q;
p.cal.scalar supplies its fixed-order moment input. -/
def TiltUpper.Stmt : Prop :=
  Tilt.ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ j : ℕ,
    ∀ A : Finset (Site 0 0), A.Nonempty →
    ∀ u : (n : ℕ) → A × Fin n → ℝ, AdmissibleProfile (u r.n) →
    ∀ p : ℕ, 1 ≤ p → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (s : Compact.Schedule) (hs : s.Valid) (D : Stiff.Chain s hs), s.H = H →
    ∀ E : Cal.Reference D true, E.Valid r → ∀ hj : j ≤ s.J,
    ∀ (I : Finset (s.LevelSite true (Fin.last s.J))) (sep t : ℝ),
      0 ≤ sep → 0 < t → t ≤ 1 →
      (∀ x ∈ I, ∀ y ∈ I, x ≠ y → sep ≤ siteDist x y) →
      let Z := runTest hs j hj A (u s.n)
      Real.log (∫ z, Real.exp (t * ∑ x ∈ I, Z x z) ∂E.P) ≤
        (∑ x ∈ I, ∑ k ∈ Finset.Icc 1 p,
          t^k/(k.factorial : ℝ) * Bg.jointCumulant E.P (fun _ : Fin k => Z x)) +
        C*I.card*(t^(p+1)+Real.exp (-c*sep))

end SigmaModel



