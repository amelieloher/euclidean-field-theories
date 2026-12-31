module

public import SigmaModel.Statements.Bg.Gauss2.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# b.hist.nonnegative-jet, b.hist.mixed-product, b.grad.score
P2:L2110–2114, L2213–2227, L2293–2299, L3141–3145, L3529–3534.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal ContDiff

namespace SigmaModel

/-- Taylor on a complete geodesic, with a bound on the second derivative. -/
def ProbNonnegativeJet.Stmt : Prop :=
  ∀ (a : ℝ → ℝ) (K : ℝ), 0 ≤ K → ContDiff ℝ 2 a →
    (∀ t, 0 ≤ a t) → (∀ t, |deriv (deriv a) t| ≤ K) →
    ∀ t, |deriv a t| ^ 2 ≤ 2 * K * a t

/-- Mixed derivatives with distinct labels, which can correspond to repeated directions. -/
noncomputable def probMixedJet {J : Type*} [LinearOrder J] [Fintype J]
    (s : Finset J) (f : (J → ℝ) → ℝ) (x : J → ℝ) : ℝ :=
  iteratedFDeriv ℝ s.card f x (fun i => Pi.single (s.orderEmbOfFin rfl i) 1)

/-- The partition polynomial of the normalized jets of a positive function. -/
noncomputable def probLogJet {J : Type*} [DecidableEq J]
    (s : Finset J) (z : Finset J → ℝ) : ℝ :=
  ∑ π : Finpartition s, (-1 : ℝ) ^ (π.parts.card - 1) *
    ((π.parts.card - 1).factorial : ℝ) * ∏ b ∈ π.parts, z b

/-- Differentiating a finite product assigns each label to exactly one factor.
P2:L2220–2227. -/
def ProbMixedProduct.Stmt : Prop :=
  ∀ (J I : Type*) [Fintype J] [LinearOrder J] [Fintype I] [DecidableEq I]
    (s : Finset J) (f : I → (J → ℝ) → ℝ) (x : J → ℝ),
    (∀ i, ContDiffAt ℝ s.card (f i) x) →
    probMixedJet s (fun y => ∏ i, f i y) x =
      ∑ a : (s → I), ∏ i, probMixedJet
        (s.filter fun j => ∃ h : j ∈ s, a ⟨j, h⟩ = i) (f i) x

/-- Exponential partition formula, including the empty derivative.
P2:L2223–2226. -/
def ProbMixedExp.Stmt : Prop :=
  ∀ (J : Type*) [Fintype J] [LinearOrder J] (s : Finset J)
    (f : (J → ℝ) → ℝ) (x : J → ℝ), ContDiffAt ℝ s.card f x →
    probMixedJet s (Real.exp ∘ f) x =
      Real.exp (f x) * ∑ π : Finpartition s, ∏ b ∈ π.parts, probMixedJet b f x

/-- Logarithmic derivative and polynomial in the normalized subjets, on the
positive neighbourhood guaranteed by continuity. P2:L2293–2296. -/
def ProbMixedLog.Stmt : Prop :=
  ∀ (J : Type*) [Fintype J] [LinearOrder J] (s : Finset J)
    (f : (J → ℝ) → ℝ) (x : J → ℝ),
    s.Nonempty → ContDiffAt ℝ s.card f x → 0 < f x →
    probMixedJet s (Real.log ∘ f) x =
      probLogJet s (fun b => probMixedJet b f x / f x)

/-- Exact cancellation when normalized subjets factor across two nonempty groups.
P2:L2297. This is a polynomial identity, including arbitrary formal subjets. -/
def ProbLogJetCancellation.Stmt : Prop :=
  ∀ (J : Type*) [DecidableEq J] (s a b : Finset J) (z : Finset J → ℝ),
    Disjoint a b → a.Nonempty → b.Nonempty → a ∪ b = s → z ∅ = 1 →
    (∀ t ⊆ s, z t = z (t ∩ a) * z (t ∩ b)) →
    probLogJet s z = 0

/-- The log polynomial is uniformly Lipschitz on bounded boxes for a fixed
number of derivative labels. P2:L2297–2299. -/
def ProbLogJetLipschitz.Stmt : Prop :=
  ∀ (m : ℕ) (B : ℝ), 0 ≤ B → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (s : Finset (Fin m)) (z z' : Finset (Fin m) → ℝ) (δ : ℝ), 0 ≤ δ →
      (∀ t ⊆ s, |z t| ≤ B ∧ |z' t| ≤ B ∧ |z t - z' t| ≤ δ) →
      |probLogJet s z - probLogJet s z'| ≤ C * δ

/-- Parameter differentiation of a normalized nonnegative density. The derivative
envelopes apply to both density and unnormalized test. At zero weight the
derivative vanishes, so the score is taken to be zero there. P2:L3534. -/
def ProbNormalizedScore.Stmt : Prop :=
  ∀ (X : Type*) [MeasurableSpace X] (ν : Measure X) [SigmaFinite ν]
    (w f dw df : ℝ → X → ℝ) (t r B : ℝ) (g h : X → ℝ),
    0 < r → 0 ≤ B →
    (∀ u, Measurable (w u) ∧ Measurable (f u) ∧ Measurable (dw u) ∧ Measurable (df u)) →
    (∀ u, |u - t| < r → ∀ x, 0 ≤ w u x ∧ |f u x| ≤ B) →
    Integrable (w t) ν → 0 < (∫ x, w t x ∂ν) →
    Integrable g ν → Integrable h ν →
    (∀ u, |u - t| < r → ∀ x,
      HasDerivAt (fun v => w v x) (dw u x) u ∧
      HasDerivAt (fun v => f v x) (df u x) u ∧
      |dw u x| ≤ g x ∧
      |df u x * w u x + f u x * dw u x| ≤ h x) →
    let μ := fun u => normalize (ν.withDensity fun x => ENNReal.ofReal (w u x))
    let score := fun x => dw t x / w t x
    IsProbabilityMeasure (μ t) ∧ Integrable score (μ t) ∧ Integrable (df t) (μ t) ∧
      HasDerivAt (fun u => ∫ x, f u x ∂μ u)
        ((∫ x, df t x ∂μ t) + covariance score (f t) (μ t)) t

end SigmaModel
