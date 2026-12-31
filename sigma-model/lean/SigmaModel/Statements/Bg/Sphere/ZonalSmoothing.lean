module

public import SigmaModel.Statements.Bg.Sphere.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# b.zonal-smoothing

l.spin.action smooths on the active support with one signed dilation per summand
(L3254–3260, L3275–3285). The estimates below cover the derivative cost for
bounded tests, commutation through the six controlled derivatives, the density
ratio when comparing tests in Lp, and cancellation in the dilation parameter.
Freeze all inactive sites before applying them.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace SigmaModel.Bg

noncomputable section

/-- Graph chart profile with the inverse of the area Jacobian. The smooth angular
cutoff is one throughout the positive chart support when (0<ε≤1/2). -/
def zonalProfile {n : ℕ} (ε : ℝ) (e q : Sph n) : ℝ :=
  let h := inner ℝ (e : Amb n) (q : Amb n)
  Real.smoothTransition (4 * h - 2) * h *
    expNegInvGlue (1 - ‖spinProj (e : Amb n) (q : Amb n)‖ ^ 2 / ε ^ 2)

/-- Normalize the chart profile at the pole (e). -/
def zonalDensity {n : ℕ} (ε : ℝ) (e q : Sph n) : ℝ :=
  zonalProfile ε e q / ∫ v, zonalProfile ε e v ∂sphUnif n

/-- Independently smooth the finitely many free spins at the same radius. -/
def zonalAverage {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (ε : ℝ) (F : Config ι n → E) (q : Config ι n) : E :=
  ∫ v, (∏ x, zonalDensity ε (q x) (v x)) • F v ∂productUnif ι n

/-- Normalization, symmetry and chord support. The positive-radius premise comes
from (ε=b^{-4}) with large (b) at L3277. The dimension may be one, when the
kernel at these radii is the point mass at its pole. -/
def ZonalDensity.Stmt : Prop :=
  ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    ∀ e : Sph n,
      0 < (∫ v, zonalProfile ε e v ∂sphUnif n) ∧
      Integrable (zonalDensity ε e) (sphUnif n) ∧
      (∫ v, zonalDensity ε e v ∂sphUnif n) = 1 ∧
      ∀ q : Sph n,
        0 ≤ zonalDensity ε e q ∧ zonalDensity ε e q = zonalDensity ε q e ∧
        (2 * ε < dist e q → zonalDensity ε e q = 0) ∧
        ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n,
          zonalDensity ε (rotSpin g e) (rotSpin g q) = zonalDensity ε e q

/-- Smoothing has degree (r) cost (C_r ε^{-r}), with unit generators
and (C_r) depending only on (n,r). The bound is independent of the support
size and of the target Banach space. Boundedness and strong measurability of
the test give all defining Bochner integrals. -/
def ZonalSmoothing.Stmt : Prop :=
  ∀ n : ℕ, 0 < n → ∃ C : ℕ → ℝ, (∀ r, 0 < C r) ∧
    ∀ {ι E : Type*} [Fintype ι] [DecidableEq ι]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (ε M : ℝ) (F : Config ι n → E),
      0 < ε → ε ≤ 1 / 2 → 0 ≤ M → StronglyMeasurable F → (∀ q, ‖F q‖ ≤ M) →
      ∃ G : (ι → Amb n) → E, ContDiff ℝ ∞ G ∧
        (∀ q, G (ambientConfig q) = zonalAverage ε F q) ∧
        ∀ (w : List (ι × (Amb n →L[ℝ] Amb n))),
          (∀ a ∈ w, SpinSkew a.2 ∧ ‖a.2‖ ≤ 1) →
          ∀ q : Config ι n, ‖rotWord w G (ambientConfig q)‖ ≤ C w.length * M / ε ^ w.length

/-- Rotating the pole and integration variable together commutes with each
derivative at L3280. Smooth tests and their derivatives are integrable on the
compact spin product. -/
def ZonalSmoothingCommutes.Stmt : Prop :=
  ∀ n : ℕ, 0 < n →
    ∀ {ι E : Type*} [Fintype ι] [DecidableEq ι]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (ε : ℝ) (k : ℕ) (F G : (ι → Amb n) → E),
      0 < ε → ε ≤ 1 / 2 → ContDiff ℝ k F → ContDiff ℝ k G →
      (∀ q, G (ambientConfig q) = zonalAverage ε (F ∘ ambientConfig) q) →
      ∀ (w : List (ι × (Amb n →L[ℝ] Amb n))), w.length ≤ k → (∀ a ∈ w, SpinSkew a.2) →
        ∀ q : Config ι n, rotWord w G (ambientConfig q) =
          zonalAverage ε (rotWord w F ∘ ambientConfig) q

/-- The differentiated average transfers an Lp error under a local density-ratio
bound. (K) comes from L3282, (C) depends only on (n,r), and (pge1).
The integrands are products of the integrable weight and bounded tests on the
compact configuration space. -/
def ZonalSmoothingWeighted.Stmt : Prop :=
  ∀ n : ℕ, 0 < n → ∀ r : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ {ι E : Type*} [Fintype ι] [DecidableEq ι]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (ε p K : ℝ) (u : Config ι n → ℝ) (F : Config ι n → E) (G : (ι → Amb n) → E),
      0 < ε → ε ≤ 1 / 2 → 1 ≤ p → 1 ≤ K →
      Integrable u (productUnif ι n) → (∀ q, 0 ≤ u q) →
      (∀ q v, (∀ x, dist (q x) (v x) ≤ 2 * ε) → u q ≤ K * u v) →
      StronglyMeasurable F → (∃ M : ℝ, ∀ q, ‖F q‖ ≤ M) → ContDiff ℝ ∞ G →
      (∀ q, G (ambientConfig q) = zonalAverage ε F q) →
      ∀ (w : List (ι × (Amb n →L[ℝ] Amb n))), w.length = r →
        (∀ a ∈ w, SpinSkew a.2 ∧ ‖a.2‖ ≤ 1) →
        (∫ q, u q * ‖rotWord w G (ambientConfig q)‖ ^ p ∂productUnif ι n) ≤
          (C / ε ^ r) ^ p * K * ∫ q, u q * ‖F q‖ ^ p ∂productUnif ι n

/-- Coefficients of evaluation at zero by interpolation at distinct positive nodes.
L3277–3279 allows any (m+1) such nodes. The explicit Lagrange formula and
`Lagrange.eq_interpolate` give existence. -/
def SignedDilations.Stmt : Prop :=
  ∀ (m : ℕ) (t : Fin (m + 1) → ℝ), Function.Injective t →
    ∃ c : Fin (m + 1) → ℝ, ∀ h ≤ m, (∑ a, c a * t a ^ h) = if h = 0 then 1 else 0

/-- Signed dilation cancels through order m, with C depending only on n and m.
Only test derivatives in the shifted patch are used. The cardinality power
counts choices of sites in the one-parameter Taylor derivative at L3282–3285.
The same estimate is applied after commuting one rotation derivative. -/
def ZonalDilationError.Stmt : Prop :=
  ∀ (n m : ℕ), 0 < n → ∃ C : ℝ, 0 < C ∧
    ∀ {ι E : Type*} [Fintype ι] [DecidableEq ι]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (t c : Fin (m + 1) → ℝ) (ε M : ℝ)
      (F : (ι → Amb n) → E) (q : Config ι n),
      (∀ a, 0 < t a ∧ t a ≤ 1) →
      (∀ h ≤ m, (∑ a, c a * t a ^ h) = if h = 0 then 1 else 0) →
      0 < ε → ε ≤ 1 / 2 → 0 ≤ M → ContDiff ℝ ∞ F →
      (∀ v : Config ι n, (∀ x, dist (q x) (v x) ≤ 2 * ε) →
        ∀ (w : List (ι × (Amb n →L[ℝ] Amb n))), w.length ≤ m + 1 →
          (∀ a ∈ w, SpinSkew a.2 ∧ ‖a.2‖ ≤ 1) → ‖rotWord w F (ambientConfig v)‖ ≤ M) →
      ‖(∑ a, c a • zonalAverage (ε * t a) (F ∘ ambientConfig) q) - F (ambientConfig q)‖ ≤
        C * (∑ a, |c a|) * (1 + (Fintype.card ι : ℝ)) ^ (m + 1) * M * ε ^ (m + 1)

end

end SigmaModel.Bg
