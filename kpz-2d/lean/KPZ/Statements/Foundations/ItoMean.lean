module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Independence.Basic

/-!
# Itô's formula for expectations in finitely many variables

Used for the Helffer–Sjöstrand equation (2.4): "apply Itô's formula to `⟨DΦ(H_t), J_{0,t}a⟩`"
(Step 4 of the proof of Proposition 5.1), where `Φ` depends on finitely many Fourier coefficients.
Only the expectation is needed, so no stochastic integral appears.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Topology

namespace KPZ.Foundations

/-- **Itô's formula for expectations.** Let `X_t ∈ ℝ^m`, `t ∈ [0, T]`, satisfy
`X_t = X_s + G + ∫_s^t D_q dq` for `s < t`, where `G = G_{s,t}` is independent of `X_s`, has mean
zero, covariance `(t - s)S` and `E|G|^{2p} ≤ C_p (t - s)^p`. Suppose that all moments of `X_t` and
`D_t` are bounded on `[0, T]` and that `t ↦ D_t` is continuous in `L²`. If `ψ` is `C³` with
derivatives of order at most three of polynomial growth, then `t ↦ E[ψ(X_t)]` is differentiable on
`[0, T]`, one-sided at the ends, with derivative
`E[Dψ(X_t)[D_t] + ½ ∑_{i,j} S_{ij} ∂_{ij}ψ(X_t)]`. -/
def ItoMean.Stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (m : ℕ) (T : ℝ)
    (X D : ℝ → Ω → Fin m → ℝ) (S : Matrix (Fin m) (Fin m) ℝ), 0 < T →
    (∀ t ∈ Set.Icc 0 T, Measurable (X t)) → Measurable (Function.uncurry D) →
    (∀ p : ℕ, ∃ C : ℝ, ∀ t ∈ Set.Icc 0 T,
      ∫⁻ ω, ‖X t ω‖ₑ ^ p ∂P ≤ ENNReal.ofReal C ∧ ∫⁻ ω, ‖D t ω‖ₑ ^ p ∂P ≤ ENNReal.ofReal C) →
    (∀ t ∈ Set.Icc 0 T,
      Filter.Tendsto (fun s => ∫⁻ ω, ‖D s ω - D t ω‖ₑ ^ 2 ∂P) (𝓝[Set.Icc 0 T] t) (𝓝 0)) →
    (∀ p : ℕ, ∃ C : ℝ, ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ T → ∃ G : Ω → Fin m → ℝ,
      Measurable G ∧ IndepFun G (X s) P ∧ (∀ i, ∫ ω, G ω i ∂P = 0) ∧
      (∀ i j, ∫ ω, G ω i * G ω j ∂P = (t - s) * S i j) ∧
      ∫⁻ ω, ‖G ω‖ₑ ^ (2 * p) ∂P ≤ ENNReal.ofReal (C * (t - s) ^ p) ∧
      ∀ᵐ ω ∂P, ∀ i, X t ω i = X s ω i + G ω i + ∫ q in s..t, D q ω i) →
  ∀ ψ : (Fin m → ℝ) → ℝ, ContDiff ℝ 3 ψ →
    (∃ (C : ℝ) (N : ℕ), ∀ j ≤ 3, ∀ y, ‖iteratedFDeriv ℝ j ψ y‖ ≤ C * (1 + ‖y‖) ^ N) →
  ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (fun r => ∫ ω, ψ (X r ω) ∂P)
    (∫ ω, (fderiv ℝ ψ (X t ω) (D t ω) + (∑ i, ∑ j,
      S i j * iteratedFDeriv ℝ 2 ψ (X t ω) ![Pi.single i 1, Pi.single j 1]) / 2) ∂P)
    (Set.Icc 0 T) t

end KPZ.Foundations
