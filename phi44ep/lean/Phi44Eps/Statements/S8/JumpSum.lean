module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Sums of jumps

Paper `paper/phi44eps.tex`, lines 2508–2513 (e.crit.jumps), used at lines 2531–2554 and 3620.

Let `Λ(ds,dx)` be the intensity of a Poisson process on `[t,R] × E`, and let `Y` be the sum of the spatial coordinates of its points. The points form a Poisson process on `E`
with the intensity `m(dx) = Λ([t,R],dx)`, so the law of `Y` depends on `m` only: it is the compound Poisson law `e^{-|m|} ∑_k m^{*k}/k!`, here `jumpSumLaw m`. The paper uses
only this law. For kernels that commute (all kernels of the paper are functions on a commutative group), convolution with this law for `m = ∫_t^R j_s ds/s` solves
`s ∂_s v = j_s * v - |j_s| v`, which is how the jumps enter (e.crit.duhamel).
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps

/-- For a finite measure `m`, the law `e^{-|m|} ∑_k m^{*k}/k!` of the sum `Y` of the points of a Poisson process with the intensity `m` (line 2508). The `k`-fold convolution is
the image of the product measure under the sum. -/
def jumpSumLaw {E : Type*} [AddCommMonoid E] [MeasurableSpace E] (m : Measure E) : Measure E :=
  Measure.sum fun k : ℕ =>
    (ENNReal.ofReal (Real.exp (-(m Set.univ).toReal)) / (k.factorial : ℝ≥0∞)) • (Measure.pi fun _ : Fin k => m).map fun x => ∑ i, x i

/-- For `0 < t ≤ R`, the measure `4 ∫_t^R q_s ds/s`: the projection to `E` of the intensity `4 q_s(dx) ds/s` on `[t,R] × E` (line 2508). -/
def jumpIntensity {E : Type*} [MeasurableSpace E] (q : ℝ → Measure E) (t R : ℝ) : Measure E :=
  ((volume.restrict (Set.Icc t R)).withDensity fun s => ENNReal.ofReal (4 / s)).bind q

/-- **Moments of sums of jumps** (e.crit.jumps, line 2510; a display without a number). Paper: "For `t ≤ s ≤ R` let `q_s` be a symmetric probability kernel on `ℤ³` with
`∑ₓ |x|^k q_s(x) ≤ B_k s^k`, and let `Y` be the sum of the spatial coordinates of a Poisson process on `[t,R] × ℤ³` whose intensity is at most `4 q_s(x) ds/s`. Then
`E[|Y|^k] ≤ C_k R^k`, where `C_k` depends only on `k` and `B_k`."

Form. `E` is any separable normed group: `ℤ³` in Section 8, `ℝ³` at line 3620. (On `Site` Mathlib's norm is the maximum norm, which is comparable to `|x|`.) The symmetry of `q_s`
is not needed, so it is not assumed. `C` is chosen after `k` and `B` only. The law of `Y` is `jumpSumLaw m`, where `m`, the projection of the intensity, is at most `jumpIntensity q t R`. -/
def JumpSumMoments.Stmt : Prop :=
  ∀ (k : ℕ) (B : ℝ), ∃ C : ℝ,
    ∀ (E : Type) [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (q : ℝ → Measure E) (t R : ℝ), 0 < t → t ≤ R →
      Measurable q →
      (∀ s ∈ Set.Icc t R, IsProbabilityMeasure (q s) ∧ Integrable (fun x => ‖x‖ ^ k) (q s) ∧ ∫ x, ‖x‖ ^ k ∂q s ≤ B * s ^ k) →
      ∀ m : Measure E, m ≤ jumpIntensity q t R →
        IsProbabilityMeasure (jumpSumLaw m) ∧
        Integrable (fun y => ‖y‖ ^ k) (jumpSumLaw m) ∧
        ∫ y, ‖y‖ ^ k ∂jumpSumLaw m ≤ C * R ^ k

/-! ### Checks -/

/-- Without jumps the sum is zero. -/
theorem jumpSumLaw_zero {E : Type*} [AddCommMonoid E] [MeasurableSpace E] : jumpSumLaw (0 : Measure E) = Measure.dirac 0 := by
  have h : ∀ k : ℕ, k ≠ 0 →
      (ENNReal.ofReal (Real.exp (-((0 : Measure E) Set.univ).toReal)) / (k.factorial : ℝ≥0∞)) •
        (Measure.pi fun _ : Fin k => (0 : Measure E)).map (fun x => ∑ i, x i) = 0 := by
    intro k hk
    have : NeZero k := ⟨hk⟩
    have h0 : (Measure.pi fun _ : Fin k => (0 : Measure E)) = 0 := by
      rw [← Measure.measure_univ_eq_zero, Measure.pi_univ]
      exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin k)) (by simp)
    rw [h0, Measure.map_zero, smul_zero]
  ext s hs
  rw [jumpSumLaw, Measure.sum_apply _ hs, tsum_eq_single 0 fun k hk => by rw [h k hk]; rfl]
  simp

end Phi44Eps
