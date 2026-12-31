module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Process.Filtration
public import SigmaModel.Defs.Spins

/-!
# b.gauss-completion

l.field.coupling, L8205–L8236, uses centered martingale increments, initially
known target covariance, and a trace-sized mean square coupling cost. This
is the discrete mesh-limit interface for the rate in p.field.rate.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology Matrix

namespace SigmaModel.Bg

/-- The Hilbert–Schmidt norm in real coordinates. -/
noncomputable def completionHS {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, (M i j) ^ 2)

/-- Couple the unchanged martingale terminal value to a conditionally Gaussian
sample with the same initial variable. Rows have `m+1` mesh intervals.
The direction at `-S` in L8181 supplies initial measurability. The centered
increments are those of the martingale in L8186. Its discrete conditional
covariances and fourth moments are the one-step inputs. The target matrices
are the integrals of `Σ⁰` in L8208 over the mesh intervals, with a common
trace bound `K/(m+1)`. Here `K` may depend on the fixed profiles, time interval
and dimension. `D` bounds the mesh limit of integrated covariance error
from L8215–L8222 and is fixed before taking the mesh limit. The covariance
of each martingale step is the entrywise conditional expectation in the statement.
The spin estimates must identify its leading bracket and bound the fourth moments.
The initial filtration gives measurability of `E`. The covariance sum identity gives a.e.
measurability of `V ∘ E`. The terminal martingale `U` is a.e. measurable
by construction. The mesh sums may be exactly `U` or converge to it in probability.

For a proof, add independent isotropic Gaussians of covariance
`δ/(m+1)` per interval. Whiten using the regularized conditional covariance
and recolor using the target square root. Conditional characteristic-function
expansion, with the summed fourth moments, identifies the limit law. The
`PowersStormer.Stmt` estimate at L8228 and martingale orthogonality give the cost
before compactness and `δ → 0`. No nonsingularity premise is needed. The
two output coordinates retain a single copy of the initial variable. -/
def GaussCompletion.Stmt : Prop :=
  ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n d : ℕ) (E : Ω → Amb n) (U : Ω → Amb d)  ,
    Measurable E → AEMeasurable U P →
    let M := Matrix (Fin d) (Fin d) ℝ
    ∀ (F : ℕ → Filtration ℕ mΩ) (X : (m : ℕ) → Fin (m + 1) → Ω → Amb d)
      (B : (m : ℕ) → Fin (m + 1) → Amb n → M) (V : Amb n → M) (K D : ℝ),
      0 ≤ K → 0 ≤ D →
      (∀ m, @Measurable Ω (Amb n) (F m 0) _ E) →
      (∀ m k, @Measurable Ω (Amb d) (F m (k.val + 1)) _ (X m k) ∧ MemLp (X m k) 4 P) →
      Tendsto (fun m => ∫⁻ o, min 1 (edist (∑ k, X m k o) (U o)) ∂P) atTop (𝓝 0) →
      (∀ m k i, condExp (F m k.val) P (fun o => X m k o i) =ᵐ[P] 0) →
      (∀ m k, Measurable (B m k) ∧ ∀ᵐ o ∂P, (B m k (E o)).PosSemidef ∧
        (B m k (E o)).trace ≤ K / (m + 1 : ℝ)) →
      (∀ m, (fun o => ∑ k, B m k (E o)) =ᵐ[P] fun o => V (E o)) →
      let A (m : ℕ) (k : Fin (m + 1)) (o : Ω) : M :=
        fun i j => condExp (F m k.val) P (fun w => X m k w i * X m k w j) o
      Tendsto (fun m => ∑ k, ∫⁻ o, ‖X m k o‖ₑ ^ 4 ∂P) atTop (𝓝 0) →
      (∀ η : ℝ, 0 < η → ∀ᶠ m in atTop,
        (∑ k, ∫⁻ o, ENNReal.ofReal (completionHS (A m k o - B m k (E o))) ∂P) ≤
          ENNReal.ofReal (D + η)) →
      let Z := Amb n × Amb d × Amb d
      ∃ γ : ProbabilityMeasure Z,
        (γ : Measure Z).map (fun z => (z.1, z.2.1)) = P.map (fun o => (E o, U o)) ∧
        (∀ (ξ : Amb d) (φ : Amb n → ℂ), Measurable φ →
          (∃ C : ℝ, ∀ e, ‖φ e‖ ≤ C) →
          (∫ z, φ z.1 * Complex.exp (Complex.I * (inner ℝ ξ z.2.2 : ℂ)) ∂(γ : Measure Z)) =
            ∫ o, φ (E o) *
              Complex.exp ((- (∑ i, ∑ j, ξ i * V (E o) i j * ξ j) / 2 : ℝ) : ℂ) ∂P) ∧
        (∫⁻ z, ‖z.2.1 - z.2.2‖ₑ ^ 2 ∂(γ : Measure Z)) ≤
          ENNReal.ofReal (Real.sqrt d * D)

end SigmaModel.Bg
