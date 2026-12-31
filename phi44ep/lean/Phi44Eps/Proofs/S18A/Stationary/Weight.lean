module

public import Phi44Eps.Proofs.S18A.Frozen.Weights
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Functions with a Lipschitz weight: compositions and distances in `L²`

Paper `paper/phi44eps.tex`, lines 7760–7768 and 7790–7795. If `|F(h) - F(h')| ≤ ∑ₓ w(x) |h(x) - h'(x)|` and `∑ w ω ≤ W`, then random fields `φ`, `ψ` with `‖φ(x) - ψ(x)‖ ≤ θ ω(x)` in `L²` at every site satisfy
`‖F(φ) - F(ψ)‖ ≤ θ W`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.FrozenLimit

open FrozenDrift

variable {X : Type} [Fintype X]

/-! ### Functions with a weight -/

theorem _root_.Phi44Eps.Proofs.FrozenDrift.HasWeight.comp_kernel {Y : Type} [Fintype Y] {w : X → ℝ} {F : (X → ℝ) → ℝ} (hF : HasWeight w F) {A : X → Y → ℝ} (hA : ∀ x y, 0 ≤ A x y)
    {Φ : (Y → ℝ) → X → ℝ} (hΦ : ∀ h h' x, |Φ h x - Φ h' x| ≤ ∑ y, A x y * |h y - h' y|) : HasWeight (fun y => ∑ x, w x * A x y) fun h => F (Φ h) := by
  refine ⟨fun y => Finset.sum_nonneg fun x _ => mul_nonneg (hF.nonneg x) (hA x y), fun h h' => (hF.le _ _).trans ?_⟩
  refine (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hΦ h h' x) (hF.nonneg x)).trans_eq ?_
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- The moments of the weight of a composition. -/
theorem moment_comp_le {Y : Type} [Fintype Y] {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) {A : X → Y → ℝ} {ω : X → ℝ} {ω' : Y → ℝ} {a : ℝ} (h : ∀ x, ∑ y, A x y * ω' y ≤ a * ω x) :
    ∑ y, (∑ x, w x * A x y) * ω' y ≤ a * ∑ x, w x * ω x := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  calc ∑ y, w x * A x y * ω' y = w x * ∑ y, A x y * ω' y := by simp only [Finset.mul_sum, mul_assoc]
    _ ≤ w x * (a * ω x) := mul_le_mul_of_nonneg_left (h x) (hw x)
    _ = _ := by ring

/-- The `L²` distance of a function with a weight at two random fields. -/
theorem eLpNorm_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {w ω : X → ℝ} {F : (X → ℝ) → ℝ} (hF : HasWeight w F) {φ ψ : Ω → X → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ)
    {θ W : ℝ} (hθ : 0 ≤ θ) (hω : ∀ x, 0 ≤ ω x) (h : ∀ x, eLpNorm (fun p => φ p x - ψ p x) 2 P ≤ .ofReal (θ * ω x)) (hW : ∑ x, w x * ω x ≤ W) :
    eLpNorm (fun p => F (φ p) - F (ψ p)) 2 P ≤ .ofReal (θ * W) := by
  have hm' : AEStronglyMeasurable (fun p => F (φ p) - F (ψ p)) P := ((hF.continuous.measurable.comp hφ).sub (hF.continuous.measurable.comp hψ)).aestronglyMeasurable
  calc eLpNorm (fun p => F (φ p) - F (ψ p)) 2 P ≤ eLpNorm (∑ x, fun p => w x * |φ p x - ψ p x|) 2 P := by
        refine eLpNorm_mono_real hm' fun p => ?_
        rw [Finset.sum_apply]
        exact hF.le _ _
    _ ≤ ∑ x, eLpNorm (fun p => w x * |φ p x - ψ p x|) 2 P := eLpNorm_sum_le one_le_two
    _ ≤ ∑ x, .ofReal (w x * (θ * ω x)) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have h1 : eLpNorm (fun p => w x * |φ p x - ψ p x|) 2 P = .ofReal (w x) * eLpNorm (fun p => φ p x - ψ p x) 2 P := by
          have h2 := eLpNorm_const_smul (w x) (fun p => |φ p x - ψ p x|) 2 P
          have h3 : eLpNorm (fun p => |φ p x - ψ p x|) 2 P = eLpNorm (fun p => φ p x - ψ p x) 2 P := eLpNorm_norm _ (by fun_prop : Measurable fun p => φ p x - ψ p x).aestronglyMeasurable
          rw [h3, Real.enorm_eq_ofReal (hF.nonneg x)] at h2
          exact h2
        rw [h1, ENNReal.ofReal_mul (hF.nonneg x)]
        gcongr
        exact h x
    _ = .ofReal (θ * ∑ x, w x * ω x) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (hF.nonneg x) (mul_nonneg hθ (hω x)), Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun x _ => by ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hW hθ)

end Phi44Eps.Proofs.FrozenLimit
