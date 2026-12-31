module

public import Phi44.Defs.S7b.ConditionalLaw
public import Phi44.Proofs.S7b.Fresh.Kernel
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Real upper bounds for the coordinate moments

The fine-field exponential in the local envelope is moved to the
coarse conditional mean. Finite sums are bounded by Minkowski.
-/

open MeasureTheory Finset
open scoped ENNReal

namespace Phi44.Proofs.Fresh

/-- Finite sums with real coefficient bounds on the summands. -/
public theorem lp_sum {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    {μ : Measure X} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (F : ι → X → ℝ) (B : ι → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hF : ∀ i, eLpNorm (F i) p μ ≤ ENNReal.ofReal (B i)) :
    eLpNorm (fun x => ∑ i, F i x) p μ ≤ ENNReal.ofReal (∑ i, B i) := by
  rw [show (fun x => ∑ i, F i x) = ∑ i, F i from funext fun _ => (Finset.sum_apply _ _ _).symm]
  refine (eLpNorm_sum_le hp).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hB i)]
  exact sum_le_sum fun i _ => hF i

/-- A pointwise product with one bounded factor, in a real upper bound. -/
public theorem lp_mul_bound {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}
    {f g : X → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    {A B : ℝ} (hA : 0 ≤ A) (ha : ∀ x, |f x| ≤ A) (hb : eLpNorm g p μ ≤ ENNReal.ofReal B) :
    eLpNorm (fun x => f x * g x) p μ ≤ ENNReal.ofReal (A * B) := by
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (p := p) (μ := μ)
    (f := fun x => f x * g x) (g := g) (c := A) (hf.mul hg)
    (Filter.Eventually.of_forall fun x => by
      rw [norm_mul, Real.norm_eq_abs (f x)]
      exact mul_le_mul_of_nonneg_right (ha x) (norm_nonneg _))
  exact h.trans (by rw [ENNReal.ofReal_mul hA]; exact mul_le_mul' le_rfl hb)

/-- A finite pointwise majorant by nonnegative multiples of functions. -/
public theorem lp_majorant {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    {μ : Measure X} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : X → ℝ} (hf : AEStronglyMeasurable f μ)
    (g : ι → X → ℝ) (hg : ∀ x i, 0 ≤ g i x)
    (a B : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hB : ∀ i, 0 ≤ B i)
    (hpt : ∀ x, |f x| ≤ ∑ i, a i * g i x)
    (hLp : ∀ i, eLpNorm (g i) p μ ≤ ENNReal.ofReal (B i)) :
    eLpNorm f p μ ≤ ENNReal.ofReal (∑ i, a i * B i) := by
  refine (eLpNorm_mono hf (fun x => ?_)).trans
    (lp_sum hp (fun i x => a i * g i x) (fun i => a i * B i) (fun i => mul_nonneg (ha i) (hB i)) ?_)
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sum_nonneg fun i _ => mul_nonneg (ha i) (hg x i))]
    exact hpt x
  · intro i
    change eLpNorm (a i • g i) p μ ≤ _
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (ha i), ENNReal.ofReal_mul (ha i)]
    exact mul_le_mul' le_rfl (hLp i)

variable {N : ℕ} [NeZero N]

/-- Evaluating the exponential envelope against given coordinate moments. -/
public theorem env_lp {μ : Measure (TorusField N)} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : TorusField N → ℝ} (hf : AEStronglyMeasurable f μ)
    {d s r : ℝ} (hd : 0 ≤ d) (hs : 0 ≤ s)
    {w : TorusField N} (hw : ∀ x, 0 ≤ w x) {k : ℕ} (I : Fin k → TorusSite N)
    (hpt : ∀ φ, |f φ| ≤ s * envGrowth r w I (d • φ))
    (M : TorusSite N → ℝ) (hM : ∀ v, 0 ≤ M v)
    (hLp : ∀ v, eLpNorm (fun φ => Real.exp (d * |φ v|)) p μ ≤ ENNReal.ofReal (M v)) :
    eLpNorm f p μ ≤ ENNReal.ofReal (s * ∑ x, w x * (∏ i, kernel r x (I i)) *
      ∑ v, kernel r x v * M v) := by
  let a (xv : TorusSite N × TorusSite N) :=
    s * w xv.1 * (∏ i, kernel r xv.1 (I i)) * kernel r xv.1 xv.2
  have ha (xv : TorusSite N × TorusSite N) : 0 ≤ a xv :=
    mul_nonneg (mul_nonneg (mul_nonneg hs (hw _)) (prod_nonneg fun i _ => kernel_nonneg _ _ _))
      (kernel_nonneg _ _ _)
  have he (φ : TorusField N) : s * envGrowth r w I (d • φ) =
      ∑ xv : TorusSite N × TorusSite N, a xv * Real.exp (d * |φ xv.2|) := by
    rw [Fintype.sum_prod_type, envGrowth, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [mul_assoc, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    dsimp [a, kernel]
    rw [← Real.exp_sum, ← mul_sum, Real.exp_add, abs_mul,
      abs_of_nonneg hd]
    ring
  have h := lp_majorant hp hf (fun xv : TorusSite N × TorusSite N => fun φ => Real.exp (d * |φ xv.2|))
    (fun _ _ => Real.exp_nonneg _) a (fun xv => M xv.2) ha (fun _ => hM _)
    (fun φ => (hpt φ).trans_eq (he φ)) (fun _ => hLp _)
  refine h.trans_eq (congrArg ENNReal.ofReal ?_)
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [mul_assoc, mul_sum]
  exact sum_congr rfl fun v _ => by dsimp [a]; ring

end Phi44.Proofs.Fresh
