module

public import Phi44.Proofs.S12.Metric.Induction
public import Phi44.Proofs.S12.Metric.MeanLinearStep
public import Phi44.Proofs.S12.Metric.FieldSize
public import Phi44.Proofs.S12.Metric.MeanDecayInput
import Phi44.Proofs.S7.Convex.Laplacian

/-!
# Consequences of the old induction state

At a fixed level the mean form has a uniform Euclidean bound,
and the entrywise first moments retain the old decay rate. These
are the inputs to Steps 3, 4 and 6 of the mean-square proof.
-/

open Filter MeasureTheory Finset Matrix Real
open scoped Matrix

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]
variable {μ : Measure (TorusField N)}

/-- The old mean form has the norm bound of paper line 3939. -/
public theorem metric_induction_mean_norm {b r K g a : ℝ} (hb : 0 ≤ b)
    (hsmall : 1 + K ^ 3 * a ≤ 2)
    (Q : TorusField N → Matrix (TorusSite N) (TorusSite N) ℝ)
    (hQ : TransferInduction μ Q b r K g a) (hpos : ∀ φ, (Q φ).IsSymm ∧ FormLE 0 (Q φ)) :
    MetricBilinearBound (metric_mean_form μ Q) (2 * (1 + 16 * b)) := by
  obtain ⟨hsymm, hnonneg⟩ := metric_mean_form_positive Q hQ.integrable hpos
  apply metric_bilinear_of_quadratic _ hsymm (by positivity)
  intro v
  have hn : 0 ≤ ∑ x, v x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hn' : v ⬝ᵥ v = ∑ x, v x ^ 2 := by simp only [dotProduct, sq]
  have hl := metric_laplacian_upper v
  have h := hQ.form_bound v
  have hp := hnonneg v
  simp only [Matrix.zero_mulVec, dotProduct_zero] at hp
  rw [abs_of_nonneg hp]
  simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, hn'] at h
  refine h.trans ((mul_le_mul_of_nonneg_right hsmall ?_).trans ?_)
  · apply add_nonneg hn (mul_nonneg hb _)
    change 0 ≤ v ⬝ᵥ (-laplacian N *ᵥ v)
    rw [convex_laplacian_energy]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  · nlinarith only [mul_le_mul_of_nonneg_left hl hb]

/-- At small coupling the fine form has size at most twice the
induction constant, and retains localized first moments. -/
public theorem metric_induction_fine_size [IsProbabilityMeasure μ]
    {b r K g a E : ℝ} (hr : 0 < r) (hK : 0 ≤ K) (hg : 0 ≤ g) (hE : 0 ≤ E)
    (hsmall : (2 * convexExpMass r * (1 + E * convexExpMass r * convexExpMass (r / 2))) *
      (K ^ 2 * g) ≤ K)
    (Q : TorusField N → Matrix (TorusSite N) (TorusSite N) ℝ)
    (hOld : TransferInduction μ Q b r K g a)
    (hQ : ∀ x y, Differentiable ℝ (fun φ => Q φ x y))
    (hExp : ∀ u : TorusSite N, Integrable (fun φ => exp |φ u|) μ ∧ ∫ φ, exp |φ u| ∂μ ≤ E) :
    (∀ φ x y, |Q φ x y| ≤ (2 * K) * envGrowth (r / 4) 1 ![x, y] φ) ∧
    ∀ x y, Integrable (fun φ => Q φ x y) μ ∧
      ∫ φ, |Q φ x y| ∂μ ≤ (3 * K) * exp (-(r / 4) * torusDist x y) := by
  have hB := mul_nonneg (sq_nonneg K) hg
  constructor
  · intro φ x y
    have hh := (metric_fine_field_size hr hB hE hK x y (fun φ => Q φ x y) (hQ x y)
      (fun φ u => hOld.partial_bound φ u x y) (fun u => (hExp u).1)
      (fun u => (hExp u).2)).2.2 (hOld.mean_decay x y) φ
    refine hh.trans (mul_le_mul_of_nonneg_right (by linarith only [hsmall]) ?_)
    simp only [envGrowth, Pi.one_apply, one_mul]
    exact sum_nonneg fun _ _ => mul_nonneg (exp_nonneg _) (sum_nonneg fun _ _ => exp_nonneg _)
  · intro x y
    have hh := metric_fine_first_moment hr hB hE x y (fun φ => Q φ x y) (hQ x y)
      (fun φ u => hOld.partial_bound φ u x y) (fun u => (hExp u).1)
      (fun u => (hExp u).2) (hOld.mean_decay x y)
    refine ⟨hh.1, hh.2.trans (mul_le_mul_of_nonneg_right ?_ (exp_nonneg _))⟩
    have h := (convexExpMass_pos hr).le
    have hB' : 0 ≤ 2 * convexExpMass r * (K ^ 2 * g) := by positivity
    nlinarith only [hsmall, hB']

end Phi44.Proofs
