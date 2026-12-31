module

public import Phi44.Proofs.S12.Metric.ErrorEnvelope
import Phi44.Defs.S8b.Waves
import Phi44.Proofs.S7b.Contract.Growth

/-!
# The extra external site on a differentiated link

In the fresh terms of paper lines 3964–3966, the derivative index is
connected to an endpoint of the differentiated link. For a fine-field
derivative the two fine-to-coarse kernels first give a coarse kernel.
The resulting leg can be attached before combining growth factors.
-/

open Finset Real

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

/-- Keep the derivative index as a new external site of a coarse envelope.
One can spend half the rate on the path through the existing endpoint. -/
public theorem metric_derivative_attach {k : ℕ} {r : ℝ} (hr : 0 < r)
    (ys : Fin k → TorusSite N) (a : Fin k) (y : TorusSite N) (s : TorusField N) :
    envGrowth (4 * r) 1 ys s * exp (-(2 * r) * torusDist (ys a) y) ≤
      envGrowth (2 * r) 1 (Fin.snoc ys y) s := by
  simp only [envGrowth, Pi.one_apply, one_mul, sum_mul, Fin.sum_univ_castSucc,
    Fin.snoc_castSucc, Fin.snoc_last]
  apply sum_le_sum
  intro p _
  let M := ∑ i, torusDist p (ys i)
  have hM : torusDist p (ys a) ≤ M :=
    single_le_sum (fun i _ => coercive_dist_nonneg p (ys i)) (mem_univ a)
  have hk : exp (-(4 * r) * M) * exp (-(2 * r) * torusDist (ys a) y) ≤
      exp (-(2 * r) * (M + torusDist p y)) := by
    rw [← exp_add]
    apply exp_le_exp.mpr
    have hh := add_le_add_left hM (torusDist (ys a) y)
    have h := (coercive_dist_triangle p (ys a) y).trans (by simpa only [add_comm] using hh)
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * r by positivity)]
  have he (u : TorusSite N) :
      exp (-(4 * r) * torusDist p u + |s u|) ≤ exp (-(2 * r) * torusDist p u + |s u|) :=
    exp_le_exp.mpr (by nlinarith only [mul_nonneg hr.le (coercive_dist_nonneg p u)])
  rw [mul_right_comm]
  exact mul_le_mul hk (sum_le_sum fun u _ => he u)
    (sum_nonneg fun _ _ => exp_nonneg _) (exp_nonneg _)

/-- Combine the envelopes arising from the form and the differentiated
link. The endpoint shared by the factors connects the new leaf to the
tree of the old form. -/
public theorem metric_derivative_fresh_envelope {k : ℕ} {r : ℝ} (hr : 0 < r)
    (ys : Fin k → TorusSite N) (a : Fin k) (y : TorusSite N) (s : TorusField N) :
    envGrowth (4 * r) 1 ys (fun z => s z / 4) *
      exp (-(2 * r) * torusDist (ys a) y) *
      envGrowth (2 * r) 1 ![ys a] (fun z => s z / 4) ≤
      (2 * coerciveExpMass r ^ 2) * envGrowth r 1 (Fin.snoc ys y) (fun z => s z / 2) := by
  have h := metric_derivative_attach hr ys a y (fun z => s z / 4)
  have hpos : 0 ≤ envGrowth (2 * r) 1 ![ys a] (fun z => s z / 4) := by
    simp only [envGrowth, Pi.one_apply, one_mul]
    exact sum_nonneg fun _ _ => mul_nonneg (exp_nonneg _) (sum_nonneg fun _ _ => exp_nonneg _)
  refine (mul_le_mul_of_nonneg_right h hpos).trans ?_
  simpa only [Fin.snoc_castSucc] using metric_error_growth_product hr (Fin.snoc ys y) a.castSucc s

/-- Eliminate the fine derivative site joining two link kernels. Half
of the kernel rate is left on the eliminated site for summation. -/
public theorem metric_derivative_fine_leg {b : ℕ} [NeZero b] {c : ℝ} (hc : 0 < c)
    (y z : TorusSite N) :
    (∑ x : TorusSite (b * N),
      exp (-c * torusDist x (scaleSite b y) / b) *
        exp (-c * torusDist x (scaleSite b z) / b)) ≤
      coerciveExpMass (c / (2 * b)) * exp (-(c / 4) * torusDist y z) := by
  let Y := scaleSite b y
  let Z := scaleSite b z
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have hpt (x : TorusSite (b * N)) :
      exp (-c * torusDist x Y / b) * exp (-c * torusDist x Z / b) ≤
        exp (-(c / (2 * b)) * torusDist Y x) * exp (-(c / 4) * torusDist y z) := by
    have hdist : (b : ℝ) * torusDist y z ≤ 2 * (torusDist x Y + torusDist x Z) := by
      have hh := coercive_dist_triangle Y x Z
      rw [coercive_dist_comm Y x] at hh
      exact (contract_scaled_dist_le (b := b) y z).trans (mul_le_mul_of_nonneg_left hh (by norm_num))
    rw [← exp_add, ← exp_add, coercive_dist_comm Y x]
    apply exp_le_exp.mpr
    apply le_of_mul_le_mul_right _ hb
    field_simp [hb.ne']
    linarith only [hdist, coercive_dist_nonneg x Z]
  refine (sum_le_sum fun x _ => hpt x).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (coercive_sum_exp _ (by positivity) Y) (exp_nonneg _)

end Phi44.Proofs
