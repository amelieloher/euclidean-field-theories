module

public import Phi44.Defs.S7.Admissible
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Phi44.Proofs.S7.Coercive.Geometry

/-!
# Moments of growth envelopes

Single-site moments from (S3) bound the fine-field fluctuation and
the coarse-field link envelope in the joint averages at paper line 3980.
-/

open Filter MeasureTheory Finset Real
open scoped ENNReal

namespace Phi44.Proofs

private theorem metric_weighted_lp_sum {Ω I : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℝ≥0∞} (hp : 1 ≤ p) (s : Finset I)
    (w : I → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (F : I → Ω → ℝ)
    (hF : ∀ i ∈ s, MemLp (F i) p μ) {K : ℝ}
    (hK : ∀ i ∈ s, lpNorm (F i) p μ ≤ K) :
    MemLp (fun ω => ∑ i ∈ s, w i * F i ω) p μ ∧
      lpNorm (fun ω => ∑ i ∈ s, w i * F i ω) p μ ≤ (∑ i ∈ s, w i) * K := by
  let G : I → Ω → ℝ := fun i => w i • F i
  have hG (i) (hi : i ∈ s) : MemLp (G i) p μ := (hF i hi).const_smul _
  have he : (fun ω => ∑ i ∈ s, w i * F i ω) = ∑ i ∈ s, G i := by
    funext ω
    simp only [G, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [he]
  refine ⟨memLp_finsetSum' s hG, (lpNorm_sum_le hG hp).trans ?_⟩
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  change lpNorm (w i • F i) p μ ≤ w i * K
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg (hw i hi)]
  exact mul_le_mul_of_nonneg_left (hK i hi) (hw i hi)

/-- Minkowski bounds the moment by the deterministic envelope with the same
external sites. The only summed coefficient is the mass of one exponential
kernel. The field may be either coordinate of a joint law. -/
public theorem metric_envGrowth_memLp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℝ≥0∞} (hp : 1 ≤ p) {N k : ℕ} [NeZero N]
    {r K : ℝ} (hr : 0 < r) (hK : 0 ≤ K) (xs : Fin k → TorusSite N)
    (z : Ω → TorusField N)
    (hsite : ∀ u, MemLp (fun ω => exp |z ω u|) p μ ∧
      lpNorm (fun ω => exp |z ω u|) p μ ≤ K) :
    MemLp (fun ω => envGrowth r 1 xs (z ω)) p μ ∧
      lpNorm (fun ω => envGrowth r 1 xs (z ω)) p μ ≤
        env r 1 xs * (coerciveExpMass r * K) := by
  let W := fun x : TorusSite N => exp (-r * ∑ i, torusDist x (xs i))
  let D := fun x u : TorusSite N => exp (-r * torusDist x u)
  let F := fun u ω => exp |z ω u|
  let G := fun x ω => ∑ u, D x u * F u ω
  have hG (x : TorusSite N) : MemLp (G x) p μ ∧
      lpNorm (G x) p μ ≤ coerciveExpMass r * K := by
    have h := metric_weighted_lp_sum hp univ (D x) (fun _ _ => exp_nonneg _) F
      (fun u _ => (hsite u).1) (fun u _ => (hsite u).2)
    exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right (coercive_sum_exp r hr x) hK)⟩
  have he (ω : Ω) : envGrowth r 1 xs (z ω) = ∑ x, W x * G x ω := by
    simp only [envGrowth, Pi.one_apply, one_mul, W, G, D, F, exp_add]
  simp_rw [he]
  simpa only [env, Pi.one_apply, one_mul, W] using
    metric_weighted_lp_sum hp univ W (fun _ _ => exp_nonneg _) G
      (fun x _ => (hG x).1) (fun x _ => (hG x).2)

/-- An unweighted envelope on two sites has uniformly summable entry decay. -/
public theorem metric_env_pair_decay {N : ℕ} [NeZero N] {r : ℝ} (hr : 0 < r)
    (x y : TorusSite N) :
    env r 1 ![x, y] ≤ coerciveExpMass (r / 2) * exp (-(r / 2) * torusDist x y) := by
  simp only [env, Pi.one_apply, one_mul, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  calc
    _ ≤ ∑ u, exp (-(r / 2) * torusDist x u) * exp (-(r / 2) * torusDist x y) := by
      refine sum_le_sum fun u _ => ?_
      rw [← exp_add]
      apply exp_le_exp.mpr
      have h := coercive_dist_triangle x u y
      rw [coercive_dist_comm x u] at h ⊢
      nlinarith only [mul_le_mul_of_nonneg_left h hr.le,
        mul_nonneg hr.le (coercive_dist_nonneg u y)]
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (coercive_sum_exp _ (by positivity) x) (exp_nonneg _)

end Phi44.Proofs
