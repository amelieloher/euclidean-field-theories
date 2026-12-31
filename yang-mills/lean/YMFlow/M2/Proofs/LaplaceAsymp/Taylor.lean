module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import YMFlow.Paper.Defs.Perturbative
public import Mathlib.Analysis.Calculus.FDeriv.Mul
import YMFlow.Lib.Taylor.Taylor05
import YMFlow.Lib.Taylor.Taylor11

/-!
# x.laplaceasymp, helper: Taylor's formula along rays

For `F` smooth at `0`, the Taylor coefficients of `s ↦ F(s v)` at `0` are `D^kF(0)[v,…,v]/k!`, and the
Taylor polynomial of order `m` of `F` at `0` approximates `F` up to `C‖v‖^{m+1}` on a ball.
-/

public section

namespace YMFlow.M2.Proofs.LaplaceAsymp

open scoped Nat

section Ray

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Homogeneity of the Taylor coefficients along a ray. -/
theorem taylorCoeff_ray_smul {f : E → ℝ} {v : E} {k : ℕ} (hf : ContDiffAt ℝ k f 0) (a : ℝ) :
    taylorCoeff k (fun s => f (s • (a • v))) = a ^ k * taylorCoeff k (fun s => f (s • v)) := by
  rw [Lib.Taylor.taylorCoeff_ray hf, Lib.Taylor.taylorCoeff_ray hf, ContinuousMultilinearMap.map_smul_univ]
  simp [Finset.prod_const, mul_div_assoc]

/-- **Taylor's formula on a ball.** -/
theorem exists_taylor_ball [FiniteDimensional ℝ E] {f : E → ℝ} (m : ℕ)
    (hf : ContDiffAt ℝ (m + 1) f 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ v : E, ‖v‖ ≤ ρ →
      |f v - ∑ k ∈ Finset.range (m + 1), iteratedFDeriv ℝ k f 0 (fun _ => v) / k !| ≤
        C * ‖v‖ ^ (m + 1) := by
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn (m := ((m + 1 : ℕ) : WithTop ℕ∞)) (by exact_mod_cast le_rfl)
    (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hu
  have hat : ∀ y ∈ Metric.ball (0 : E) r, ContDiffAt ℝ (m + 1) f y := fun y hy =>
    (hfu y (hball hy)).contDiffAt (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hy) hball)
  obtain ⟨ρ, hρd⟩ : ∃ ρ : ℝ, ρ = r / 2 := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρd]; positivity
  have hsub : Metric.closedBall (0 : E) ρ ⊆ Metric.ball 0 r :=
    Metric.closedBall_subset_ball (by rw [hρd]; linarith)
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : E) ρ).exists_bound_of_continuousOn
    (f := fun y => iteratedFDeriv ℝ (m + 1) f y) fun y hy =>
      ((hat y (hsub hy)).continuousAt_iteratedFDeriv le_rfl).continuousWithinAt
  refine ⟨ρ, hρ, max C₀ 0 / (m + 1)!, by positivity, fun v hv => ?_⟩
  set g : ℝ → ℝ := fun s => f (s • v)
  have hseg : ∀ t ∈ Set.uIcc (0 : ℝ) 1, t • v ∈ Metric.closedBall (0 : E) ρ := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    calc t * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      _ ≤ ρ := by rw [one_mul]; exact hv
  have hgat : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ContDiffAt ℝ (m + 1) g t := by
    intro t ht
    have h1 : ContDiffAt ℝ (m + 1) f (Lib.Taylor.rayL v t) := by rw [Lib.Taylor.rayL_apply]; exact hat _ (hsub (hseg t ht))
    have e : g = f ∘ Lib.Taylor.rayL v := by funext s; simp [g, Lib.Taylor.rayL_apply]
    rw [e]
    exact h1.comp t (Lib.Taylor.rayL v).contDiff.contDiffAt
  have hgon : ContDiffOn ℝ (m + 1) g (Set.uIcc 0 1) := fun t ht => (hgat t ht).contDiffWithinAt
  obtain ⟨x', hx', hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (zero_ne_one' ℝ) hgon
  have hu : UniqueDiffOn ℝ (Set.uIcc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have h0 : (0 : ℝ) ∈ Set.uIcc (0 : ℝ) 1 := Set.left_mem_uIcc
  have htay : taylorWithinEval g m (Set.uIcc 0 1) 0 1 =
      ∑ k ∈ Finset.range (m + 1), iteratedFDeriv ℝ k f 0 (fun _ => v) / k ! := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ m + 1 := by have := Finset.mem_range.1 hk; omega
    have hgk : ContDiffAt ℝ k g 0 := (hgat 0 h0).of_le (by exact_mod_cast hk')
    rw [iteratedDerivWithin_eq_iteratedDeriv hu hgk h0, Lib.Taylor.iteratedDeriv_ray (by
      rw [zero_smul]; exact (hat 0 (hsub (by simpa using hρ.le))).of_le (by exact_mod_cast hk')),
      zero_smul]
    simp [div_eq_inv_mul]
  have hx'mem : x' ∈ Set.uIcc (0 : ℝ) 1 := Set.uIoo_subset_uIcc_self hx'
  rw [htay] at hrem
  have hg1 : f v = g 1 := by simp [g]
  rw [hg1, hrem, Lib.Taylor.iteratedDeriv_ray (hat _ (hsub (hseg x' hx'mem)))]
  simp only [sub_zero, one_pow, mul_one]
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((m + 1)! : ℝ)), div_eq_mul_inv,
    div_eq_mul_inv, mul_comm (max C₀ 0), mul_assoc]
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Lib.Taylor.abs_iteratedFDeriv_diag_le f (m + 1) _ v).trans ?_
  rw [mul_comm, mul_comm (max C₀ 0)]
  exact mul_le_mul_of_nonneg_left ((hC₀ _ (hseg x' hx'mem)).trans (le_max_left _ _))
    (pow_nonneg (norm_nonneg v) _)

end Ray

end YMFlow.M2.Proofs.LaplaceAsymp
