module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import YMFlow.Lib.Taylor.Taylor11

/-!
# l.fixedfield, Step 1: Taylor's formula along segments, uniformly in the base point

For `f` of class `C^{m+1}` at `x₀` (finite dimension): on a ball around `x₀` the derivatives of order
`≤ m+1` are bounded, and `|f(x+v) - Σ_{k≤m} D^kf(x)[v,…,v]/k!| ≤ C‖v‖^{m+1}` for `x` near `x₀` and `v` small.
`rayL`, `iteratedDeriv_ray` and the argument are those of `Proofs/LaplaceAsymp/Taylor.lean` (copied, with a
moving base point).
-/

public section

open YMFlow.Lib.Taylor (abs_iteratedFDeriv_diag_le iteratedFDeriv_comp_clm_at rayL rayL_apply)

namespace YMFlow.M2.Proofs.FixedField.S1

open scoped Nat

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The iterated derivative of `s ↦ f(x + s v)` at `t`. -/
theorem iteratedDeriv_line {f : E → G} {x v : E} {t : ℝ} {k : ℕ} (hf : ContDiffAt ℝ k f (x + t • v)) :
    iteratedDeriv k (fun s => f (x + s • v)) t = iteratedFDeriv ℝ k f (x + t • v) (fun _ => v) := by
  have e : (fun s : ℝ => f (x + s • v)) = (fun y => f (x + y)) ∘ rayL v := by
    funext s; simp [rayL_apply]
  have hf' : ContDiffAt ℝ k (fun y => f (x + y)) (rayL v t) := by
    rw [rayL_apply]
    exact hf.comp _ (contDiffAt_const.add contDiffAt_id)
  rw [iteratedDeriv_eq_iteratedFDeriv, e, iteratedFDeriv_comp_clm_at (rayL v) hf' le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, rayL_apply, iteratedFDeriv_comp_add_left]
  congr 1
  funext _
  simp [rayL_apply]

/-- `C^{m+1}` on a ball around a point where `f` is `C^{m+1}`, with bounded derivatives on a smaller
closed ball. -/
theorem exists_ball_bounds [FiniteDimensional ℝ E] {f : E → ℝ} {x₀ : E} (m : ℕ)
    (hf : ContDiffAt ℝ (m + 1) f x₀) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ, 0 ≤ C ∧
      (∀ y, ‖y - x₀‖ ≤ 2 * ρ → ContDiffAt ℝ (m + 1) f y) ∧
      ∀ y, ‖y - x₀‖ ≤ 2 * ρ → ∀ k, k ≤ m + 1 → ‖iteratedFDeriv ℝ k f y‖ ≤ C := by
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn (m := ((m + 1 : ℕ) : WithTop ℕ∞)) (by exact_mod_cast le_rfl)
    (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hu
  have hat : ∀ y ∈ Metric.ball x₀ r, ContDiffAt ℝ (m + 1) f y := fun y hy =>
    (hfu y (hball hy)).contDiffAt (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hy) hball)
  refine ⟨r / 3, by positivity, ?_⟩
  have hsub : Metric.closedBall x₀ (2 * (r / 3)) ⊆ Metric.ball x₀ r :=
    Metric.closedBall_subset_ball (by linarith)
  have hcpt := isCompact_closedBall x₀ (2 * (r / 3))
  have hb : ∀ k, k ≤ m + 1 → ∃ Ck, ∀ y ∈ Metric.closedBall x₀ (2 * (r / 3)),
      ‖iteratedFDeriv ℝ k f y‖ ≤ Ck := fun k hk =>
    hcpt.exists_bound_of_continuousOn fun y hy =>
      ((hat y (hsub hy)).continuousAt_iteratedFDeriv (by exact_mod_cast hk)).continuousWithinAt
  choose Ck hCk using hb
  refine ⟨∑ k ∈ Finset.range (m + 2), max (if h : k ≤ m + 1 then Ck k h else 0) 0,
    Finset.sum_nonneg fun _ _ => le_max_right _ _, fun y hy => hat y (hsub (by simpa [dist_eq_norm] using hy)),
    fun y hy k hk => ?_⟩
  have hy' : y ∈ Metric.closedBall x₀ (2 * (r / 3)) := by simpa [dist_eq_norm] using hy
  refine (hCk k hk y hy').trans ?_
  refine le_trans ?_ (Finset.single_le_sum (f := fun k => max (if h : k ≤ m + 1 then Ck k h else 0) 0)
    (fun _ _ => le_max_right _ _) (Finset.mem_range.2 (by omega : k < m + 2)))
  simp only [dif_pos hk]
  exact le_max_left _ _

/-- **Taylor's formula, uniformly in the base point.** -/
theorem exists_taylor_unif [FiniteDimensional ℝ E] {f : E → ℝ} {x₀ : E} (m : ℕ)
    (hf : ContDiffAt ℝ (m + 1) f x₀) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ, 0 ≤ C ∧
      (∀ y, ‖y - x₀‖ ≤ 2 * ρ → ContDiffAt ℝ (m + 1) f y) ∧
      (∀ y, ‖y - x₀‖ ≤ 2 * ρ → ∀ k, k ≤ m + 1 → ‖iteratedFDeriv ℝ k f y‖ ≤ C) ∧
      ∀ x, ‖x - x₀‖ ≤ ρ → ∀ v, ‖v‖ ≤ ρ →
        |f (x + v) - ∑ k ∈ Finset.range (m + 1), iteratedFDeriv ℝ k f x (fun _ => v) / k !| ≤
          C * ‖v‖ ^ (m + 1) := by
  obtain ⟨ρ, hρ, C, hC, hat, hbd⟩ := exists_ball_bounds m hf
  refine ⟨ρ, hρ, C, hC, hat, hbd, fun x hx v hv => ?_⟩
  set g : ℝ → ℝ := fun s => f (x + s • v)
  have hseg : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ‖(x + t • v) - x₀‖ ≤ 2 * ρ := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have h1 : ‖t • v‖ ≤ ρ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      calc t * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
        _ ≤ ρ := by rw [one_mul]; exact hv
    calc ‖(x + t • v) - x₀‖ = ‖(x - x₀) + t • v‖ := by congr 1; abel
      _ ≤ ‖x - x₀‖ + ‖t • v‖ := norm_add_le _ _
      _ ≤ 2 * ρ := by linarith
  have hgat : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ContDiffAt ℝ (m + 1) g t := by
    intro t ht
    have h1 : ContDiffAt ℝ (m + 1) (fun y => f (x + y)) (rayL v t) := by
      rw [rayL_apply]
      exact (hat _ (hseg t ht)).comp _ (contDiffAt_const.add contDiffAt_id)
    have e : g = (fun y => f (x + y)) ∘ rayL v := by funext s; simp [g, rayL_apply]
    rw [e]
    exact h1.comp t (rayL v).contDiff.contDiffAt
  have hgon : ContDiffOn ℝ (m + 1) g (Set.uIcc 0 1) := fun t ht => (hgat t ht).contDiffWithinAt
  obtain ⟨x', hx', hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (zero_ne_one' ℝ) hgon
  have hu : UniqueDiffOn ℝ (Set.uIcc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have h0 : (0 : ℝ) ∈ Set.uIcc (0 : ℝ) 1 := Set.left_mem_uIcc
  have hx0 : ‖(x + (0 : ℝ) • v) - x₀‖ ≤ 2 * ρ := hseg 0 h0
  have htay : taylorWithinEval g m (Set.uIcc 0 1) 0 1 =
      ∑ k ∈ Finset.range (m + 1), iteratedFDeriv ℝ k f x (fun _ => v) / k ! := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ m + 1 := by have := Finset.mem_range.1 hk; omega
    have hgk : ContDiffAt ℝ k g 0 := (hgat 0 h0).of_le (by exact_mod_cast hk')
    rw [iteratedDerivWithin_eq_iteratedDeriv hu hgk h0,
      iteratedDeriv_line ((hat _ hx0).of_le (by exact_mod_cast hk'))]
    simp [div_eq_inv_mul]
  have hx'mem : x' ∈ Set.uIcc (0 : ℝ) 1 := Set.uIoo_subset_uIcc_self hx'
  rw [htay] at hrem
  have hg1 : f (x + v) = g 1 := by simp [g]
  rw [hg1, hrem, iteratedDeriv_line (hat _ (hseg x' hx'mem))]
  simp only [sub_zero, one_pow, mul_one]
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((m + 1)! : ℝ))]
  have h2 := (abs_iteratedFDeriv_diag_le f (m + 1) (x + x' • v) v).trans
    (mul_le_mul_of_nonneg_right (hbd _ (hseg x' hx'mem) (m + 1) le_rfl) (pow_nonneg (norm_nonneg v) _))
  have h3 : (1 : ℝ) ≤ ((m + 1)! : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  calc |iteratedFDeriv ℝ (m + 1) f (x + x' • v) fun _ => v| / ((m + 1)! : ℝ)
      ≤ |iteratedFDeriv ℝ (m + 1) f (x + x' • v) fun _ => v| / 1 :=
        div_le_div_of_nonneg_left (abs_nonneg _) one_pos h3
    _ ≤ C * ‖v‖ ^ (m + 1) := by rw [div_one]; exact h2

end YMFlow.M2.Proofs.FixedField.S1
