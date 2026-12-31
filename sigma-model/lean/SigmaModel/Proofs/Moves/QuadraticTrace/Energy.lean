module

public import SigmaModel.Statements.Moves.Trace
public import SigmaModel.Proofs.Moves.QuadraticTrace.PathSum
public import SigmaModel.Proofs.Compact.Transfer.Spatial

/-! Cutoff energy identity and uniform estimates for CompactQuadraticTrace,
P2:L1548–1557. -/

public section

namespace SigmaModel.QuadraticTrace

open Compact

variable {R n : ℕ} [NeZero R]

theorem cutoff_sq_identity (q u : Sph n) (a b : ℝ) :
    ‖a • (q : Amb n) - b • (u : Amb n)‖ ^ 2 =
      (a-b)^2 + a*b * ‖(q : Amb n) - u‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real]
  simp [norm_smul, Real.norm_eq_abs, sq_abs, real_inner_smul_left,
    inner_smul_right]
  ring

theorem cutoff_dirichlet (q : Config (Site R R) n) (η : Site R R → ℝ) :
    (∑ e : Bond R, ‖η e.tip • (q e.tip : Amb n) - η e.1 • (q e.1 : Amb n)‖ ^ 2) =
      cutoffPower η q + dirichlet η := by
  simp only [cutoff_sq_identity, cutoffPower, dirichlet, Finset.sum_add_distrib, chord]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  rw [norm_sub_rev]
  ring

theorem vector_coercivity {c C rate : ℝ} {K : Matrix (Site R R) (Site R R) ℝ}
    (hK : IsQuadratic c C rate K) (v : Site R R → Amb n) :
    2*c * (∑ e : Bond R, ‖v e.tip - v e.1‖ ^ 2) ≤
      ∑ x, ∑ y, K x y * inner ℝ (v x) (v y) := by
  let f (i : Fin n) (x : Site R R) : ℝ := (v x) i
  have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
    hK.2.2.1 (f i))
  convert h using 1
  · simp only [dirichlet, ← Finset.mul_sum, PiLp.norm_sq_eq_of_L2,
      Real.norm_eq_abs, sq_abs, PiLp.sub_apply, f]
    rw [Finset.sum_comm]
  · simp only [quadratic, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, f, Finset.mul_sum]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Site R R)))
      (t := (Finset.univ : Finset (Fin n)))]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun y _ => ?_
    ring

theorem quadratic_differences {X : Type*} [Fintype X] {K : Matrix X X ℝ}
    (hsym : K.transpose = K) (hzero : ∀ x, ∑ y, K x y = 0) (f : X → ℝ) :
    quadratic K f = -(∑ x, ∑ y, K x y * (f x - f y)^2)/2 := by
  have hsym' (x y : X) : K y x = K x y := congrFun (congrFun hsym x) y
  have hr : (∑ x, ∑ y, K x y * f x ^ 2) = 0 := by
    simp_rw [← Finset.sum_mul, hzero, zero_mul, Finset.sum_const_zero]
  have hc : (∑ x, ∑ y, K x y * f y ^ 2) = 0 := by
    rw [Finset.sum_comm]
    simpa only [hsym'] using hr
  have h (x y : X) : K x y * (f x - f y)^2 =
      K x y * f x^2 + K x y * f y^2 - 2 * (f x * K x y * f y) := by ring
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hr, hc]
  unfold quadratic
  ring

theorem cutoffPower_nonneg (q : Config (Site R R) n) (η : Site R R → ℝ)
    (hη : ∀ x, 0 ≤ η x) : 0 ≤ cutoffPower η q :=
  Finset.sum_nonneg fun _e _ => mul_nonneg (mul_nonneg (hη _) (hη _)) (sq_nonneg _)

theorem dirichlet_nonneg (η : Site R R → ℝ) : 0 ≤ dirichlet η :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem spin_inner_abs (u v : Sph n) : |inner ℝ (u : Amb n) (v : Amb n)| ≤ 1 := by
  simpa using abs_real_inner_le_norm (u : Amb n) (v : Amb n)

theorem pair_s_eq (u v : Sph n) :
    1 - inner ℝ (u : Amb n) (v : Amb n) = ‖(u : Amb n) - v‖ ^ 2 / 2 := by
  rw [norm_sub_sq_real]
  simp
  ring

theorem chord_chart_bound {τ : ℝ} (q : Config (Site R R) n) (hq : q ∈ chart τ)
    (x y : Site R R) : ‖(q x : Amb n) - q y‖ ≤ τ * siteDist x y := by
  rw [norm_sub_rev, mul_comm τ]
  apply CompactTransfer.pathChord_bound q x y
  intro e _
  exact (hq e).le

end SigmaModel.QuadraticTrace
