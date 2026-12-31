module

public import SigmaModel.Statements.Moves.Trace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Projected-flow derivatives (P2:L1541–1547)
The explicit projected flow preserves unit length and satisfies its vector field.
-/

public section

namespace SigmaModel.PairTrace

open Compact
open scoped InnerProductSpace
noncomputable section

private theorem spin_inner_self {n : ℕ} (q : Sph n) :
    ⟪(q : Amb n), (q : Amb n)⟫_ℝ = 1 := by
  simp

private def den (c a : ℝ) := Real.cosh a + c * Real.sinh a
private def num (c a : ℝ) := c * Real.cosh a + Real.sinh a

private theorem den_pos (c a : ℝ) (hc : |c| ≤ 1) : 0 < den c a := by
  have h : |Real.sinh a| < Real.cosh a := by
    rw [abs_lt]
    exact ⟨by
      have := Real.sinh_lt_cosh (-a)
      rw [Real.sinh_neg, Real.cosh_neg] at this
      linarith,
      Real.sinh_lt_cosh a⟩
  have h' : |c * Real.sinh a| ≤ |Real.sinh a| := by
    rw [abs_mul]
    nlinarith [abs_nonneg c, abs_nonneg (Real.sinh a)]
  unfold den
  linarith [neg_abs_le (c * Real.sinh a)]

private theorem den_sq_sub_num_sq (c a : ℝ) :
    den c a ^ 2 - num c a ^ 2 = 1 - c ^ 2 := by
  unfold den num
  have h := Real.cosh_sq_sub_sinh_sq a
  linear_combination (1 - c ^ 2) * h

private theorem inner_bound {n : ℕ} (z q : Sph n) :
    |⟪(z : Amb n), (q : Amb n)⟫_ℝ| ≤ 1 := by
  simpa using abs_real_inner_le_norm (z : Amb n) (q : Amb n)

theorem projectedFlow_norm {n : ℕ} (η t : ℝ) (z q : Sph n) :
    ‖projectedFlow η t z q‖ = 1 := by
  let c := ⟪(z : Amb n), (q : Amb n)⟫_ℝ
  let a := η * t
  have hd := den_pos c a (inner_bound z q)
  have hc : ⟪(q : Amb n), (z : Amb n)⟫_ℝ = c := real_inner_comm _ _
  have h : ‖(q : Amb n) - c • (z : Amb n) + num c a • (z : Amb n)‖ ^ 2 =
      den c a ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, spin_inner_self, hc]
    have he := den_sq_sub_num_sq c a
    simp only [show ⟪(z : Amb n), (q : Amb n)⟫_ℝ = c from rfl]
    linarith [he]
  have hn : ‖(q : Amb n) - c • (z : Amb n) + num c a • (z : Amb n)‖ =
      den c a := by
    nlinarith [norm_nonneg ((q : Amb n) - c • (z : Amb n) +
      num c a • (z : Amb n))]
  change ‖(den c a)⁻¹ • ((q : Amb n) - c • (z : Amb n) +
    num c a • (z : Amb n))‖ = 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), hn]
  exact inv_mul_cancel₀ hd.ne'

theorem projectedFlow_zero {n : ℕ} (η : ℝ) (z q : Sph n) :
    projectedFlow η 0 z q = (q : Amb n) := by
  simp [projectedFlow]

private theorem den_deriv (c η t : ℝ) :
    HasDerivAt (fun t => den c (η * t)) (η * num c (η * t)) t := by
  have h := (hasDerivAt_id t).const_mul η
  convert ((Real.hasDerivAt_cosh (η*t)).comp t h).add
    (((Real.hasDerivAt_sinh (η*t)).comp t h).const_mul c) using 1
  · rfl
  · simp [num]
    ring

private theorem num_deriv (c η t : ℝ) :
    HasDerivAt (fun t => num c (η * t)) (η * den c (η * t)) t := by
  have h := (hasDerivAt_id t).const_mul η
  convert (((Real.hasDerivAt_cosh (η*t)).comp t h).const_mul c).add
    ((Real.hasDerivAt_sinh (η*t)).comp t h) using 1
  · rfl
  · simp [den]
    ring

theorem projectedFlow_deriv {n : ℕ} (η t : ℝ) (z q : Sph n) :
    HasDerivAt (fun t => projectedFlow η t z q)
      (η • ((z : Amb n) - ⟪(z : Amb n), projectedFlow η t z q⟫_ℝ •
        projectedFlow η t z q)) t := by
  let c := ⟪(z : Amb n), (q : Amb n)⟫_ℝ
  let a := η * t
  let w := fun t => (q : Amb n) - c • (z : Amb n) + num c (η*t) • (z : Amb n)
  have hd := den_pos c a (inner_bound z q)
  have hw : HasDerivAt w ((η * den c a) • (z : Amb n)) t :=
    ((num_deriv c η t).smul_const (z : Amb n)).const_add _
  have hi : ⟪(z : Amb n), w t⟫_ℝ = num c a := by
    simp [w, a, inner_add_right, inner_sub_right, real_inner_smul_right, c]
  have h := ((den_deriv c η t).inv hd.ne').smul hw
  have hp : projectedFlow η t z q = (den c a)⁻¹ • w t := rfl
  convert h using 1
  · rfl
  · rw [hp, real_inner_smul_right, hi]
    simp only [smul_sub, smul_smul, Pi.inv_apply]
    rw [show (den c a)⁻¹ * (η * den c a) = η by
      field_simp,
      show η * ((den c a)⁻¹ * num c a * (den c a)⁻¹) =
        η * num c a / den c a ^ 2 by field_simp]
    rw [sub_eq_add_neg, ← neg_smul]
    congr 1
    congr 1
    ring

/-- Read the projected path as a configuration of spins. -/
@[expose] def flowConfig {X : Type*} {n : ℕ} (η : X → ℝ) (z : Sph n) (q : Config X n)
    (t : ℝ) : Config X n :=
  fun x => ⟨projectedFlow (η x) t z (q x), by
    rw [Metric.mem_sphere, dist_zero_right, projectedFlow_norm]⟩

theorem normalizedExtension_flow {X E : Type*} {n : ℕ} [Zero E]
    (η : X → ℝ) (z : Sph n) (q : Config X n) (B : Config X n → E) (t : ℝ) :
    normalizedExtension B (fun x => projectedFlow (η x) t z (q x)) =
      B (flowConfig η z q t) := by
  classical
  have h : ∀ x, projectedFlow (η x) t z (q x) ≠ 0 := by
    intro x hz
    have hn := projectedFlow_norm (η x) t z (q x)
    rw [hz, norm_zero] at hn
    norm_num at hn
  unfold normalizedExtension
  rw [dite_eq_left h]
  congr 1
  funext x
  apply Subtype.ext
  change hat (projectedFlow (η x) t z (q x)) = _
  simp [hat, projectedFlow_norm, flowConfig]

/-- The pair deficit along two projected flows. -/
@[expose] def pairDeficit {n : ℕ} (a b : ℝ) (z u v : Sph n) (t : ℝ) :=
  1 - ⟪projectedFlow a t z u, projectedFlow b t z v⟫_ℝ

theorem pairDeficit_zero {n : ℕ} (a b : ℝ) (z u v : Sph n) :
    pairDeficit a b z u v 0 = 1 - ⟪(u : Amb n), (v : Amb n)⟫_ℝ := by
  simp [pairDeficit, projectedFlow_zero]

theorem pairDeficit_nonneg {n : ℕ} (a b : ℝ) (z u v : Sph n) (t : ℝ) :
    0 ≤ pairDeficit a b z u v t := by
  have h := abs_real_inner_le_norm (projectedFlow a t z u) (projectedFlow b t z v)
  rw [projectedFlow_norm, projectedFlow_norm, one_mul] at h
  unfold pairDeficit
  linarith [le_abs_self ⟪projectedFlow a t z u, projectedFlow b t z v⟫_ℝ]

theorem pairDeficit_deriv {n : ℕ} (a b : ℝ) (z u v : Sph n) (t : ℝ) :
    let U := projectedFlow a t z u
    let V := projectedFlow b t z v
    let r := ⟪U, V⟫_ℝ
    let c := ⟪(z : Amb n), U⟫_ℝ
    let d := ⟪(z : Amb n), V⟫_ℝ
    HasDerivAt (pairDeficit a b z u v) ((a*r-b)*c + (b*r-a)*d) t := by
  dsimp only
  have hu := projectedFlow_deriv a t z u
  have hv := projectedFlow_deriv b t z v
  unfold pairDeficit
  convert ((hu.inner ℝ hv).const_sub 1) using 1
  simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
    real_inner_comm (projectedFlow a t z u) (z : Amb n)]
  ring

private theorem alignment_deriv {n : ℕ} (a t : ℝ) (z u : Sph n) :
    HasDerivAt (fun t => ⟪(z : Amb n), projectedFlow a t z u⟫_ℝ)
      (a * (1 - ⟪(z : Amb n), projectedFlow a t z u⟫_ℝ ^ 2)) t := by
  convert (hasDerivAt_const t (z : Amb n)).inner ℝ (projectedFlow_deriv a t z u) using 1
  simp [inner_sub_right, real_inner_smul_right, pow_two]

theorem pairDeficit_second {n : ℕ} (a b : ℝ) (z u v : Sph n) :
    let r := ⟪(u : Amb n), (v : Amb n)⟫_ℝ
    let c := ⟪(z : Amb n), (u : Amb n)⟫_ℝ
    let d := ⟪(z : Amb n), (v : Amb n)⟫_ℝ
    let k := (a*r-b)*c + (b*r-a)*d
    HasDerivAt (deriv (pairDeficit a b z u v))
      ((a*r-b)*a*(1-c^2) + (b*r-a)*b*(1-d^2) - (a*c+b*d)*k) 0 := by
  let r := fun t => ⟪projectedFlow a t z u, projectedFlow b t z v⟫_ℝ
  let c := fun t => ⟪(z : Amb n), projectedFlow a t z u⟫_ℝ
  let d := fun t => ⟪(z : Amb n), projectedFlow b t z v⟫_ℝ
  let k := fun t => (a*r t-b)*c t + (b*r t-a)*d t
  have hk : deriv (pairDeficit a b z u v) = k :=
    funext fun t => (pairDeficit_deriv a b z u v t).deriv
  have hr : HasDerivAt r (-k 0) 0 := by
    convert (pairDeficit_deriv a b z u v 0).const_sub 1 using 1
    funext t
    simp [r, pairDeficit]
  have hc := alignment_deriv a 0 z u
  have hd := alignment_deriv b 0 z v
  rw [hk]
  convert (((hr.const_mul a).sub_const b).mul hc).add
    (((hr.const_mul b).sub_const a).mul hd) using 1
  simp only [r, c, d, k, projectedFlow_zero]
  ring

end
end SigmaModel.PairTrace
