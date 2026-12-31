module

public import Phi44.Proofs.S7b.Shift.Kernel

/-! Spatial summation for the old difference with one fluctuating column
(paper line 1626, using the tree estimate of lines 1610–1614). -/

public section

open Finset

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
private theorem shift_rem_kernel_nonneg (r : ℝ) (x y : TorusSite N) : 0 ≤ shiftKernel r x y :=
  Real.exp_nonneg _

omit [NeZero N] in
private theorem shift_rem_kernel_le_one {r : ℝ} (hr : 0 ≤ r) (x y : TorusSite N) :
    shiftKernel r x y ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (coercive_dist_nonneg _ _))

/-- The spatial tree with one fluctuating column. The growth factor can be
at the original growing site `u` or at the fluctuation site `s`. -/
theorem shift_old_error_tree {r : ℝ} (hr : 0 < r)
    (a Y Z h : TorusSite N) (atFluctuation : Bool) :
    (∑ x, ∑ y, ∑ u, ∑ s,
      shiftKernel (r + r) a x * shiftKernel (r + r) a y * shiftKernel (r + r) a u *
      shiftKernel (r + r) x s * shiftKernel (r + r) s Y * shiftKernel (r + r) y Z *
      shiftKernel (r + r) (if atFluctuation then s else u) h) ≤
      coerciveExpMass r ^ 4 * (shiftKernel (r / 3) a Y * shiftKernel (r / 3) a Z *
        shiftKernel (r / 3) a h) := by
  let M := coerciveExpMass r
  let K := shiftKernel r (N := N)
  let q := shiftKernel (r / 3) a Y * shiftKernel (r / 3) a Z * shiftKernel (r / 3) a h
  have hK (x y) : 0 ≤ K x y := shift_rem_kernel_nonneg _ _ _
  have hm (x) : ∑ y, K x y ≤ M := coercive_sum_exp r hr x
  have hK1 (x y) : K x y ≤ 1 := shift_rem_kernel_le_one hr.le _ _
  have hq : 0 ≤ q := by unfold q shiftKernel; positivity
  have hpoint (x y u s : TorusSite N) :
      shiftKernel (r + r) a x * shiftKernel (r + r) a y * shiftKernel (r + r) a u *
        shiftKernel (r + r) x s * shiftKernel (r + r) s Y * shiftKernel (r + r) y Z *
        shiftKernel (r + r) (if atFluctuation then s else u) h ≤
      q * (K a x * K a y * K a u * K x s) := by
    let t := if atFluctuation then s else u
    let d := torusDist a x + torusDist a y + torusDist a u + torusDist x s +
      torusDist s Y + torusDist y Z + torusDist t h
    have hY : torusDist a Y ≤ d := by
      linarith only [coercive_dist_triangle a x s, coercive_dist_triangle a s Y,
        coercive_dist_nonneg a y, coercive_dist_nonneg a u, coercive_dist_nonneg y Z,
        coercive_dist_nonneg t h]
    have hZ : torusDist a Z ≤ d := by
      linarith only [coercive_dist_triangle a y Z, coercive_dist_nonneg a x,
        coercive_dist_nonneg a u, coercive_dist_nonneg x s, coercive_dist_nonneg s Y,
        coercive_dist_nonneg t h]
    have hh : torusDist a h ≤ d := by
      cases atFluctuation with
      | false =>
        change torusDist a h ≤ torusDist a x + torusDist a y + torusDist a u +
          torusDist x s + torusDist s Y + torusDist y Z + torusDist u h
        linarith only [coercive_dist_triangle a u h, coercive_dist_nonneg a x,
          coercive_dist_nonneg a y, coercive_dist_nonneg x s, coercive_dist_nonneg s Y,
          coercive_dist_nonneg y Z]
      | true =>
        change torusDist a h ≤ torusDist a x + torusDist a y + torusDist a u +
          torusDist x s + torusDist s Y + torusDist y Z + torusDist s h
        linarith only [coercive_dist_triangle a x s, coercive_dist_triangle a s h,
          coercive_dist_nonneg a y, coercive_dist_nonneg a u, coercive_dist_nonneg s Y,
          coercive_dist_nonneg y Z]
    have htail : K a x * K a y * K a u * K x s * K s Y * K y Z * K t h ≤
        K a x * K a y * K a u * K x s := by
      calc
        _ ≤ (K a x * K a y * K a u * K x s) * 1 * 1 * 1 :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hK1 s Y)
            (by unfold K shiftKernel; positivity)) (hK1 y Z) (hK _ _)
            (by unfold K shiftKernel; positivity)) (hK1 t h) (hK _ _)
            (by unfold K shiftKernel; positivity)
        _ = _ := by simp only [mul_one]
    have hexp : Real.exp (-r * d) ≤ q := by
      unfold q shiftKernel
      simp only [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left (show torusDist a Y + torusDist a Z +
        torusDist a h ≤ 3 * d by linarith only [hY, hZ, hh]) (show 0 ≤ r / 3 by positivity)
      linarith only [h]
    have heq : shiftKernel (r + r) a x * shiftKernel (r + r) a y * shiftKernel (r + r) a u *
        shiftKernel (r + r) x s * shiftKernel (r + r) s Y * shiftKernel (r + r) y Z *
        shiftKernel (r + r) t h =
        Real.exp (-r * d) * (K a x * K a y * K a u * K x s * K s Y * K y Z * K t h) := by
      unfold K shiftKernel d
      simp only [← Real.exp_add]
      congr 1
      ring
    rw [heq]
    exact mul_le_mul hexp htail (by unfold K shiftKernel; positivity) hq
  calc
    _ ≤ ∑ x, ∑ y, ∑ u, ∑ s, q * (K a x * K a y * K a u * K x s) :=
      sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun u _ => sum_le_sum fun s _ =>
        hpoint x y u s
    _ = q * ∑ x, K a x * (∑ y, K a y) * (∑ u, K a u) * ∑ s, K x s := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      calc
        _ = ∑ y, ∑ u, (q * (K a x * K a y * K a u)) * ∑ s, K x s := by
          exact sum_congr rfl fun y _ => sum_congr rfl fun u _ => by
            simp only [mul_sum]
            exact sum_congr rfl fun s _ => by ring
        _ = ∑ y, (q * (K a x * K a y)) * (∑ u, K a u) * ∑ s, K x s := by
          apply sum_congr rfl
          intro y _
          rw [← sum_mul]
          congr 1
          rw [mul_sum]
          exact sum_congr rfl fun u _ => by ring
        _ = ∑ y, K a y * (q * K a x * (∑ u, K a u) * ∑ s, K x s) :=
          sum_congr rfl fun y _ => by ring
        _ = _ := by rw [← sum_mul]; ring
    _ ≤ q * ∑ x, K a x * M * M * M := by
      apply mul_le_mul_of_nonneg_left _ hq
      apply sum_le_sum
      intro x _
      have hM : 0 ≤ M := (coerciveExpMass_pos hr).le
      have hsum (x) : 0 ≤ ∑ y, K x y := sum_nonneg fun y _ => hK x y
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hm a) (hK a x)) (hm a)
        (hsum a) (mul_nonneg (hK a x) hM)) (hm x) (hsum x) (mul_nonneg (mul_nonneg (hK a x) hM) hM)
    _ = q * ((∑ x, K a x) * M * M * M) := by simp only [sum_mul]
    _ ≤ q * (M * M * M * M) := by
      have hM : 0 ≤ M := (coerciveExpMass_pos hr).le
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hm a) hM) hM) hM) hq
    _ = _ := by change q * (M * M * M * M) = M ^ 4 * q; ring

end Phi44.Proofs
