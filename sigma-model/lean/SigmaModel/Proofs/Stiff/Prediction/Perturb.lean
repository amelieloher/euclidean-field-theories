module

public import SigmaModel.Defs.Pred.Matrix
public import SigmaModel.Proofs.Stiff.Prediction.Basics
import SigmaModel.Proofs.Compact.GridFacts.Weights
import SigmaModel.Proofs.Compact.MinimumMatch.GridGeometry
import SigmaModel.Proofs.Pred.Distance.PlaneGeometry
import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
import Mathlib.Tactic.Ring

/-!
# Inverse and predictions under a small change of the form, for `UniformPrediction`

P2:L2363–2379. If `K - K₀` is small in the row norm with weight `exp (a d / L)`, the covariance
and prediction bounds of the observation of `K₀` hold for `K` with slightly larger constants.
The change `C - C₀` is small in the weighted norm, and the prediction changes by `(C - C₀) Qᵀ`.
-/

public section

open SigmaModel.Compact
open scoped Matrix

namespace SigmaModel.UniformPrediction

/-- The weighted row norm of a covariance with `|C₀| ≤ D L² exp (-r d / L)`. -/
@[expose] noncomputable def rowConst (r D L : ℝ) : ℝ := D * L ^ 2 * (2 * (1 + 2 * L / r)) ^ 2

theorem rowConst_nonneg {r D L : ℝ} (hD : 0 ≤ D) : 0 ≤ rowConst r D L := by
  unfold rowConst
  positivity

private theorem covariance_row {R : ℕ} [NeZero R] {C₀ : Matrix (Site R R) (Site R R) ℝ}
    {a r D L : ℝ} (hr : 0 < r) (hD : 0 < D) (hL : 0 < L) (har : a ≤ r / 2)
    (hC₀ : ∀ x y, |C₀ x y| ≤ D * L ^ 2 * Real.exp (-r * siteDist x y / L)) (x : Site R R) :
    ∑ y, |C₀ x y| * Real.exp (a / L * siteDist x y) ≤ rowConst r D L := by
  have hrate : 0 < r / (2 * L) := by positivity
  have hone : 1 / (r / (2 * L)) = 2 * L / r := one_div_div _ _
  calc
    _ ≤ ∑ y, D * L ^ 2 * Real.exp (-(r / (2 * L)) * siteDist x y) := by
      refine Finset.sum_le_sum fun y _ => ?_
      refine (mul_le_mul_of_nonneg_right (hC₀ x y) (Real.exp_nonneg _)).trans ?_
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hd : 0 ≤ (siteDist x y : ℝ) / L := by positivity
      have h := mul_le_mul_of_nonneg_right har hd
      have e1 : -r * (siteDist x y : ℝ) / L = -(r * (siteDist x y / L)) := by ring
      have e2 : a / L * (siteDist x y : ℝ) = a * (siteDist x y / L) := by ring
      have e3 : -(r / (2 * L)) * (siteDist x y : ℝ) = -(r / 2 * (siteDist x y / L)) := by
        ring
      rw [e1, e2, e3]
      linarith
    _ ≤ _ := by
      rw [← Finset.mul_sum, rowConst, ← hone]
      exact mul_le_mul_of_nonneg_left (site_exp_sum hrate x) (by positivity)

/-- The change of the covariance, in entries. -/
private theorem covariance_change {g : Grid} {φ : ℝ → ℝ} (K₀ K : Matrix g.X g.X ℝ)
    {a r D t : ℝ} (ha : 0 < a) (hr : 0 < r) (hD : 0 < D) (hL : 1 ≤ (g.L : ℝ))
    (har : a ≤ r / 2)
    (hC₀ : ∀ x y, |g.C φ K₀ x y| ≤ D * (g.L : ℝ) ^ 2 *
      Real.exp (-r * siteDist x y / g.L))
    (hA₀ : g.C φ K₀ * g.A φ K₀ = 1) (hA : g.A φ K * g.C φ K = 1)
    (hΔ : ∀ x, ∑ y, |(K - K₀) x y| * Real.exp (a / g.L * siteDist x y) ≤ t) (ht : 0 ≤ t)
    (h1 : rowConst r D g.L * t ≤ 1 / 2)
    (h2 : 2 * rowConst r D g.L ^ 2 * t ≤ 1 / g.L) (x y : g.X) :
    |g.C φ K x y - g.C φ K₀ x y| ≤ 1 / g.L * Real.exp (-(a / g.L) * siteDist x y) := by
  have hLpos : (0 : ℝ) < g.L := zero_lt_one.trans_le hL
  have hsplit : g.A φ K = g.A φ K₀ + (K - K₀) := by
    unfold Grid.A
    abel
  have hid : g.C φ K = g.C φ K₀ - g.C φ K₀ * (K - K₀) * g.C φ K := by
    have h : g.C φ K₀ = g.C φ K + g.C φ K₀ * (K - K₀) * g.C φ K := by
      calc
        g.C φ K₀ = g.C φ K₀ * (g.A φ K * g.C φ K) := by rw [hA, Matrix.mul_one]
        _ = _ := by
          rw [hsplit, Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_assoc, hA₀,
            Matrix.one_mul, ← Matrix.mul_assoc]
    exact eq_sub_of_add_eq h.symm
  have h := inverse_perturbation (X := g.X) (d := fun x y => (siteDist x y : ℝ))
    (fun x y z => by exact_mod_cast Bg.PathGeometry.dist_triangle x y z)
    (div_nonneg ha.le hLpos.le) (g.C φ K) (g.C φ K₀) (K - K₀) hid
    (covariance_row hr hD hLpos har hC₀) hΔ (rowConst_nonneg hD.le) ht h1 x y
  exact h.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _))

/-- Covariance and prediction bounds after a small change of the form. -/
theorem perturbed_prediction {g : Grid} (hg : g.Legal) (hL10 : 10 ≤ g.L) {φ : ℝ → ℝ}
    (hφ : IsBump φ) (K₀ K : Matrix g.X g.X ℝ) {a r D t : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hD : 0 < D) (har : a ≤ r / 2)
    (hC₀ : ∀ x y, |g.C φ K₀ x y| ≤ D * (g.L : ℝ) ^ 2 *
      Real.exp (-r * siteDist x y / g.L))
    (hP₀ : g.PredictionBound φ K₀ r D)
    (hA₀ : g.C φ K₀ * g.A φ K₀ = 1) (hA : g.A φ K * g.C φ K = 1)
    (hΔ : ∀ x, ∑ y, |(K - K₀) x y| * Real.exp (a / g.L * siteDist x y) ≤ t) (ht : 0 ≤ t)
    (h1 : rowConst r D g.L * t ≤ 1 / 2)
    (h2 : 2 * rowConst r D g.L ^ 2 * t ≤ 1 / g.L) :
    (∀ x y, |g.C φ K x y| ≤ (D + 1) * (g.L : ℝ) ^ 2 *
      Real.exp (-a * siteDist x y / g.L)) ∧
    g.PredictionBound φ K a (D + 3 * Real.exp (3 * a)) := by
  have hL : (1 : ℝ) ≤ g.L := by exact_mod_cast (show 1 ≤ g.L by omega)
  have hLpos : (0 : ℝ) < g.L := zero_lt_one.trans_le hL
  have hdiff := covariance_change K₀ K ha hr hD hL har hC₀ hA₀ hA hΔ ht h1 h2
  have harr : a ≤ r := by linarith
  constructor
  · intro x y
    have hinv : 1 / (g.L : ℝ) ≤ (g.L : ℝ) ^ 2 := by
      rw [div_le_iff₀ hLpos]
      nlinarith [mul_le_mul hL hL zero_le_one hLpos.le]
    have he : -(a / g.L) * (siteDist x y : ℝ) = -a * siteDist x y / g.L := by ring
    have hexp : Real.exp (-r * siteDist x y / g.L) ≤
        Real.exp (-a * siteDist x y / g.L) := by
      refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hLpos.le)
      exact mul_le_mul_of_nonneg_right (neg_le_neg harr) (Nat.cast_nonneg _)
    have h₀ := (hC₀ x y).trans (mul_le_mul_of_nonneg_left hexp (by positivity))
    have h₁ := hdiff x y
    rw [he] at h₁
    have h₁' := h₁.trans (mul_le_mul_of_nonneg_right hinv (Real.exp_nonneg _))
    have htri := abs_add_le (g.C φ K x y - g.C φ K₀ x y) (g.C φ K₀ x y)
    rw [sub_add_cancel] at htri
    linarith
  · intro x Y μ
    let E (z : g.X) := g.P φ K z Y - g.P φ K₀ z Y
    have hE (z : g.X) : |E z| ≤ 1 / g.L * Real.exp (2 * a) *
        Real.exp (-a * siteDist (g.index z) Y) := by
      have hsum : E z = ∑ y, (g.C φ K z y - g.C φ K₀ z y) * g.Q φ Y y := by
        simp only [E, Grid.P, Matrix.mul_apply, Matrix.transpose_apply,
          ← Finset.sum_sub_distrib, sub_mul]
      have hterm (y : g.X) : |(g.C φ K z y - g.C φ K₀ z y) * g.Q φ Y y| ≤
          1 / g.L * Real.exp (2 * a) * Real.exp (-a * siteDist (g.index z) Y) *
            g.Q φ Y y := by
        have hq := CompactGridFacts.Q_nonneg hφ g Y y
        rw [abs_mul, abs_of_nonneg hq]
        by_cases hy : g.index y = Y
        · refine mul_le_mul_of_nonneg_right ((hdiff z y).trans ?_) hq
          rw [mul_assoc, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          have h := Pred.Distance.finite_index_dist g hg z y
          rw [hy] at h
          have h' : (siteDist (g.index z) Y : ℝ) - 2 ≤ siteDist z y / g.L := by
            rw [le_div_iff₀ hLpos, mul_comm]
            exact h
          have h'' := mul_le_mul_of_nonneg_left h' ha.le
          have e : -(a / g.L) * (siteDist z y : ℝ) = -(a * (siteDist z y / g.L)) := by ring
          rw [e]
          linarith
        · have h0 : g.Q φ Y y = 0 := by simp [Grid.Q, Grid.raw, hy]
          rw [h0, mul_zero, mul_zero]
      rw [hsum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun y _ => hterm y).trans_eq ?_)
      rw [← Finset.mul_sum, CompactGridFacts.Q_sum hφ hg hL10, mul_one]
    let x' := x + step g.fine g.fine μ
    let W := Real.exp (-a * siteDist (g.index x) Y)
    have hW : 0 < W := Real.exp_pos _
    have hnext : Real.exp (-a * siteDist (g.index x') Y) ≤ Real.exp a * W := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1' := Bg.PathGeometry.dist_triangle (g.index x) (g.index x') Y
      have h2' : siteDist (g.index x) (g.index x') ≤ 1 :=
        (CompactMinimumComparison.index_dist_le g hg x x').trans
          (Bg.PathGeometry.dist_step_le (x, μ))
      have h3 : (siteDist (g.index x) Y : ℝ) ≤ siteDist (g.index x') Y + 1 := by
        exact_mod_cast (show siteDist (g.index x) Y ≤ siteDist (g.index x') Y + 1 by omega)
      have := mul_le_mul_of_nonneg_left h3 ha.le
      linarith
    have h₀ := hP₀ x Y μ
    have hexp : Real.exp (-r * siteDist (g.index x) Y) ≤ W :=
      Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg harr) (Nat.cast_nonneg _))
    have h₀' := h₀.trans (mul_le_mul_of_nonneg_left hexp hD.le)
    have hx : |E x| ≤ 1 / g.L * Real.exp (2 * a) * W := hE x
    have hx' : |E x'| ≤ 1 / g.L * Real.exp (2 * a) * (Real.exp a * W) :=
      (hE x').trans (mul_le_mul_of_nonneg_left hnext (by positivity))
    have he1 : g.P φ K x Y = g.P φ K₀ x Y + E x := by simp [E]
    have he2 : g.P φ K x' Y - g.P φ K x Y =
        (g.P φ K₀ x' Y - g.P φ K₀ x Y) + (E x' - E x) := by
      simp only [E]
      ring
    change |g.P φ K x Y| + g.L * |g.P φ K x' Y - g.P φ K x Y| ≤
      (D + 3 * Real.exp (3 * a)) * W
    change |g.P φ K₀ x Y| + g.L * |g.P φ K₀ x' Y - g.P φ K₀ x Y| ≤ D * W at h₀'
    rw [he2, he1]
    have t1 := abs_add_le (g.P φ K₀ x Y) (E x)
    have t2 := abs_add_le (g.P φ K₀ x' Y - g.P φ K₀ x Y) (E x' - E x)
    have t3 := abs_sub (E x') (E x)
    have t4 := mul_le_mul_of_nonneg_left (t2.trans (add_le_add le_rfl t3)) hLpos.le
    have t5 := mul_le_mul_of_nonneg_left (add_le_add hx' hx) hLpos.le
    have ecancel : (g.L : ℝ) * (1 / g.L * Real.exp (2 * a) * (Real.exp a * W) +
        1 / g.L * Real.exp (2 * a) * W) =
        Real.exp (3 * a) * W + Real.exp (2 * a) * W := by
      have e3 : Real.exp (3 * a) = Real.exp (2 * a) * Real.exp a := by
        rw [← Real.exp_add]
        ring_nf
      rw [e3]
      field_simp
    have h23 : Real.exp (2 * a) * W ≤ Real.exp (3 * a) * W :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hW.le
    have h1L : 1 / g.L * Real.exp (2 * a) * W ≤ Real.exp (3 * a) * W := by
      refine le_trans ?_ h23
      refine mul_le_mul_of_nonneg_right ?_ hW.le
      exact mul_le_of_le_one_left (Real.exp_nonneg _) ((div_le_one hLpos).2 hL)
    rw [mul_add] at t4
    linarith

end SigmaModel.UniformPrediction
