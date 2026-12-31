module

import KPZ.Proofs.DiskProblem.Potential
public import KPZ.Statements.Sec08.Moments
import KPZ.Proofs.Foundations.Profile.Periodization
import KPZ.Proofs.Sanity
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# The periodised pair potential in Lemma 8.4

These identities concern the factorisation at Step 2 of the proof of Lemma 8.4 and the
nonnegative, bounded potential used in Steps 3–4.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ

public theorem moments_continuous_periodized_pairPotential (η : Mollifier) {d v : ℝ}
    {l : ℝ≥0∞} (hd : 0 < d) (hl : 0 < l) :
    Continuous (periodize l (pairPotential η d v)) := by
  apply ContDiff.continuous (𝕜 := ℝ)
  apply Foundations.Profile.contDiff_periodize hl (R := d / 4)
  · exact contDiff_const.mul (contDiff_const.mul
      ((KPZ.DiskProblem.contDiff_diskAutocorr η).comp (contDiff_const_smul d⁻¹)))
  · intro x hx
    have hh : 1 / 4 < ‖d⁻¹ • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), ← div_eq_inv_mul, lt_div_iff₀ hd]
      linarith
    simp only [pairPotential, rescale, η.autocorr_eq_zero_of_lt hh, mul_zero]

public theorem moments_periodized_pairPotential_bounds (η : Mollifier) {d v : ℝ}
    {l : ℝ≥0∞} (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hdl : ENNReal.ofReal d ≤ l) (x : Plane) :
    0 ≤ periodize l (pairPotential η d v) x ∧
      periodize l (pairPotential η d v) x ≤ v * rescale d η.autocorr 0 := by
  let f := periodize l (rescale d η)
  have hn (z : Plane) : 0 ≤ f z :=
    tsum_nonneg fun _ => mul_nonneg (inv_nonneg.mpr (sq_nonneg d)) (η.nonneg _)
  have hi (a b : Plane) : IntegrableOn (fun y => f (a - y) * f (b - y)) (cell l) :=
    Foundations.Profile.integrableOn_cell_prod hl (Foundations.Profile.contDiff_rescale η d)
      (fun _ => Foundations.Profile.rescale_vanishes η hd) a b
  have he (a b : Plane) :
      (∫ y in cell l, f (a - y) * f (b - y)) * v =
        periodize l (pairPotential η d v) (a - b) :=
    Foundations.Profile.integral_cell_rescale η hd hl v a b
  rw [← sub_zero x, ← he]
  refine ⟨mul_nonneg (integral_nonneg (fun y => mul_nonneg (hn _) (hn _))) hv, ?_⟩
  have hle := integral_mono (hi x 0) (((hi x x).add (hi 0 0)).div_const 2) fun y => by
    change f (x - y) * f (0 - y) ≤ (f (x - y) * f (x - y) + f (0 - y) * f (0 - y)) / 2
    nlinarith only [sq_nonneg (f (x - y) - f (0 - y))]
  apply (mul_le_mul_of_nonneg_right hle hv).trans_eq
  rw [integral_div]
  change ((∫ y in cell l, (fun y => f (x - y) * f (x - y)) y +
    (fun y => f (0 - y) * f (0 - y)) y) / 2) * v = _
  simp only [integral_add (hi x x) (hi 0 0), div_mul_eq_mul_div, add_mul, he,
    sub_self, add_self_div_two, periodize_pairPotential_zero η v hd hdl, pairPotential]

public theorem moments_continuous_pairSumPotential (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hl : 0 < l) (n : ℕ) :
    Continuous (pairSumPotential η d v l (n := n)) := by
  unfold pairSumPotential
  refine continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ => ?_))
  exact (moments_continuous_periodized_pairPotential η hd hl).comp
    ((continuous_apply i).sub (continuous_apply j))

public theorem moments_pairSumPotential_bounded (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (hdl : ENNReal.ofReal d ≤ l) (n : ℕ) :
    ∃ K : ℝ, ∀ x : Fin n → Plane, |pairSumPotential η d v l x| ≤ K := by
  use ∑ i : Fin n, ∑ _j ∈ Finset.Ioi i, v * rescale d η.autocorr 0
  intro x
  have hb (i j : Fin n) :=
    moments_periodized_pairPotential_bounds η hd hv hl hdl (x i - x j)
  rw [pairSumPotential, abs_of_nonneg (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => (hb i j).1)]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hb i j).2

public theorem moments_pairSumPotential_eq_sum (η : Mollifier) {d : ℝ} (v : ℝ)
    {l : ℝ≥0∞} (hd : 0 < d) (hl : 0 < l) (hdl : ENNReal.ofReal d ≤ l)
    {n : ℕ} (x : Fin n → Plane) :
    pairSumPotential η d v l x = v * ∑ e, (pairFactor η d l e x) ^ 2 := by
  let ρ (p : Fin n × Fin n) := periodize l (rescale d η.autocorr) (x p.1 - x p.2)
  have he (e : {p : Fin n × Fin n // p.1 < p.2}) : (pairFactor η d l e x) ^ 2 = ρ e.1 := by
    apply Real.sq_sqrt
    have hunit : pairPotential η d 1 = rescale d η.autocorr := by
      funext y
      simp only [pairPotential, one_mul]
    simpa only [hunit] using
      (moments_periodized_pairPotential_bounds η hd zero_le_one hl hdl (x e.1.1 - x e.1.2)).1
  simp_rw [he]
  have hsum : (∑ e : {p : Fin n × Fin n // p.1 < p.2}, ρ e.1) =
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ρ (i, j) := by
    rw [← Finset.sum_subtype (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2))]
    · rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi]
    · simp
  rw [hsum]
  simp only [pairSumPotential, ρ, Finset.mul_sum, periodize, ← tsum_mul_left, pairPotential]

end KPZ
