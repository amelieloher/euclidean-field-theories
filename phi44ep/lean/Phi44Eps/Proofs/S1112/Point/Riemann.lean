module

public import Phi44Eps.Proofs.S1112.Point.Disc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Riemann sums in one variable

Paper `paper/phi44eps.tex`, lines 4183–4193, "the error of the Riemann sum". Sums over `ℤ` are integrals for the counting measure. For a Lipschitz function `f` that vanishes for `|t| ≥ 1` the sum `R⁻¹ ∑_j f(j/R)` differs
from `∫ f` by at most `4L/R` (`riemann_sub_le`). With `Disc.lean` this gives `sum_weight_sub_le`: `R⁻¹ ∑_j weight n (j/R) · Re F(j/R)` differs from `Re F(0)` by at most `C (1+n) M (2⁻ⁿ + 164 (1+n)/R)`.
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs.PointRate

theorem integral_count_eq_sum {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] (S : Finset ι) {f : ι → ℝ} (hf : ∀ x ∉ S, f x = 0) :
    Integrable f Measure.count ∧ ∫ x, f x ∂Measure.count = ∑ x ∈ S, f x := by
  have h2 : ∀ x ∉ (S : Set ι), f x = 0 := fun x hx => hf x (by simpa using hx)
  have h1 : Integrable f Measure.count := integrable_count_iff.2 (summable_of_hasFiniteSupport (S.finite_toSet.subset fun x hx => by
    by_contra h
    exact hx (by simp [h2 x h])))
  refine ⟨h1, ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h2, setIntegral_finset _ h1.integrableOn]
  simp [Measure.real]

/-- The integers `-N, …, N-1`. -/
private def cells (N : ℕ) : Finset ℤ := (Finset.range (2 * N)).image fun k : ℕ => (k : ℤ) - N

private theorem sum_cells (N : ℕ) (f : ℤ → ℝ) : ∑ j ∈ cells N, f j = ∑ k ∈ Finset.range (2 * N), f ((k : ℤ) - N) :=
  Finset.sum_image fun a _ b _ h => by
    have : (a : ℤ) - N = b - N := h
    omega

private theorem abs_ge_of_notMem {N : ℕ} {j : ℤ} (h : j ∉ cells N) : (N : ℝ) ≤ |(j : ℝ)| := by
  have h1 : (N : ℤ) ≤ |j| := by
    by_contra hc
    have h2 := abs_lt.1 (not_le.1 hc)
    exact h (Finset.mem_image.2 ⟨(j + N).toNat, Finset.mem_range.2 (by omega), by omega⟩)
  exact_mod_cast h1

variable {R : ℝ} {f : ℝ → ℝ}

private theorem ceil_le (hR : 1 ≤ R) : R ≤ ⌈R⌉₊ ∧ (⌈R⌉₊ : ℝ) ≤ 2 * R :=
  ⟨Nat.le_ceil R, by linarith [Nat.ceil_lt_add_one (zero_le_one.trans hR)]⟩

private theorem zero_off (hR : 1 ≤ R) (hf : ∀ t, 1 ≤ |t| → f t = 0) : ∀ j ∉ cells ⌈R⌉₊, f (j / R) = 0 := by
  intro j hj
  refine hf _ ?_
  rw [abs_div, abs_of_pos (by linarith : 0 < R), one_le_div (by linarith)]
  exact (ceil_le hR).1.trans (abs_ge_of_notMem hj)

/-- `R⁻¹ ∑_j f(j/R) ≤ 4 sup f` for a function `f` that vanishes for `|t| ≥ 1`. -/
theorem sum_le (hR : 1 ≤ R) (hf : ∀ t, 1 ≤ |t| → f t = 0) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ t, f t ≤ B) :
    Integrable (fun j : ℤ => R⁻¹ * f (j / R)) Measure.count ∧ ∫ j : ℤ, R⁻¹ * f (j / R) ∂Measure.count ≤ 4 * B := by
  have hR0 : 0 < R := by linarith
  obtain ⟨h1, h2⟩ := integral_count_eq_sum (cells ⌈R⌉₊) (f := fun j : ℤ => R⁻¹ * f (j / R)) fun j hj => by rw [zero_off hR hf j hj, mul_zero]
  refine ⟨h1, ?_⟩
  rw [h2, sum_cells]
  calc _ ≤ ∑ _k ∈ Finset.range (2 * ⌈R⌉₊), R⁻¹ * B := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hB _) (by positivity)
    _ = 2 * ⌈R⌉₊ * (R⁻¹ * B) := by simp
    _ ≤ 2 * (2 * R) * (R⁻¹ * B) := by gcongr; exact (ceil_le hR).2
    _ = 4 * B := by field_simp; ring

theorem riemann_sub_le (hR : 1 ≤ R) (hf : ∀ t, 1 ≤ |t| → f t = 0) {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ s t, |f s - f t| ≤ L * |s - t|) :
    |∫ j : ℤ, R⁻¹ * f (j / R) ∂Measure.count - ∫ t, f t| ≤ 4 * L / R := by
  have hR0 : 0 < R := by linarith
  have hc : Continuous f := (LipschitzWith.of_dist_le' fun s t => by simpa only [Real.dist_eq] using hL s t).continuous
  set N := ⌈R⌉₊ with hN
  obtain ⟨hN1, hN2⟩ := ceil_le hR
  rw [(integral_count_eq_sum (cells N) (f := fun j : ℤ => R⁻¹ * f (j / R)) fun j hj => by rw [zero_off hR hf j hj, mul_zero]).2, sum_cells]
  let a : ℕ → ℝ := fun k => ((k : ℝ) - N) / R
  have hstep (k : ℕ) : a (k + 1) - a k = R⁻¹ := by
    simp only [a]
    push_cast
    field_simp
    ring
  have hI : ∫ t, f t = ∑ k ∈ Finset.range (2 * N), ∫ t in a k..a (k + 1), f t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals fun k _ => hc.intervalIntegrable _ _, intervalIntegral.integral_eq_integral_of_support_subset]
    intro t ht
    have h1 : |t| < 1 := by
      by_contra h
      exact ht (hf t (not_lt.1 h))
    have h2 := abs_lt.1 h1
    have h3 : 1 ≤ (N : ℝ) / R := (one_le_div hR0).2 hN1
    have e1 : a 0 = -(N / R) := by simp only [a]; push_cast; ring
    have e2 : a (2 * N) = N / R := by simp only [a]; push_cast; ring
    rw [e1, e2]
    exact ⟨by linarith, by linarith⟩
  rw [hI, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hcell (k : ℕ) : |R⁻¹ * f (((k : ℤ) - N : ℤ) / R) - ∫ t in a k..a (k + 1), f t| ≤ L * R⁻¹ * R⁻¹ := by
    have e : R⁻¹ * f (((k : ℤ) - N : ℤ) / R) = ∫ _t in a k..a (k + 1), f (a k) := by
      rw [intervalIntegral.integral_const, hstep, smul_eq_mul]
      simp [a]
    rw [e, ← intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _)]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a k) (b := a (k + 1)) (C := L * R⁻¹) (f := fun t => f (a k) - f t) fun t ht => by
      rw [uIoc_of_le (by linarith [hstep k, inv_pos.2 hR0])] at ht
      rw [Real.norm_eq_abs]
      refine (hL _ _).trans (mul_le_mul_of_nonneg_left ?_ hL0)
      rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.1])]
      linarith [ht.2, hstep k]
    rwa [hstep, abs_of_pos (inv_pos.2 hR0), Real.norm_eq_abs] at h1
  calc _ ≤ ∑ _k ∈ Finset.range (2 * N), L * R⁻¹ * R⁻¹ := Finset.sum_le_sum fun k _ => hcell k
    _ = 2 * N * (L * R⁻¹ * R⁻¹) := by simp
    _ ≤ 2 * (2 * R) * (L * R⁻¹ * R⁻¹) := by gcongr
    _ = 4 * L / R := by field_simp; ring

/-- The one-variable step on the lattice (line 4191). -/
theorem sum_weight_sub_le {C M : ℝ} {n : ℕ} {F : ℂ → ℂ} (h : IsDisc M F) (hw : IsWeight C n) (hR : 1 ≤ R) :
    |∫ j : ℤ, R⁻¹ * weight n (j / R) * (F ((j / R : ℝ) : ℂ)).re ∂Measure.count - (F 0).re| ≤ C * (1 + n) * M * (1 / 2) ^ n + 4 * (41 * (C * (1 + n) ^ 2 * M)) / R := by
  have hM := h.nonneg
  have hC := hw.one_le
  have h1 := riemann_sub_le hR (f := fun t : ℝ => weight n t * (F t).re) (fun t ht => by simp only [hw.zero t (by linarith), zero_mul]) (by positivity) (h.lipschitz hw)
  have h2 := h.integral_weight_sub_le hw
  simp only [← mul_assoc] at h1
  refine (abs_sub_le _ (∫ t : ℝ, weight n t * (F t).re) _).trans ?_
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  ring

end Phi44Eps.Proofs.PointRate
