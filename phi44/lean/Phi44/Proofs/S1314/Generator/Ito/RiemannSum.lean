module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Left Riemann sums of a continuous function

Used in the Lyons–Zheng step of Theorem D (paper line 4946) to pass from finite-dimensional laws of a
reversible process to the law of a time integral along its path.
-/

open Filter Topology Finset

namespace Phi44.Proofs.Generator.Ito

/-- Left Riemann sums with `n + 1` equal pieces converge to the integral of a function that is
continuous on `[s, t]`. -/
public theorem ou_tendsto_riemann_sum {f : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hf : ContinuousOn f (Set.Icc s t)) :
    Tendsto (fun n : ℕ => ((t - s) / (n + 1)) *
      ∑ i ∈ range (n + 1), f (s + i * ((t - s) / (n + 1)))) atTop (𝓝 (∫ r in s..t, f r)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huc := (isCompact_Icc (a := s) (b := t)).uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδf⟩ := huc (ε / (2 * (t - s + 1))) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((t - s) / δ)
  refine ⟨N, fun n hn => ?_⟩
  set h : ℝ := (t - s) / (n + 1) with hh
  have hpos : (0 : ℝ) < n + 1 := by positivity
  have hnh : ((n + 1 : ℕ) : ℝ) * h = t - s := by push_cast; rw [hh]; field_simp
  have hhδ : h < δ := by
    have h1 : (t - s) / δ < n + 1 := by
      calc (t - s) / δ < N := hN
        _ ≤ n := by exact_mod_cast hn
        _ < n + 1 := by linarith
    rw [hh, div_lt_iff₀ hpos]
    rwa [div_lt_iff₀ hδ, mul_comm] at h1
  have hh0 : 0 ≤ h := by rw [hh]; exact div_nonneg (by linarith) hpos.le
  set r : ℕ → ℝ := fun i => s + i * h with hr
  have hrmem : ∀ i ≤ n + 1, r i ∈ Set.Icc s t := by
    intro i hi
    refine ⟨by simp only [hr]; nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)], ?_⟩
    simp only [hr]
    have : (i : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hi
    nlinarith
  have hint : ∀ k < n + 1, IntervalIntegrable f MeasureTheory.volume (r k) (r (k + 1)) := by
    intro k hk
    refine (hf.mono ?_).intervalIntegrable
    exact Set.uIcc_subset_Icc (hrmem k (by omega)) (hrmem (k + 1) (by omega))
  have hsplit : (∫ r' in s..t, f r') = ∑ i ∈ range (n + 1), ∫ r' in (r i)..(r (i + 1)), f r' := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := r) (n := n + 1) hint]
    simp only [hr]
    push_cast
    congr 1
    · simp
    · have := hnh; push_cast at this; linarith
  have hstep : ∀ i : ℕ, r (i + 1) - r i = h := fun i => by simp only [hr]; push_cast; ring
  have hconst : ∀ i : ℕ, (∫ r' in (r i)..(r (i + 1)), f (r i)) = h * f (r i) := fun i => by
    rw [intervalIntegral.integral_const, hstep, smul_eq_mul]
  have hsum : h * ∑ i ∈ range (n + 1), f (r i) = ∑ i ∈ range (n + 1), ∫ r' in (r i)..(r (i + 1)), f (r i) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => (hconst i).symm
  have hdiff : ∀ i ∈ range (n + 1), ‖(∫ r' in (r i)..(r (i + 1)), f r') -
      ∫ r' in (r i)..(r (i + 1)), f (r i)‖ ≤ ε / (2 * (t - s + 1)) * h := by
    intro i hi
    rw [mem_range] at hi
    rw [← intervalIntegral.integral_sub (hint i hi) intervalIntegrable_const]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := r i) (b := r (i + 1))
      (f := fun r' => f r' - f (r i)) (C := ε / (2 * (t - s + 1))) (fun x hx => by
        have hle : r i ≤ r (i + 1) := by have := hstep i; linarith
        rw [Set.uIoc_of_le hle] at hx
        have hx1 : x ∈ Set.Icc s t := by
          have h1 := hrmem i (by omega)
          have h2 := hrmem (i + 1) (by omega)
          exact ⟨by linarith [hx.1, h1.1], by linarith [hx.2, h2.2]⟩
        have := hδf x hx1 (r i) (hrmem i (by omega)) (by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2, hstep i])
        rw [Real.norm_eq_abs, ← Real.dist_eq]; exact this.le)
    rw [hstep i, abs_of_nonneg hh0] at this
    simpa using this
  rw [Real.dist_eq]
  have key : (∑ i ∈ range (n + 1), f (s + i * h)) * h - ∫ r' in s..t, f r' =
      -∑ i ∈ range (n + 1), ((∫ r' in (r i)..(r (i + 1)), f r') -
        ∫ r' in (r i)..(r (i + 1)), f (r i)) := by
    rw [Finset.sum_sub_distrib, ← hsplit, ← hsum]; simp only [hr]; ring
  have hbound : |(∑ i ∈ range (n + 1), f (s + i * h)) * h - ∫ r' in s..t, f r'| ≤
      (n + 1) * (ε / (2 * (t - s + 1)) * h) := by
    rw [key, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i hi => ?_).trans (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; exact le_rfl)
    exact hdiff i hi
  have hfin : (n + 1 : ℝ) * (ε / (2 * (t - s + 1)) * h) < ε := by
    have : (n + 1 : ℝ) * h = t - s := by exact_mod_cast hnh
    calc (n + 1 : ℝ) * (ε / (2 * (t - s + 1)) * h) = ε / (2 * (t - s + 1)) * (t - s) := by
          rw [← this]; ring
      _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
  calc |h * ∑ i ∈ range (n + 1), f (s + i * h) - ∫ r' in s..t, f r'|
      = |(∑ i ∈ range (n + 1), f (s + i * h)) * h - ∫ r' in s..t, f r'| := by rw [mul_comm]
    _ < ε := lt_of_le_of_lt hbound hfin

end Phi44.Proofs.Generator.Ito
