module

public import KPZ.Defs.TrialOperators
import KPZ.Proofs.Foundations.WeakCoordinate.Interpolation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Recover measurability of a coefficient by evaluating the observation at
finitely many fixed coupling values and passing to a limit (Step 3 of the proof of
Theorem 6.4). -/

open Filter MeasureTheory
open scoped Topology

namespace KPZ.Expansion

/-- A polynomial fit at fixed nodes gives a measurable coefficient limit even
when the finite polynomial families were selected pointwise in the parameter. -/
public theorem measurable_of_sampled_polynomials {A : Type*} [MeasurableSpace A]
    (K : ℕ) (x : Fin (K+1) → ℝ) (hx : Function.Injective x)
    (P : ℕ → A → ℕ → ℝ) (Y : ℕ → Fin (K+1) → A → ℝ)
    (hY : ∀ N i, Measurable (Y N i)) (h : ℕ → ℝ) (hh : ∀ N, 0 < h N)
    (ε : ℕ → ℝ) (hε : ∀ N, 0 ≤ ε N)
    (herr : ∀ N i T, |Y N i T - expansionPolynomial K (h N * x i) (P N T)| ≤ ε N)
    (j : Fin (K+1)) (hεj : Tendsto (fun N => ε N / (h N) ^ (j : ℕ)) atTop (𝓝 0))
    (B : A → ℝ) (hP : ∀ T, Tendsto (fun N => P N T j) atTop (𝓝 (B T))) :
    Measurable B := by
  obtain ⟨W,C,hC,hW,hI⟩ := Foundations.expansionCoefficientInterpolation K x hx
  let G (N : ℕ) (T : A) := (∑ i, W j i * Y N i T) / (h N) ^ (j : ℕ)
  have hG (N : ℕ) : Measurable (G N) :=
    (Finset.measurable_sum _ fun i _ => (hY N i).const_mul _).div_const _
  refine measurable_of_tendsto_metrizable' atTop hG ?_
  apply tendsto_pi_nhds.2
  intro T
  have he (N : ℕ) : dist (G N T) (P N T j) ≤ C * (ε N / (h N) ^ (j : ℕ)) := by
    let d := (h N) ^ (j : ℕ)
    have hd : 0 < d := pow_pos (hh N) _
    have hp : d * P N T j = ∑ i, W j i * expansionPolynomial K (h N * x i) (P N T) :=
      hI ℝ (P N T) (h N) (hh N) j
    rw [dist_eq_norm, Real.norm_eq_abs]
    change |(∑ i, W j i * Y N i T) / d - P N T j| ≤ C * (ε N / d)
    rw [div_sub' hd.ne', hp, abs_div, abs_of_nonneg hd.le,
      ← Finset.sum_sub_distrib, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hd.le
    simp_rw [← mul_sub]
    calc
      _ ≤ ∑ i, |W j i * (Y N i T - expansionPolynomial K (h N * x i) (P N T))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |W j i| * ε N := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (herr N i T) (abs_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hW j) (hε N)
  have hzero : Tendsto (fun N => dist (G N T) (P N T j)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => dist_nonneg) he
    simpa only [mul_zero] using hεj.const_mul C
  have hlim : Tendsto (fun N => dist (P N T j) (B T)) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp (hP T)
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) (fun N => dist_triangle _ (P N T j) _)
  simpa only [zero_add] using hzero.add hlim

end KPZ.Expansion
