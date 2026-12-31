module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Real analysis for the expansion of the mobility (paper lines 4907–4924)

* `band_log`: if `K₁/r ≤ a'(r) ≤ K₂/r` on `[x, y]`, then `K₁ log(y/x) ≤ a(y) − a(x) ≤ K₂ log(y/x)` (the integral of
  `2‖W_r‖²/r³` over one band, line 4920).
* `hasSum_sub_of_monotone`: a monotone sequence with limit `L` is the sum of its increments.
* `ratio_two_sided`: `|g_{i+1}/g_i − 1| ≤ a` gives `|g_j/g_{j+k} − 1| ≤ 2ka` (line 4914, `|g_j/g_n − 1| ≤ Ckg`).
* `sqrt_upper`, `sqrt_lower`: `(1 ± τ)√(I₀ ± ε) ± D` is within `Kζ` of `√I₀` (line 4912).
-/

open Filter Set
open scoped Topology

namespace Phi44.Proofs.MobilityExpAux

/-- Integration of `K₁/r ≤ a' ≤ K₂/r` over `[x, y]`. -/
public theorem band_log {a : ℝ → ℝ} {x y K₁ K₂ : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hd : ∀ r ∈ Icc x y, DifferentiableAt ℝ a r) (h1 : ∀ r ∈ Icc x y, K₁ / r ≤ deriv a r)
    (h2 : ∀ r ∈ Icc x y, deriv a r ≤ K₂ / r) :
    K₁ * (Real.log y - Real.log x) ≤ a y - a x ∧ a y - a x ≤ K₂ * (Real.log y - Real.log x) := by
  have hpos : ∀ r ∈ Icc x y, r ≠ 0 := fun r hr => (lt_of_lt_of_le hx hr.1).ne'
  have hcont : ∀ K : ℝ, ContinuousOn (fun r => a r - K * Real.log r) (Icc x y) := fun K r hr =>
    ((hd r hr).continuousAt.sub (continuousAt_const.mul (Real.continuousAt_log (hpos r hr)))).continuousWithinAt
  have hdiff : ∀ K : ℝ, DifferentiableOn ℝ (fun r => a r - K * Real.log r) (interior (Icc x y)) := by
    intro K r hr
    rw [interior_Icc] at hr
    have hr' := Ioo_subset_Icc_self hr
    exact ((hd r hr').sub ((Real.differentiableAt_log (hpos r hr')).const_mul K)).differentiableWithinAt
  have hderiv : ∀ K : ℝ, ∀ r ∈ Icc x y, deriv (fun r => a r - K * Real.log r) r = deriv a r - K / r := by
    intro K r hr
    rw [deriv_fun_sub (hd r hr) ((Real.differentiableAt_log (hpos r hr)).const_mul K), deriv_const_mul _
      (Real.differentiableAt_log (hpos r hr)), Real.deriv_log, div_eq_mul_inv]
  have hxI : x ∈ Icc x y := ⟨le_rfl, hxy⟩
  have hyI : y ∈ Icc x y := ⟨hxy, le_rfl⟩
  constructor
  · have hm := monotoneOn_of_deriv_nonneg (convex_Icc x y) (hcont K₁) (hdiff K₁) (fun r hr => by
      rw [interior_Icc] at hr
      rw [hderiv K₁ r (Ioo_subset_Icc_self hr), sub_nonneg]
      exact h1 r (Ioo_subset_Icc_self hr))
    have := hm hxI hyI hxy
    simp only at this
    linarith
  · have hm := antitoneOn_of_deriv_nonpos (convex_Icc x y) (hcont K₂) (hdiff K₂) (fun r hr => by
      rw [interior_Icc] at hr
      rw [hderiv K₂ r (Ioo_subset_Icc_self hr), sub_nonpos]
      exact h2 r (Ioo_subset_Icc_self hr))
    have := hm hxI hyI hxy
    simp only at this
    linarith

/-- Integration of `a' ≤ K/r` over `[x, y]`. -/
public theorem band_log_upper {a : ℝ → ℝ} {x y K : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hd : ∀ r ∈ Icc x y, DifferentiableAt ℝ a r) (h2 : ∀ r ∈ Icc x y, deriv a r ≤ K / r) :
    a y - a x ≤ K * (Real.log y - Real.log x) := by
  have hpos : ∀ r ∈ Icc x y, r ≠ 0 := fun r hr => (lt_of_lt_of_le hx hr.1).ne'
  have hm := antitoneOn_of_deriv_nonpos (convex_Icc x y) (f := fun r => a r - K * Real.log r)
    (fun r hr => ((hd r hr).continuousAt.sub (continuousAt_const.mul
      (Real.continuousAt_log (hpos r hr)))).continuousWithinAt)
    (fun r hr => by
      rw [interior_Icc] at hr
      have hr' := Ioo_subset_Icc_self hr
      exact ((hd r hr').sub ((Real.differentiableAt_log (hpos r hr')).const_mul K)).differentiableWithinAt)
    (fun r hr => by
      rw [interior_Icc] at hr
      have hr' := Ioo_subset_Icc_self hr
      rw [deriv_fun_sub (hd r hr') ((Real.differentiableAt_log (hpos r hr')).const_mul K), deriv_const_mul _
        (Real.differentiableAt_log (hpos r hr')), Real.deriv_log, ← div_eq_mul_inv, sub_nonpos]
      exact h2 r hr')
  have := hm ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy
  simp only at this
  linarith

/-- A monotone sequence converging to `L` is the sum of its increments. -/
public theorem hasSum_sub_of_monotone {u : ℕ → ℝ} {L : ℝ} (hu : Monotone u) (h : Tendsto u atTop (𝓝 L)) :
    HasSum (fun i => u (i + 1) - u i) (L - u 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => sub_nonneg.2 (hu (Nat.le_succ i)))]
  simp_rw [Finset.sum_range_sub]
  exact h.sub_const _

private theorem ratio_bounds {g : ℕ → ℝ} {a : ℝ} (hpos : ∀ i, 0 < g i) (ha1 : a ≤ 1)
    (hstep : ∀ i, |g (i + 1) / g i - 1| ≤ a) (j k : ℕ) :
    (1 - a) ^ k * g j ≤ g (j + k) ∧ g (j + k) ≤ (1 + a) ^ k * g j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := hstep (j + k)
    rw [abs_le] at h
    have hg := hpos (j + k)
    have e : g (j + k + 1) = g (j + k + 1) / g (j + k) * g (j + k) := by field_simp
    have hlo : (1 - a) * g (j + k) ≤ g (j + k + 1) := by
      rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) hg.le
    have hhi : g (j + k + 1) ≤ (1 + a) * g (j + k) := by
      rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) hg.le
    have ha : 0 ≤ a := le_trans (abs_nonneg _) (hstep 0)
    rw [← add_assoc]
    constructor
    · calc (1 - a) ^ (k + 1) * g j = (1 - a) * ((1 - a) ^ k * g j) := by ring
        _ ≤ (1 - a) * g (j + k) := mul_le_mul_of_nonneg_left ih.1 (by linarith)
        _ ≤ _ := hlo
    · calc g (j + k + 1) ≤ (1 + a) * g (j + k) := hhi
        _ ≤ (1 + a) * ((1 + a) ^ k * g j) := mul_le_mul_of_nonneg_left ih.2 (by linarith)
        _ = (1 + a) ^ (k + 1) * g j := by ring

/-- `|g_{i+1}/g_i − 1| ≤ a` and `ka ≤ 1/2` give `(1 − 2ka) g_{j+k} ≤ g_j ≤ (1 + 2ka) g_{j+k}`. -/
public theorem ratio_two_sided {g : ℕ → ℝ} {a : ℝ} (hpos : ∀ i, 0 < g i) (ha : 0 ≤ a)
    (hstep : ∀ i, |g (i + 1) / g i - 1| ≤ a) (j k : ℕ) (hka : k * a ≤ 1 / 2) :
    (1 - 2 * k * a) * g (j + k) ≤ g j ∧ g j ≤ (1 + 2 * k * a) * g (j + k) := by
  have ha1 : a ≤ 1 / 2 ∨ k = 0 := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · exact Or.inr hk
    · left
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
  rcases ha1 with ha1 | hk
  swap
  · subst hk; simp
  obtain ⟨hlo, hhi⟩ := ratio_bounds hpos (by linarith) hstep j k
  have hgj := hpos j
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  constructor
  · -- `(1 + a)^k (1 - ka) ≤ 1`
    have e1 : (1 + a) ^ k ≤ Real.exp (k * a) := by
      rw [Real.exp_nat_mul]  -- `exp (k a) = exp a ^ k`
      exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp a]) k
    have e2 : 1 - k * a ≤ Real.exp (-(k * a)) := by linarith [Real.add_one_le_exp (-(k * a))]
    have e3 : (1 + a) ^ k * (1 - k * a) ≤ 1 := by
      calc (1 + a) ^ k * (1 - k * a) ≤ Real.exp (k * a) * Real.exp (-(k * a)) :=
            mul_le_mul e1 e2 (by linarith) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    have hpk : 0 ≤ (1 + a) ^ k := pow_nonneg (by linarith) k
    have hka0 : 0 ≤ k * a := mul_nonneg hk0 ha
    calc (1 - 2 * k * a) * g (j + k) ≤ (1 - 2 * k * a) * ((1 + a) ^ k * g j) :=
          mul_le_mul_of_nonneg_left hhi (by linarith)
      _ ≤ (1 - k * a) * ((1 + a) ^ k * g j) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ((1 + a) ^ k * (1 - k * a)) * g j := by ring
      _ ≤ 1 * g j := mul_le_mul_of_nonneg_right e3 hgj.le
      _ = g j := one_mul _
  · have e1 : 1 - k * a ≤ (1 - a) ^ k := by
      have := one_add_mul_le_pow (a := -a) (by linarith) k
      simpa [sub_eq_add_neg, mul_neg] using this
    have hka0 : 0 ≤ k * a := mul_nonneg hk0 ha
    calc g j ≤ ((1 + 2 * k * a) * (1 - k * a)) * g j :=
          le_mul_of_one_le_left hgj.le (by nlinarith)
      _ = (1 + 2 * k * a) * ((1 - k * a) * g j) := by ring
      _ ≤ (1 + 2 * k * a) * g (j + k) :=
          mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right e1 hgj.le).trans hlo) (by positivity)

/-- `√(I+ε) ≤ √I + ε/√I`. -/
private theorem sqrt_add_le {I ε : ℝ} (hI : 0 < I) (hε : 0 ≤ ε) :
    Real.sqrt (I + ε) ≤ Real.sqrt I + ε / Real.sqrt I := by
  have hs := Real.sqrt_pos.2 hI
  have hss : Real.sqrt I ^ 2 = I := Real.sq_sqrt hI.le
  rw [Real.sqrt_le_left (by positivity)]
  have : (Real.sqrt I + ε / Real.sqrt I) ^ 2 = I + 2 * ε + (ε / Real.sqrt I) ^ 2 := by
    field_simp
    rw [hss]
    ring
  rw [this]
  nlinarith [sq_nonneg (ε / Real.sqrt I)]

/-- `√I − ε/√I ≤ √(I−ε)` for `0 ≤ ε ≤ I`. -/
private theorem sqrt_sub_ge {I ε : ℝ} (hI : 0 < I) (hε : 0 ≤ ε) (hεI : ε ≤ I) :
    Real.sqrt I - ε / Real.sqrt I ≤ Real.sqrt (I - ε) := by
  have hs := Real.sqrt_pos.2 hI
  have hss : Real.sqrt I ^ 2 = I := Real.sq_sqrt hI.le
  by_cases h0 : Real.sqrt I - ε / Real.sqrt I ≤ 0
  · exact h0.trans (Real.sqrt_nonneg _)
  push Not at h0
  rw [Real.le_sqrt h0.le (by linarith)]
  have : (Real.sqrt I - ε / Real.sqrt I) ^ 2 = I - 2 * ε + ε ^ 2 / I := by
    field_simp
    rw [hss]
    ring
  rw [this]
  have : ε ^ 2 / I ≤ ε := by
    rw [div_le_iff₀ hI]
    nlinarith
  linarith

/-- The upper end: `(1+τ)√(I+ε) + D ≤ √I + Kζ` with `K = √I + 2/√I + 1`, for `ε, τ, D ≤ ζ ≤ 1`. -/
public theorem sqrt_upper {I ε τ D ζ : ℝ} (hI : 0 < I) (hε : 0 ≤ ε) (hεζ : ε ≤ ζ)
    (hτζ : τ ≤ ζ) (hDζ : D ≤ ζ) (hζ1 : ζ ≤ 1) :
    (1 + τ) * Real.sqrt (I + ε) + D ≤
      Real.sqrt I + (Real.sqrt I + 2 / Real.sqrt I + 1) * ζ := by
  have hs := Real.sqrt_pos.2 hI
  have h1 := sqrt_add_le hI hε
  have hζ0 : 0 ≤ ζ := hε.trans hεζ
  have h2 : ε / Real.sqrt I ≤ ζ / Real.sqrt I := div_le_div_of_nonneg_right hεζ hs.le
  have h3 : (1 + τ) * Real.sqrt (I + ε) ≤ (1 + ζ) * (Real.sqrt I + ζ / Real.sqrt I) :=
    mul_le_mul (by linarith) (h1.trans (by linarith)) (Real.sqrt_nonneg _) (by linarith)
  have h4 : ζ * (ζ / Real.sqrt I) ≤ ζ / Real.sqrt I := by
    have : 0 ≤ ζ / Real.sqrt I := by positivity
    nlinarith
  have e : (1 + ζ) * (Real.sqrt I + ζ / Real.sqrt I) =
      Real.sqrt I + ζ * Real.sqrt I + ζ / Real.sqrt I + ζ * (ζ / Real.sqrt I) := by ring
  have e2 : (Real.sqrt I + 2 / Real.sqrt I + 1) * ζ = ζ * Real.sqrt I + 2 * (ζ / Real.sqrt I) + ζ := by ring
  linarith

/-- The lower end: `√I − Kζ ≤ (1−τ)√(I−ε) − D`, for `ε, τ, D ≤ ζ ≤ min 1 I`. -/
public theorem sqrt_lower {I ε τ D ζ : ℝ} (hI : 0 < I) (hε : 0 ≤ ε) (hεζ : ε ≤ ζ)
    (hτζ : τ ≤ ζ) (hDζ : D ≤ ζ) (hζ1 : ζ ≤ 1) (hζI : ζ ≤ I) :
    Real.sqrt I - (Real.sqrt I + 2 / Real.sqrt I + 1) * ζ ≤ (1 - τ) * Real.sqrt (I - ε) - D := by
  have hs := Real.sqrt_pos.2 hI
  have hζ0 : 0 ≤ ζ := hε.trans hεζ
  have h1 := sqrt_sub_ge hI hε (hεζ.trans hζI)
  have h2 : ε / Real.sqrt I ≤ ζ / Real.sqrt I := div_le_div_of_nonneg_right hεζ hs.le
  have hsq := Real.sqrt_nonneg (I - ε)
  have h3 : (1 - ζ) * (Real.sqrt I - ζ / Real.sqrt I) ≤ (1 - τ) * Real.sqrt (I - ε) := by
    by_cases h0 : Real.sqrt I - ζ / Real.sqrt I ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) h0).trans (by nlinarith)
    · push Not at h0
      exact mul_le_mul (by linarith) (by linarith) h0.le (by linarith)
  have h4 : 0 ≤ ζ * (ζ / Real.sqrt I) := by positivity
  have e : (1 - ζ) * (Real.sqrt I - ζ / Real.sqrt I) =
      Real.sqrt I - ζ * Real.sqrt I - ζ / Real.sqrt I + ζ * (ζ / Real.sqrt I) := by ring
  have e2 : (Real.sqrt I + 2 / Real.sqrt I + 1) * ζ = ζ * Real.sqrt I + 2 * (ζ / Real.sqrt I) + ζ := by ring
  have h5 : 0 ≤ ζ / Real.sqrt I := by positivity
  linarith

end Phi44.Proofs.MobilityExpAux
