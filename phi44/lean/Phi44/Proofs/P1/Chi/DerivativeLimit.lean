module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Passing to the limit in the moving-stop derivative

The fixed-level comparison and the tangent ratio imply convergence of the
normalized derivative at the stop (paper lines 3006–3008). The cube root
of the inverse-coupling slope supplies the remaining factor.
-/

open Filter
open scoped Topology

namespace Phi44.Proofs

/-- At each fixed comparison level there is a limiting normalized derivative.
A tail error going to zero in the comparison level gives the limit at the
moving stop itself. -/
public theorem chi_moving_z_tendsto {Z : ℕ → ℝ} {a : ℝ} {z : ℕ → ℝ} {w : ℕ → ℕ → ℝ}
    {e : ℕ → ℝ} (hZ : Tendsto Z atTop (𝓝 a)) (he : Tendsto e atTop (𝓝 0))
    (hw : ∀ i, Tendsto (w i) atTop (𝓝 (Z i)))
    (hzw : ∀ i, ∀ᶠ k in atTop, |z k - w i k| ≤ e i) :
    Tendsto z atTop (𝓝 a) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hε₃ : 0 < ε / 3 := by positivity
  obtain ⟨i, hi, hei⟩ :=
    ((Metric.tendsto_nhds.mp hZ (ε / 3) hε₃).and (he.eventually_lt_const hε₃)).exists
  filter_upwards [hzw i, Metric.tendsto_nhds.mp (hw i) (ε / 3) hε₃] with k hk hki
  rw [Real.dist_eq]
  have h₁ : |w i k - Z i| < ε / 3 := by simpa only [Real.dist_eq] using hki
  have h₂ : |Z i - a| < ε / 3 := by simpa only [Real.dist_eq] using hi
  have hsum : z k - a = (z k - w i k) + (w i k - Z i) + (Z i - a) := by ring
  rw [hsum]
  have hb : |(z k - w i k) + (w i k - Z i) + (Z i - a)| ≤
      |z k - w i k| + |w i k - Z i| + |Z i - a| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith only [hb, hk, hei, h₁, h₂]

/-- The inverse-coupling slope and the normalized mass derivative give the
limit of the derivative divided by the stop scale. -/
public theorem chi_derivative_factor_limit {D z u x : ℕ → ℝ} {β Z : ℝ}
    (hβ : 0 < β) (hZ : 0 < Z)
    (hu : ∀ᶠ k in atTop, 0 < u k) (hx : ∀ᶠ k in atTop, 0 < x k)
    (hcoupling : Tendsto (fun k => (x k)⁻¹ / (u k)) atTop (𝓝 β))
    (hz : Tendsto z atTop (𝓝 Z))
    (hprecision : Tendsto D atTop (𝓝 1)) :
    Tendsto (fun k => D k / (z k * (x k * u k) ^ (1 / 3 : ℝ))) atTop (𝓝 (β ^ (1 / 3 : ℝ) / Z)) := by
  have hc := (Real.continuousAt_rpow_const β (1 / 3 : ℝ) (Or.inl hβ.ne')).tendsto.comp hcoupling
  have hh := (hprecision.mul hc).div hz hZ.ne'
  rw [one_mul] at hh
  refine hh.congr' ?_
  filter_upwards [hu, hx] with k huk hxk
  change D k * ((x k)⁻¹ / u k) ^ (1 / 3 : ℝ) / z k = _
  rw [div_eq_mul_inv ((x k)⁻¹), ← mul_inv, Real.inv_rpow (mul_nonneg hxk.le huk.le)]
  simp only [div_eq_mul_inv, mul_inv, mul_assoc]
  ring

end Phi44.Proofs
