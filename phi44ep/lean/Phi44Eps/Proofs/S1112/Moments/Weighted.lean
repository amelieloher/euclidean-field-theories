module

public import Phi44Eps.Defs.Core.Running
import Phi44Eps.Proofs.Main.TheoremA.Main
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S8.Mass.Kernels
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Weighted sums of the observations, and the susceptibility at the length `r`

Paper `paper/phi44eps.tex`, lines 3806–3810. If the numbers `E[e^{V|h(x)|}]` are at most `K` for all `x`, and `∑_x v(x) ≤ V`, then `E[e^{∑_x v(x)|h(x)|}] ≤ K`, by Jensen's inequality
(`lintegral_exp_weighted_le`). By Theorem A, `χ_r ≤ C r^α` for the critical field and `r ≥ R₀` (`exists_cutSusceptibility_le`).
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.ScalingMoments

private theorem exp_sum_le {v u : Site → ℝ} (hv : ∀ x, 0 ≤ v x) (B : Finset Site) {V : ℝ} (hV : 0 < V) (hB : ∑ x ∈ B, v x ≤ V) :
    Real.exp (∑ x ∈ B, v x * u x) ≤ (1 - ∑ x ∈ B, v x / V) + ∑ x ∈ B, v x / V * Real.exp (V * u x) := by
  have h1 : 0 ≤ 1 - ∑ x ∈ B, v x / V := by
    rw [← sum_div, sub_nonneg, div_le_one hV]
    exact hB
  have key := convexOn_exp.map_add_sum_le (t := B) (w := fun x => v x / V) (p := fun x => V * u x) (v := 1 - ∑ x ∈ B, v x / V) (q := 0)
    (fun x _ => div_nonneg (hv x) hV.le) (sub_add_cancel _ _) (fun _ _ => Set.mem_univ _) h1 (Set.mem_univ _)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at key
  refine le_trans (le_of_eq (congrArg Real.exp (sum_congr rfl fun x _ => ?_))) key
  field_simp

/-- Jensen's inequality for the exponential of a weighted sum (line 3810). -/
theorem lintegral_exp_weighted_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Field} (hh : Measurable h) {v : Site → ℝ} (hv : ∀ x, 0 ≤ v x)
    (hvs : Summable v) {V K : ℝ} (hV : 0 < V) (hvV : ∑' x, v x ≤ V) (hK : 1 ≤ K) (hE : ∀ x, ∫⁻ ω, ENNReal.ofReal (Real.exp (V * |h ω x|)) ∂P ≤ ENNReal.ofReal K)
    (hs : ∀ᵐ ω ∂P, Summable fun x => v x * |h ω x|) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∑' x, v x * |h ω x|)) ∂P ≤ ENNReal.ofReal K := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hma (x : Site) : Measurable fun ω => |h ω x| := continuous_abs.measurable.comp ((measurable_pi_apply x).comp hh)
  have hme (x : Site) : Measurable fun ω => ENNReal.ofReal (Real.exp (V * |h ω x|)) := ((hma x).const_mul V).exp.ennreal_ofReal
  have hms (n : ℕ) : Measurable fun ω => ENNReal.ofReal (Real.exp (∑ x ∈ box n, v x * |h ω x|)) :=
    (Finset.measurable_fun_sum _ fun x _ => (hma x).const_mul _).exp.ennreal_ofReal
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => ENNReal.ofReal (Real.exp (∑ x ∈ box n, v x * |h ω x|))) atTop (𝓝 (ENNReal.ofReal (Real.exp (∑' x, v x * |h ω x|)))) :=
    hs.mono fun ω hω => (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp (hω.hasSum.comp FreeState.tendsto_box))
  have hb (n : ℕ) : ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ x ∈ box n, v x * |h ω x|)) ∂P ≤ ENNReal.ofReal K := by
    have hB : ∑ x ∈ box n, v x ≤ V := (hvs.sum_le_tsum _ fun x _ => hv x).trans hvV
    have h1 : 0 ≤ 1 - ∑ x ∈ box n, v x / V := by
      rw [← sum_div, sub_nonneg, div_le_one hV]
      exact hB
    have hw (x : Site) : 0 ≤ v x / V := div_nonneg (hv x) hV.le
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ x ∈ box n, v x * |h ω x|)) ∂P
        ≤ ∫⁻ ω, (ENNReal.ofReal (1 - ∑ x ∈ box n, v x / V) + ∑ x ∈ box n, ENNReal.ofReal (v x / V) * ENNReal.ofReal (Real.exp (V * |h ω x|))) ∂P := by
          refine lintegral_mono fun ω => (ENNReal.ofReal_le_ofReal (exp_sum_le hv (box n) hV hB)).trans_eq ?_
          rw [ENNReal.ofReal_add h1 (sum_nonneg fun x _ => mul_nonneg (hw x) (Real.exp_pos _).le), ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (hw x) (Real.exp_pos _).le]
          exact congrArg _ (sum_congr rfl fun x _ => ENNReal.ofReal_mul (hw x))
      _ = ENNReal.ofReal (1 - ∑ x ∈ box n, v x / V) + ∑ x ∈ box n, ENNReal.ofReal (v x / V) * ∫⁻ ω, ENNReal.ofReal (Real.exp (V * |h ω x|)) ∂P := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_finsetSum _ fun x _ => (hme x).const_mul _]
          exact congrArg _ (sum_congr rfl fun x _ => lintegral_const_mul _ (hme x))
      _ ≤ ENNReal.ofReal (1 - ∑ x ∈ box n, v x / V) + ∑ x ∈ box n, ENNReal.ofReal (v x / V) * ENNReal.ofReal K := by
          gcongr with x
          exact hE x
      _ = ENNReal.ofReal ((1 - ∑ x ∈ box n, v x / V) + (∑ x ∈ box n, v x / V) * K) := by
          rw [← sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun x _ => hw x, ← ENNReal.ofReal_mul (sum_nonneg fun x _ => hw x),
            ENNReal.ofReal_add h1 (mul_nonneg (sum_nonneg fun x _ => hw x) hK0)]
      _ ≤ ENNReal.ofReal K := ENNReal.ofReal_le_ofReal (by nlinarith)
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (∑' x, v x * |h ω x|)) ∂P
      = ∫⁻ ω, liminf (fun n => ENNReal.ofReal (Real.exp (∑ x ∈ box n, v x * |h ω x|))) atTop ∂P := lintegral_congr_ae (hlim.mono fun ω h => h.liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ x ∈ box n, v x * |h ω x|)) ∂P) atTop := lintegral_liminf_le hms
    _ ≤ _ := liminf_le_of_le (by isBoundedDefault) fun b hb' => by
        obtain ⟨n, hn⟩ := hb'.exists
        exact hn.trans (hb n)

/-- `χ_r ≤ C r^α` for the critical field and `r ≥ R₀` (line 3806, from Theorem A). -/
theorem exists_cutSusceptibility_le : ∃ C R₀ ε₀ : ℝ, 0 ≤ C ∧ 1 ≤ R₀ ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ g : ℝ≥0∞, 0 < g → ∀ r : ℝ, R₀ ≤ r →
    cutSusceptibility ε g (criticalMass ε g) r ≤ ENNReal.ofReal (C * r ^ alphaExp ε) := by
  obtain ⟨R₁, hR₁, H⟩ := criticalPoint
  obtain ⟨c, C, ε₀, hc, hC, hε₀, H⟩ := H (max R₁ 1) (le_max_left _ _)
  obtain ⟨m, hm, M, hM⟩ := InsertionMass.exists_cutMass_bounds (le_refl (1 : ℝ))
  refine ⟨(1 + C * (C * 2)) / m, max R₁ 1, min ε₀ (1 / 5), by positivity, le_max_right _ _, by positivity, fun ε h0 h1 g hg r hr => ?_⟩
  have hR : 0 < max R₁ 1 := one_pos.trans_le (le_max_right _ _)
  have hr0 : 0 < r := hR.trans_le hr
  obtain ⟨hW, -, -, H1, -⟩ := H ε h0 (h1.trans_le (min_le_left _ _)) g hg
  obtain ⟨-, h3, -, -, -, -, h4⟩ := H1 r hr
  have hε5 : ε < 1 / 5 := h1.trans_le (min_le_right _ _)
  have h5 : 0 ≤ Real.log (r / max R₁ 1) := Real.log_nonneg ((one_le_div hR).2 hr)
  have h6 : (1 + Real.log (r / max R₁ 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h7 : runningCoupling ε g (criticalMass ε g) r ≤ C * 2 := h4.trans (mul_le_mul_of_nonneg_left (by linarith) hC.le)
  have h8 : runningMass ε g (criticalMass ε g) r ≤ 1 + C * (C * 2) := h3.trans (by have := mul_le_mul_of_nonneg_left h7 hC.le; linarith)
  have hchi : 0 ≤ cutChi ε g (criticalMass ε g) r := ENNReal.toReal_nonneg
  have hr1 : 0 < r ^ alphaExp ε := by positivity
  have e : cutMass ε r = (r ^ alphaExp ε)⁻¹ * cutMass ε 1 := by
    rw [cutMass, cutMass, Real.rpow_neg hr0.le, Real.one_rpow]
    ring
  rw [runningMass, e] at h8
  have h9 : cutChi ε g (criticalMass ε g) r ≤ (1 + C * (C * 2)) / m * r ^ alphaExp ε := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    have h10 := mul_le_mul_of_nonneg_left (hM ε ⟨h0.le, hε5.le⟩).1 hchi
    refine h10.trans ?_
    have h11 := mul_le_mul_of_nonneg_right h8 hr1.le
    refine le_trans (le_of_eq ?_) h11
    field_simp
  rw [← ENNReal.ofReal_toReal (hW.cutSusceptibility_lt_top r hr0).ne]
  exact ENNReal.ofReal_le_ofReal h9

end Phi44Eps.Proofs.ScalingMoments
