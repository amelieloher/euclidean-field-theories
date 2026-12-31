module

public import SigmaModel.Defs.Drift.Expansion
public import SigmaModel.Proofs.Bg.Complex.Laplace.LaplaceLog
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Laplace bounds for `DriftTorusIntegrals`

The Gaussian majorants and logarithm in L2458–L2467. The integral estimate is
`Bg.LaplaceTwo.proof`, the repository port of the second-order estimate in
an earlier survey.
-/

public section

open MeasureTheory Set Filter Asymptotics
open scoped Topology

namespace SigmaModel.DriftTorus

theorem gaussian_moment {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {c : ℝ} (hc : 0 < c) (m : ℕ) :
    Integrable (fun u : E => (1 + ‖u‖) ^ m * Real.exp (-(c * ‖u‖ ^ 2))) μ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hμ : IsFiniteMeasure μ := ⟨(Set.toFinite (univ : Set E)).isCompact.measure_lt_top⟩
    have he (u : E) : u = 0 := Subsingleton.elim _ _
    simp [he]
  let d := Module.finrank ℝ E - 1
  apply (integrable_fun_norm_addHaar (f := fun r => (1+r)^m * Real.exp (-(c*r^2))) μ).mpr
  change IntegrableOn (fun r : ℝ => r ^ d * ((1 + r) ^ m * Real.exp (-(c * r ^ 2))))
    (Ioi 0)
  let g (r : ℝ) := (2 : ℝ)^m * (r ^ d * Real.exp (-c * r^2) +
    r ^ (d+m) * Real.exp (-c * r^2))
  have h (k : ℕ) : IntegrableOn (fun r : ℝ => r ^ k * Real.exp (-c * r^2)) (Ioi 0) := by
    have hk : (-1 : ℝ) < (k : ℝ) := (by norm_num : (-1 : ℝ) < 0).trans_le (Nat.cast_nonneg k)
    simpa only [Real.rpow_natCast] using (integrableOn_rpow_mul_exp_neg_mul_sq hc hk)
  refine ((h d).add (h (d+m))).const_mul ((2:ℝ)^m) |>.mono'
    (by fun_prop) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
  change 0 < r at hr
  change ‖r ^ d * ((1 + r) ^ m * Real.exp (-(c * r ^ 2)))‖ ≤ g r
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [g, neg_mul, pow_add]
  by_cases h₁ : r ≤ 1
  · have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + r) (by linarith : 1+r ≤ 2) m
    rw [mul_add]
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    calc
      _ ≤ r ^ d * ((2 : ℝ)^m * Real.exp (-(c*r^2))) := by gcongr
      _ = _ := by ring
  · have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + r) (by linarith : 1+r ≤ 2*r) m
    rw [mul_add]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    calc
      _ ≤ r ^ d * ((2*r)^m * Real.exp (-(c*r^2))) := by gcongr
      _ = _ := by rw [mul_pow]; ring

private theorem exp_tail_scaled {b l : ℝ} (hb : 0 < b) :
    (fun t : ℝ => Real.exp (-b / t) / t ^ l) =O[𝓝[>] 0] (fun t => t ^ 3) := by
  have h := (isLittleO_exp_neg_mul_rpow_atTop hb (-(l + 3))).isBigO.comp_tendsto
    tendsto_inv_nhdsGT_zero
  obtain ⟨C, _, hC⟩ := h.exists_pos
  have hC := hC.bound
  refine IsBigO.of_bound C ?_
  filter_upwards [hC, self_mem_nhdsWithin] with t ht hp
  have ht₀ : 0 < t := hp
  change ‖Real.exp (-b * t⁻¹)‖ ≤ C * ‖(t⁻¹) ^ (-(l + 3))‖ at ht
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    Real.inv_rpow ht₀.le, Real.rpow_neg ht₀.le, inv_inv, Real.rpow_add ht₀,
    show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at ht
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  rw [div_le_iff₀ (Real.rpow_pos_of_pos ht₀ _), div_eq_mul_inv]
  exact ht.trans_eq (by ring)

/-- After division by the volume scaling, an exponentially small tail preserves all
coefficients of the expansion, and the leading integral supplies the logarithm. -/
theorem log_of_scaled_integral {Z f : ℝ → ℝ} {l z a b δ K : ℝ}
    (hz : 0 < z) (hδ : 0 < δ)
    (h : (fun t => f t - (z + t*a + t^2*b)) =O[𝓝[>] 0] fun t => t^3)
    (htail : ∀ᶠ t in 𝓝[>] (0 : ℝ), |Z t - t ^ l * f t| ≤ K * Real.exp (-δ / t)) :
    ∃ c A B, DriftExpansion (fun t => Real.log (Z t)) l c A B := by
  let g (t : ℝ) := Z t / t ^ l
  have he : (fun t => g t - f t) =O[𝓝[>] 0] (fun t => t ^ 3) := by
    refine (IsBigO.of_bound K ?_ :
      (fun t => g t - f t) =O[𝓝[>] 0] (fun t => Real.exp (-δ / t) / t ^ l)).trans
      (exp_tail_scaled hδ)
    filter_upwards [htail, self_mem_nhdsWithin] with t ht hp
    have hp' : 0 < t := hp
    have ht' := Real.rpow_pos_of_pos hp' l
    rw [show g t - f t = (Z t - t ^ l * f t) / t ^ l by dsimp [g]; field_simp,
      Real.norm_eq_abs, abs_div, abs_of_pos ht', Real.norm_of_nonneg (by positivity)]
    exact (div_le_div_of_nonneg_right ht ht'.le).trans_eq (by ring)
  have hg : (fun t => g t - (z + t*a + t^2*b)) =O[𝓝[>] 0] fun t => t^3 :=
    (he.add h).congr_left (fun t => by ring)
  obtain ⟨hgpos, hlog⟩ := Bg.LaplaceLog.proof g z a b hz hg
  refine ⟨Real.log z, a / z, b / z - (a/z)^2/2, hlog.congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [hgpos, self_mem_nhdsWithin] with t hp ht
  have ht' : 0 < t := ht
  have hZ : Z t = t ^ l * g t := by
    dsimp [g]
    field_simp
  rw [hZ, Real.log_mul (Real.rpow_pos_of_pos ht' _).ne' hp.ne', Real.log_rpow ht']
  ring

end SigmaModel.DriftTorus
