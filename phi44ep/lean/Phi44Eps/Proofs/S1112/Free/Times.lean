module

public import Phi44Eps.Defs.P1a.Scaling
public import Phi44Eps.Proofs.S1112.Free.Mixture
public import Phi44Eps.Proofs.S1112.Free.Symbol
import Phi44Eps.Proofs.Foundations.Riesz.Heat
import Phi44Eps.Proofs.S1112.Free.Laplace
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The heat times of the free field

* `exists_freeTimes`: `𝒢̂_r` is the Laplace transform at `|q|²` of a finite measure on `(0,∞)` of the mass `1/d_r`, the potential measure at `d_r` of a subordinator
  (`paper/phi44eps.tex`, line 4310).
* `rieszTimes ε`: the measure `Γ(α/2)⁻¹ u^{α/2-1} du`, which gives the kernel `𝒢` of `(-Δ)^{-α/2}` and the symbol `|q|^{-α}`.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace Phi44Eps.Proofs.FreeField

private theorem integral_density {S : Set ℝ} (hS : MeasurableSet S) {g : ℝ → ℝ} (hg : Measurable g) (h0 : ∀ u ∈ S, 0 ≤ g u) (f : ℝ → ℝ) :
    ∫ u, f u ∂(volume.restrict S).withDensity (fun u => ENNReal.ofReal (g u)) = ∫ u in S, g u * f u := by
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  refine setIntegral_congr_fun hS fun u hu => ?_
  simp only [ENNReal.toReal_ofReal (h0 u hu), smul_eq_mul]

private theorem integrable_density {S : Set ℝ} (hS : MeasurableSet S) {g : ℝ → ℝ} (hg : Measurable g) (h0 : ∀ u ∈ S, 0 ≤ g u) {f : ℝ → ℝ}
    (hf : IntegrableOn (fun u => g u * f u) S) : Integrable f ((volume.restrict S).withDensity fun u => ENNReal.ofReal (g u)) := by
  rw [integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)]
  refine hf.congr_fun (fun u hu => ?_) hS
  simp only [ENNReal.toReal_ofReal (h0 u hu), smul_eq_mul]

private theorem ae_density {S : Set ℝ} (hS : MeasurableSet S) (hS0 : S ⊆ Ioi 0) (g : ℝ → ℝ) :
    ∀ᵐ u ∂(volume.restrict S).withDensity (fun u => ENNReal.ofReal (g u)), 0 < u :=
  (withDensity_absolutelyContinuous _ _).ae_le ((ae_restrict_iff' hS).2 (.of_forall fun _ hu => hS0 hu))

section

variable {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1)
include hε hε1

/-- `𝒢̂_r` is a Laplace transform in `|q|²`. -/
theorem exists_freeTimes {r : ℝ} (hr : 0 < r) : ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ (∀ᵐ u ∂ν, 0 < u) ∧ ν.real univ = (cutMass ε r)⁻¹ ∧
    mixFourier ν = freeCutFourier ε r := by
  have hβ := half_alpha_ge hε
  have hβ1 := half_alpha_lt hε1
  have hc := subordConst_pos hε hε1
  have hg : Measurable fun u : ℝ => subordConst ε * u ^ (-1 - alphaExp ε / 2) := by fun_prop
  have h0 : ∀ u ∈ Ioc 0 (r ^ 2), 0 ≤ subordConst ε * u ^ (-1 - alphaExp ε / 2) := fun u hu => mul_nonneg hc.le (Real.rpow_nonneg hu.1.le _)
  have hi : IntegrableOn (fun u : ℝ => subordConst ε * u ^ (-1 - alphaExp ε / 2) * u) (Ioc 0 (r ^ 2)) := by
    have h1 : IntegrableOn (fun u : ℝ => u ^ (-(alphaExp ε / 2))) (Ioc 0 (r ^ 2)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).1 (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine IntegrableOn.congr_fun (h1.const_mul (subordConst ε)) (fun u hu => ?_) measurableSet_Ioc
    have h2 : u ^ (-(alphaExp ε / 2)) = u ^ (-1 - alphaExp ε / 2) * u := by
      rw [← Real.rpow_add_one hu.1.ne']
      congr 1
      ring
    simp only [h2, mul_assoc]
  obtain ⟨σ, hσ⟩ := exists_resolvent (ae_density measurableSet_Ioc Ioc_subset_Ioi_self _) (integrable_density measurableSet_Ioc hg h0 hi) (cutMass_pos hε1 hr)
  have hL (t : ℝ) (ht : 0 ≤ t) : ∫ u, Real.exp (-u * t) ∂σ = (cutSym ε r t)⁻¹ := by
    rw [← hσ.eq t ht, integral_density measurableSet_Ioc hg h0, cutSym_eq hε hε1 hr ht, ← integral_const_mul]
    congr 3
    funext u
    ring
  have hfin := hσ.isFiniteMeasure
  have hnn : ∀ᵐ u ∂σ, 0 ≤ u := by
    refine (measure_eq_zero_iff_ae_notMem.1 hσ.nonneg).mono fun u hu => ?_
    simpa using hu
  have hle (t : ℝ) (ht : 0 < t) : σ.real {0} ≤ t ^ (-(alphaExp ε / 2)) := by
    calc σ.real {0} = ∫ u in {0}, Real.exp (-u * t) ∂σ := by simp [measureReal_def]
      _ ≤ ∫ u, Real.exp (-u * t) ∂σ := setIntegral_le_integral (integrable_exp_neg_mul hnn ht.le) (.of_forall fun u => (Real.exp_pos _).le)
      _ = (cutSym ε r t)⁻¹ := hL t ht.le
      _ ≤ (t ^ (alphaExp ε / 2))⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos ht _) (rpow_le_cutSym hε hε1 hr t)
      _ = _ := (Real.rpow_neg ht.le _).symm
  have hz : σ {0} = 0 := by
    have h1 : σ.real {0} ≤ 0 := ge_of_tendsto (tendsto_rpow_neg_atTop (y := alphaExp ε / 2) (by linarith)) ((eventually_gt_atTop 0).mono hle)
    exact (measureReal_eq_zero_iff).1 (le_antisymm h1 measureReal_nonneg)
  refine ⟨σ, hfin, ?_, ?_, ?_⟩
  · filter_upwards [hnn, measure_eq_zero_iff_ae_notMem.1 hz] with u h1 h2
    exact lt_of_le_of_ne h1 fun h => h2 (by simp [h])
  · have h1 := hL 0 le_rfl
    have h2 : cutSym ε r 0 = cutMass ε r := by rw [cutSym, cutMultiplier_zero hε hr, Real.zero_rpow (by linarith), zero_add]
    rw [h2] at h1
    simpa using h1
  · funext q
    rw [mixFourier, freeCutFourier_eq, ← hL _ (sq_nonneg _)]
    simp only [neg_mul]

end

/-- The heat times of `(-Δ)^{-α/2}`. -/
@[expose] noncomputable def rieszTimes (ε : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun u => ENNReal.ofReal ((Real.Gamma (alphaExp ε / 2))⁻¹ * u ^ (alphaExp ε / 2 - 1))

instance instSFiniteRieszTimes (ε : ℝ) : SFinite (rieszTimes ε) := by unfold rieszTimes; infer_instance

section

variable {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1)

include hε in
private theorem gamma_half_pos : 0 < Real.Gamma (alphaExp ε / 2) := Real.Gamma_pos_of_pos (by linarith [half_alpha_ge hε])

private theorem measurable_rieszDensity (ε : ℝ) : Measurable fun u : ℝ => (Real.Gamma (alphaExp ε / 2))⁻¹ * u ^ (alphaExp ε / 2 - 1) := by fun_prop

include hε in
private theorem rieszDensity_nonneg : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ (Real.Gamma (alphaExp ε / 2))⁻¹ * u ^ (alphaExp ε / 2 - 1) :=
  fun _ hu => mul_nonneg (inv_pos.2 (gamma_half_pos hε)).le (Real.rpow_nonneg (le_of_lt hu) _)

include hε hε1 in
theorem isTimes_rieszTimes : IsTimes (rieszTimes ε) := by
  have hβ := half_alpha_ge hε
  have hβ1 := half_alpha_lt hε1
  refine ⟨ae_density measurableSet_Ioi subset_rfl _, integrable_density measurableSet_Ioi (measurable_rieszDensity ε) (rieszDensity_nonneg hε) ?_⟩
  simp_rw [mul_assoc]
  suffices h : IntegrableOn (fun u : ℝ => u ^ (alphaExp ε / 2 - 1) * (1 + u) ^ (-(3 / 2 : ℝ))) (Ioi 0) from h.const_mul _
  have hm : Measurable fun u : ℝ => u ^ (alphaExp ε / 2 - 1) * (1 + u) ^ (-(3 / 2 : ℝ)) := by fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have h1 : IntegrableOn (fun u : ℝ => u ^ (alphaExp ε / 2 - 1)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine h1.mono' hm.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun u hu => ?_))
    have hu0 := hu.1
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))
  · refine (integrableOn_Ioi_rpow_of_lt (a := alphaExp ε / 2 - 1 + -(3 / 2)) (by linarith) one_pos).mono' hm.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun u hu => ?_))
    have hu0 : 0 < u := one_pos.trans hu
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_add hu0]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hu0 (by linarith) (by norm_num)) (by positivity)

include hε in
theorem mixFourier_rieszTimes {q : Space} (hq : q ≠ 0) : mixFourier (rieszTimes ε) q = (‖q‖ ^ alphaExp ε)⁻¹ := by
  have hβ := half_alpha_ge hε
  have hG := gamma_half_pos hε
  have hn : 0 < ‖q‖ := norm_pos_iff.2 hq
  rw [mixFourier, rieszTimes, integral_density measurableSet_Ioi (measurable_rieszDensity ε) (rieszDensity_nonneg hε)]
  simp_rw [mul_assoc, mul_comm _ (‖q‖ ^ 2)]
  rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) (by positivity), mul_comm, mul_assoc, mul_inv_cancel₀ hG.ne', mul_one, one_div,
    Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hn.le]
  congr 2
  push_cast
  ring

include hε hε1 in
theorem mix_rieszTimes {x : Space} (hx : x ≠ 0) : mix (rieszTimes ε) x = rieszKernel ε x := by
  rw [mix, rieszTimes, integral_density measurableSet_Ioi (measurable_rieszDensity ε) (rieszDensity_nonneg hε), (rieszKernelHeat ε hε hε1 x hx).2]
  simp_rw [mul_assoc (Real.Gamma (alphaExp ε / 2))⁻¹]
  rw [integral_const_mul]
  rfl

end

end Phi44Eps.Proofs.FreeField
