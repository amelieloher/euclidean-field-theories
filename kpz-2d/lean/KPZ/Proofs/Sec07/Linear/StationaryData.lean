module

public import KPZ.Proofs.Sec07.Linear.Quadratic
public import KPZ.Statements.Foundations.Stationary
import KPZ.Proofs.Closed.FoundationsStationaryMoments
import KPZ.Proofs.Closed.FoundationsStationarySmallStrength
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-! Regularity and moment estimates for the centred stationary solution,
as used in Steps 1 and 2 of the proof of Lemma 7.1. -/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.LinearExpansion

open Foundations

private theorem norm_rpow_le_stationary_moment {l : ℝ≥0∞}
    (hl : 0 < l) (hlt : l < ⊤) {h : Height} (hper : IsPeriodic l h)
    (hmean : cellMean l h = 0) {j : ℕ} {p : ℝ} (hp : 0 < p) :
    spatialCnNorm j h ^ p ≤ ENNReal.ofReal (Real.exp (p * osc h)) +
      ∑ i ∈ Finset.Icc 1 j, (⨆ x, ‖iteratedFDeriv ℝ i h x‖ₑ) ^ p := by
  let R := ENNReal.ofReal (Real.exp (p * osc h)) +
    ∑ i ∈ Finset.Icc 1 j, (⨆ x, ‖iteratedFDeriv ℝ i h x‖ₑ) ^ p
  have hcenter : center l h = h := by ext x; change h x - cellMean l h = h x; rw [hmean, sub_zero]
  have hrw (u : ℝ≥0∞) : (u ^ (1 / p)) ^ p = u := by
    rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]
  suffices hh : spatialCnNorm j h ≤ R ^ (1/p) by
    exact (ENNReal.rpow_le_rpow hh hp.le).trans_eq (hrw R)
  apply iSup_le
  intro i
  apply iSup_le
  intro x
  have hp' : 0 ≤ 1 / p := by positivity
  have hinv (u : ℝ≥0∞) : (u ^ p) ^ (1 / p) = u := by
    rw [← ENNReal.rpow_mul, one_div, mul_inv_cancel₀ hp.ne', ENNReal.rpow_one]
  rw [← hinv ‖iteratedFDeriv ℝ (i : ℕ) h x‖ₑ]
  apply ENNReal.rpow_le_rpow _ hp'
  by_cases hi : (i : ℕ) = 0
  · rw [hi, ← ofReal_norm, norm_iteratedFDeriv_zero, Real.norm_eq_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
    refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
    have hx := Tools.abs_center_le_osc hl hlt hper x
    rw [hcenter] at hx
    have hexp : osc h ≤ Real.exp (osc h) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    rw [mul_comm p, Real.exp_mul]
    exact Real.rpow_le_rpow (abs_nonneg _) (hx.trans hexp) hp.le
  · have himem : (i : ℕ) ∈ Finset.Icc 1 j :=
      Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hi, Nat.le_of_lt_succ i.isLt⟩
    refine le_add_left ((ENNReal.rpow_le_rpow (le_iSup (fun x =>
      ‖iteratedFDeriv ℝ (i : ℕ) h x‖ₑ) x) hp.le).trans ?_)
    exact Finset.single_le_sum (fun k _ => bot_le (a := (⨆ x,
      ‖iteratedFDeriv ℝ k h x‖ₑ) ^ p)) himem

theorem stationary_norm_bound (η : Mollifier) {d : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (j : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    ∃ B : ℝ, 0 < B ∧ ∀ v, 0 ≤ v → v ≤ 1 → ∀ μ : Measure Height,
      IsStationaryLaw η d v l μ →
      (∀ᵐ h : Height ∂μ, ContDiff ℝ (⊤ : ℕ∞) (h : Plane → ℝ)) ∧
      AEMeasurable (fun h : Height => spatialCnNorm j h) μ ∧
      eLpNorm (fun h : Height => spatialCnNorm j h) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal B := by
  obtain ⟨C, hC⟩ := stationaryMoments η d l hd hdl hlt j p 1 hp
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  refine ⟨max C 1 ^ (1/p), Real.rpow_pos_of_pos (zero_lt_one.trans_le (le_max_right _ _)) _, ?_⟩
  intro v hv hv₁ μ hμ
  obtain ⟨hs, hc⟩ := hC v hv hv₁ μ hμ
  have hm := norm_aemeasurable (fun x => ContinuousMap.measurable_eval x)
    (j := j) (hs.mono fun _ h => h.of_le (WithTop.coe_le_coe.mpr le_top))
  refine ⟨hs, hm, ?_⟩
  rw [eLpNorm_spatial_eq hp₀ hm, ← ENNReal.ofReal_rpow_of_nonneg
    (zero_le_one.trans (le_max_right _ _)) (by positivity)]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  refine (lintegral_mono_ae ?_).trans (hc.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  filter_upwards [hμ.2.1] with h hh
  exact norm_rpow_le_stationary_moment ((ENNReal.ofReal_pos.mpr hd).trans_le hdl)
    hlt hh.1 hh.2 hp₀

theorem stationary_centered_version {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    (hl : 0 < l) (hlt : l < ⊤) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : NoiseSpace l → Ω → ℝ} {H : ℝ → Ω → Height}
    (hH : IsStationarySolution η d v ξ P H) :
    ∃ V : ℝ → Ω → Height, Measurable (Function.uncurry V) ∧
      ∀ᵐ ω ∂P, ∀ t, V t ω = center l (H t ω) := by
  classical
  have hpath (ω : Ω) (h : ∀ n : ℕ, ContinuousOn (fun t => H t ω) (Ici (-(n : ℝ)))) :
      Continuous (fun t => H t ω) := by
    rw [continuous_iff_continuousAt]
    intro t
    obtain ⟨n, hn⟩ := exists_nat_gt (-t)
    have ht : -(n : ℝ) < t := by linarith
    exact (h n t ht.le).continuousAt (Ici_mem_nhds ht)
  obtain ⟨S, hfull, hS, hcont⟩ := (ae_all_iff.2 fun n => (hH.solves n).continuousOn).exists_measurable_mem
  let V (t : ℝ) (ω : Ω) := if ω ∈ S then center l (H t ω) else 0
  refine ⟨V, measurable_uncurry_of_continuous_of_measurable ?_ ?_, ?_⟩
  · intro ω
    by_cases h : ω ∈ S
    · rw [show (fun t => V t ω) = center l ∘ (fun t => H t ω) by
        funext t
        exact ite_eq_left h]
      exact (Tools.continuous_center hl hlt).comp (hpath ω (hcont ω h))
    · simpa only [V, ite_eq_right h] using (continuous_const : Continuous (fun _ : ℝ => (0 : Height)))
  · intro t
    exact ((StationaryProof.measurable_center hl hlt).comp (hH.measurable t)).ite hS
      measurable_const
  · filter_upwards [hfull] with ω hω t
    simp only [V, ite_eq_left hω]

theorem stationary_point_bound (η : Mollifier) {d : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {p : ℝ} (hp : 1 ≤ p) :
    ∃ B : ℝ, 0 < B ∧ ∀ v, 0 < v → v ≤ 1 → ∀ μ : Measure Height,
      IsStationaryLaw η d v l μ → ∀ x : Plane,
      eLpNorm (fun h : Height => h x) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (B * Real.sqrt v) := by
  obtain ⟨C, hC⟩ := stationarySmallStrength η d l hd hdl hlt p hp
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  refine ⟨max |C| 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro v hv hv₁ μ hμ x
  have hC' : |C| * Real.sqrt v ≤ max |C| 1 * Real.sqrt v :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg v)
  have he : (C * Real.sqrt v) ^ p ≤ (max |C| 1 * Real.sqrt v) ^ p := by
    calc
      _ ≤ |C * Real.sqrt v| ^ p :=
        (le_abs_self _).trans (Real.abs_rpow_le_abs_rpow _ _)
      _ ≤ _ := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)]
        exact Real.rpow_le_rpow (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg v)) hC' hp₀.le
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp₀)
    ENNReal.ofReal_ne_top ((ContinuousMap.measurable_eval x).aestronglyMeasurable),
    ENNReal.toReal_ofReal hp₀.le]
  simp_rw [← ofReal_norm, Real.norm_eq_abs,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp₀.le]
  have hB : 0 ≤ max |C| 1 * Real.sqrt v := by positivity
  calc
    _ ≤ (ENNReal.ofReal ((max |C| 1 * Real.sqrt v) ^ p)) ^ (1 / p) :=
      ENNReal.rpow_le_rpow ((hC v hv hv₁ μ hμ x).trans (ENNReal.ofReal_le_ofReal he))
        (by positivity)
    _ = _ := by
      rw [← ENNReal.ofReal_rpow_of_nonneg hB hp₀.le, ← ENNReal.rpow_mul,
        one_div, mul_inv_cancel₀ hp₀.ne', ENNReal.rpow_one]

end KPZ.LinearExpansion
