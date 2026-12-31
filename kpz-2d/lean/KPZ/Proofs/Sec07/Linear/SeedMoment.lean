module

public import KPZ.Statements.Foundations.Stationary
public import KPZ.Defs.StationaryLinear
import KPZ.Proofs.Sec07.Linear.Interpolation
import KPZ.Proofs.Sec07.Linear.SpatialAverage
import KPZ.Proofs.Sec07.Linear.StationaryData
import KPZ.Proofs.Sec07.Linear.Norms
import KPZ.Proofs.Foundations.HeatDuhamel.Differentiate

/-! Initial small-strength spatial moments for Step 2 of the proof of Lemma 7.1. A finite
difference interpolation gives a power (1/16), sufficient for three
applications of the quadratic estimate to reach (1/2). -/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ.LinearExpansion

open Foundations

private theorem seed_sup_norm (η : Mollifier) {d : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hd₁ : d ≤ 1) (hl : 1 ≤ l) (hlt : l < ⊤)
    {p : ℝ} (hp : 1 ≤ p) :
    ∃ B : ℝ, 0 < B ∧ ∀ v, 0 < v → v ≤ 1 → ∀ μ : Measure Height,
      IsStationaryLaw η d v l μ →
      eLpNorm (fun h : Height => spatialCnNorm 0 h) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (B * v ^ (1 / 8 : ℝ)) := by
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_one.mpr hd₁).trans hl
  have hq : 1 ≤ ENNReal.ofReal p := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  obtain ⟨A, hA, hpt⟩ := stationary_point_bound η hd hdl hlt hp
  obtain ⟨G, hG, hgrad⟩ := stationary_norm_bound η hd hdl hlt 1 hp
  let K := l.toReal^2 * A
  have hK : 0 ≤ K := mul_nonneg (sq_nonneg _) hA.le
  let a := 16 / Real.pi
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  refine ⟨a*K+G/4, by dsimp only [a, K]; positivity, ?_⟩
  intro v hv hv₁ μ hμ
  let : IsProbabilityMeasure μ := hμ.1
  let ε := v ^ (1 / 8 : ℝ)
  have he : 0 < ε := Real.rpow_pos_of_pos hv _
  have he₁ : ε ≤ 1 := Real.rpow_le_one hv.le hv₁ (by norm_num)
  obtain ⟨hs, hGm, hGb⟩ := hgrad v hv.le hv₁ μ hμ
  have hm := norm_aemeasurable (fun x => ContinuousMap.measurable_eval x)
    (j := 0) (hs.mono fun _ h => h.of_le (WithTop.coe_le_coe.mpr le_top))
  have hAvg := spatial_average_moment hl₀ hlt (P := μ) measurable_id hq ENNReal.ofReal_ne_top
    (mul_nonneg hA.le (Real.sqrt_nonneg v)) (hpt v hv hv₁ μ hμ)
  have hdom : ∀ᵐ h : Height ∂μ, spatialCnNorm 0 h ≤ ENNReal.ofReal
      ((a/ε^2) * (∫ y in cell l, |h y|) + (ε/4) * (spatialCnNorm 1 h).toReal) := by
    filter_upwards [hμ.2.1, hs] with h hh hsm
    exact sup_norm_by_spatial_average hl hlt hh.1
      (hsm.of_le (WithTop.coe_le_coe.mpr le_top)) he he₁
  have h := scaled_sum_moment hq hm (div_nonneg ha (sq_nonneg _))
    (div_nonneg he.le (by norm_num)) (fun h => integral_nonneg (fun _ => abs_nonneg _))
    (fun _ => ENNReal.toReal_nonneg)
    hAvg ((real_moment_of_enorm hGm).trans hGb)
    (by positivity : 0 ≤ l.toReal^2 * (A * Real.sqrt v)) hG.le hdom
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have hg : Real.sqrt v / ε^2 ≤ ε := by
    dsimp only [ε]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hv.le, ← Real.rpow_sub hv]
    exact Real.rpow_le_rpow_of_exponent_ge hv hv₁ (by norm_num)
  calc
    _ = (a*K) * (Real.sqrt v / ε^2) + (G/4)*ε := by
      dsimp only [K]
      ring
    _ ≤ (a*K+G/4)*ε := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hg (mul_nonneg ha hK)) le_rfl

theorem stationary_seed_moment (η : Mollifier) {d : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hd₁ : d ≤ 1) (hl : 1 ≤ l) (hlt : l < ⊤)
    (j : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    ∃ B : ℝ, 0 < B ∧ ∀ v, 0 < v → v ≤ 1 → ∀ μ : Measure Height,
      IsStationaryLaw η d v l μ →
      eLpNorm (fun h : Height => spatialCnNorm j h) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (B * v ^ (1 / 16 : ℝ)) := by
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_one.mpr hd₁).trans hl
  have hq : 1 ≤ ENNReal.ofReal p := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  obtain ⟨A, hA, hs₀⟩ := seed_sup_norm η hd hd₁ hl hlt hp
  obtain ⟨B, hB, hH⟩ := stationary_norm_bound η hd hdl hlt (2*j+1) hp
  obtain ⟨C, hC, hi⟩ := spatial_moment_interpolation j
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  refine ⟨C*(A+B), by positivity, ?_⟩
  intro v hv hv₁ μ hμ
  obtain ⟨hs, hBm, hBb⟩ := hH v hv.le hv₁ μ hμ
  have hsm (i : ℕ) : ∀ᵐ h : Height ∂μ, ContDiff ℝ (i : ℕ∞) (h : Plane → ℝ) :=
    hs.mono fun _ h => h.of_le (WithTop.coe_le_coe.mpr le_top)
  have hAm := norm_aemeasurable (fun x => ContinuousMap.measurable_eval x) (hsm 0)
  have hCm := norm_aemeasurable (fun x => ContinuousMap.measurable_eval x) (hsm j)
  let α : ℝ := (1/16) / ((j : ℝ)+1)
  have hα : 0 ≤ α := by dsimp only [α]; positivity
  let ε := v ^ α
  have he : 0 < ε := Real.rpow_pos_of_pos hv _
  have hA' := (real_moment_of_enorm hAm).trans (hs₀ v hv hv₁ μ hμ)
  have hB' := (real_moment_of_enorm hBm).trans hBb
  have hdom : ∀ᵐ h : Height ∂μ, spatialCnNorm j h ≤
      ENNReal.ofReal ((C/ε^j) * (spatialCnNorm 0 h).toReal +
        (C*ε^(j+1)) * (spatialCnNorm (2*j+1) h).toReal) := by
    filter_upwards [hμ.2.1, hs] with h hp' hs'
    have hfin := HeatDuhamel.spatialCnNorm_lt_top hl₀ hlt
      (hs'.of_le (WithTop.coe_le_coe.mpr le_top) : ContDiff ℝ (j : ℕ∞) (h : Plane → ℝ)) hp'.1
    rw [← ENNReal.ofReal_toReal hfin.ne]
    apply ENNReal.ofReal_le_ofReal
    refine (hi hl₀ hlt hp'.1 hs' he).trans_eq ?_
    ring
  have hb := scaled_sum_moment hq hCm (by positivity : 0 ≤ C/ε^j)
    (by positivity : 0 ≤ C*ε^(j+1)) (fun _ => ENNReal.toReal_nonneg)
    (fun _ => ENNReal.toReal_nonneg) hA' hB' (by positivity) hB.le hdom
  refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
  have hpow : ε^(j+1) = v ^ (1/16 : ℝ) := by
    dsimp only [ε, α]
    rw [← Real.rpow_mul_natCast hv.le, Nat.cast_add, Nat.cast_one, div_mul_cancel₀ _ (by positivity)]
  have hq₀ : (1 / 16 : ℝ) ≤ 1/8 - α * j := by
    have hh : α * ((j : ℝ)+1) = 1/16 := div_mul_cancel₀ _ (by positivity)
    linarith only [hh, hα, mul_add α (j : ℝ) 1, mul_one α]
  have hq' : v ^ (1/8 : ℝ) / ε^j ≤ v ^ (1/16 : ℝ) := by
    dsimp only [ε]
    rw [← Real.rpow_mul_natCast hv.le, ← Real.rpow_sub hv]
    exact Real.rpow_le_rpow_of_exponent_ge hv hv₁ hq₀
  calc
    _ = (C*A) * (v ^ (1/8 : ℝ) / ε^j) + (C*B) * ε^(j+1) := by ring
    _ ≤ _ := by
      rw [hpow, mul_add, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hq' (mul_nonneg hC₀.le hA.le)) le_rfl

end KPZ.LinearExpansion
