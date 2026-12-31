module

public import KPZ.Statements.Strong.Measurements
import KPZ.Proofs.Strong.Measurements.BoundedCore
import KPZ.Proofs.Closed.BoundedStrongRadiusMeasurements
import KPZ.Proofs.Observation.Normalization

/-!
# Paper 2, Lemma 7.11 (radii of order one), single-time measurements

The proof of `l.short` (`paper-strong/sections/07-measurements.tex:631–686`).
* `N_R`: Definition 1.2 has the same diffusivity as the original paper, so `1 ≤ N_R ≤ C` is
  Lemma 10.10 (`KPZ.boundedStrongRadiusMeasurements`).
* `V_R = κ_T(0) / K_1(0)` and `Q_R = T⁻¹ ∫ κ_T` at the observation time one (in units of `R`):
  `KPZ.Strong.MeasurementsProof.bounded_core`; `K_1(0)` is bounded above and below for
  `d ≤ 1 ≤ l` (`KPZ.Observation.Normalization.linearSmoothedCovariance_bounds`).
* The printed hypothesis `L ≥ C` (with `1 ≤ R ≤ √T_0`) gives `L/R ≥ K` with `C = K √T_0`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Strong

open MeasurementsProof

/-- **Lemma 7.11 of paper 2** (Radii of order one), for the single-time measurements. -/
public theorem radiiOfOrderOne : RadiiOfOrderOne.Stmt := by
  intro η V' T₀ hV' hT₀
  obtain ⟨K₀, C₀, c₀, hK₀, hC₀, hc₀, landed⟩ :=
    KPZ.boundedStrongRadiusMeasurements η V' T₀ hV' hT₀
  obtain ⟨K₁, a, b, hK₁, ha, hb, core⟩ := bounded_core η V' T₀ hV' hT₀
  obtain ⟨n₀, n₁, hn₀, -, hnorm⟩ := Observation.Normalization.linearSmoothedCovariance_bounds η
  let n := max n₁ 1
  have hn : 0 < n := zero_lt_one.trans_le (le_max_right _ _)
  let K := max K₀ K₁
  let C := max (K * Real.sqrt T₀) (max C₀ (max (b / n₀) b))
  let c := min (a / n) a
  have hCK : K * Real.sqrt T₀ ≤ C := le_max_left _ _
  have hCC₀ : C₀ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCb₀ : b / n₀ ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hCb : b ≤ C := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨C, c, hC₀.trans hCC₀, lt_min (div_pos ha hn) ha, ?_⟩
  intro l Ωl _ Pl _ ξl hξl ε v hw R L hR hRT hl hCL d μ hμ
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hsq : Real.sqrt (R ^ 2) = R := Real.sqrt_sq hR0.le
  have hT : R ^ 2 ∈ Icc 1 T₀ := by
    refine ⟨one_le_pow₀ hR, ?_⟩
    have h := pow_le_pow_left₀ hR0.le hRT 2
    rwa [Real.sq_sqrt (zero_le_one.trans hT₀)] at h
  have hKpos : 0 ≤ K := (by norm_num : (0 : ℝ) ≤ 8).trans (hK₀.trans (le_max_left _ _))
  have hKR : K * R ≤ L :=
    (mul_le_mul_of_nonneg_left hRT hKpos).trans (hCK.trans hCL)
  have hL0 : 0 ≤ L := (mul_nonneg hKpos hR0.le).trans hKR
  have hlreal : l.toReal = L / R := by rw [hl, ENNReal.toReal_ofReal (div_nonneg hL0 hR0.le)]
  have hKl : K ≤ l.toReal := by rw [hlreal, le_div_iff₀ hR0]; exact hKR
  have hlt : l < ⊤ := by rw [hl]; exact ENNReal.ofReal_lt_top
  have hl1 : 1 ≤ l := by
    rw [← ENNReal.ofReal_toReal hlt.ne]
    simpa using ENNReal.ofReal_le_ofReal
      (show (1 : ℝ) ≤ l.toReal by linarith only [hKl, hK₀, le_max_left K₀ K₁])
  have hμ' : IsStationaryLaw η (ε / Real.sqrt (R ^ 2)) v l μ := by rwa [hsq]
  have hN := (landed l hlt Ωl Pl ξl hξl ε v hw (R ^ 2) hT
    ((le_max_left _ _).trans hKl) μ hμ').1
  obtain ⟨-, hup, hX1, hY1⟩ := core l hlt Ωl Pl ξl hξl ε v hw (R ^ 2) hT
    ((le_max_right _ _).trans hKl) μ hμ'
  rw [hsq] at hX1 hY1 hup
  obtain ⟨hup1, hupY⟩ := hup 1 ⟨zero_le_one, le_rfl⟩
  have hd : 0 < d := div_pos hw.d_pos hR0
  have hd1 : d ≤ 1 := (div_le_one hR0).2 (hw.d_le_one.trans hR)
  obtain ⟨-, hk⟩ := hnorm d l hd hd1 hl1
  obtain ⟨hk₀, hk₁⟩ := hk 1 ⟨zero_le_one, le_rfl⟩
  rw [mul_one] at hk₀
  have hkpos : 0 < linearSmoothedCovariance η d l 1 0 := hn₀.trans_le hk₀
  have hkn : linearSmoothedCovariance η d l 1 0 ≤ n := hk₁.trans (le_max_left _ _)
  refine ⟨⟨hN.1, hN.2.trans hCC₀⟩, ?_, ?_⟩
  · rw [pointVariance_eq, inv_mul_eq_div]
    refine ⟨(min_le_left _ _).trans ?_, ?_⟩
    · exact div_le_div₀ (ha.le.trans hX1) hX1 hkpos hkn
    · exact (div_le_div₀ hb hup1.2 hn₀ hk₀).trans hCb₀
  · rw [measuredNoise_eq]
    exact ⟨(min_le_right _ _).trans hY1, hupY.2.trans hCb⟩

end KPZ.Strong
