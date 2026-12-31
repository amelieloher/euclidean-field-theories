module

public import KPZ.Statements.Strong.Measurements
import KPZ.Proofs.Strong.Measurements.LargeCore
import KPZ.Proofs.Closed.LargeStrongRadiusMeasurements
import KPZ.Proofs.Observation.Normalization
import KPZ.Proofs.Foundations.Noise.RegularVersion
import KPZ.Proofs.Strong.Size
import KPZ.Proofs.Strong.Units
import KPZ.Proofs.Sanity

/-!
# Paper 2, Proposition 7.10 (large radii), single-time measurements

The proof of `p.strong` (`paper-strong/sections/07-measurements.tex:601–619`).
* `N_R`: Definition 1.2 has the same diffusivity as the original paper, so its bounds are those of
  Proposition 10.9 of the original paper (`KPZ.largeStrongRadiusMeasurements`).
* `V_R = κ_T(0) / K_1(0)` and `Q_R = T⁻¹ ∫ κ_T` at the observation time one (in units of `R`):
  `KPZ.Strong.MeasurementsProof.large_core`; the normalisation `K_1(0)` is bounded above and below
  for `d ≤ 1 ≤ l` (`KPZ.Observation.Normalization.linearSmoothedCovariance_bounds`).
The printed form in units of `R_*` follows with `Cw = max(V, 1)` (`starCutoff_twoSidedWindow`), a
regular version of the planar noise (`Foundations.regularVersion`; `A` is unchanged, `size_congr`).
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Strong

open MeasurementsProof

/-- An interval `[p, q]` with `0 < p`, `p⁻¹ ≤ C`, `q ≤ C` lies in `[C⁻¹, C]`. -/
public theorem mem_Icc_inv_of {x p q C : ℝ} (hp : 0 < p) (hpC : p⁻¹ ≤ C) (hqC : q ≤ C)
    (hx : x ∈ Icc p q) : x ∈ Icc C⁻¹ C :=
  ⟨(inv_le_comm₀ ((inv_pos.mpr hp).trans_le hpC) hp).2 hpC |>.trans hx.1, hx.2.trans hqC⟩

/-- **Proposition 7.10 of paper 2 under the two-sided window**: `N_R ≍ A`, `V_R ≍ A²`,
`Q_R ≍ A³` for the single-time measurements. -/
public theorem largeRadiiWindow : LargeRadiiWindow.Stmt := by
  intro η Cw hCw
  obtain ⟨K₀, C₀, T₀, hK₀, hC₀, hT₀, landed⟩ := KPZ.largeStrongRadiusMeasurements η Cw hCw
  obtain ⟨K₁, a, b, T₁, hK₁, ha, hb, hT₁, core⟩ := large_core η Cw hCw
  obtain ⟨n₀, n₁, hn₀, -, hnorm⟩ := Observation.Normalization.linearSmoothedCovariance_bounds η
  let C := max C₀ (max (n₁ / a) (max (b / n₀) (max a⁻¹ b)))
  have hCC₀ : C₀ ≤ C := le_max_left _ _
  have hC1 : n₁ / a ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC2 : b / n₀ ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hC3 : a⁻¹ ≤ C :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)
  have hC4 : b ≤ C :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)
  refine ⟨max K₀ K₁, C, max T₀ T₁, hK₀.trans (le_max_left _ _), hC₀.trans hCC₀,
    hT₀.trans (le_max_left _ _), ?_⟩
  intro l hlt Ω _ P _ ξ hξ Ωl _ Pl _ ξl hξl d v hw T hT hper A d' μ hμ
  have hTpos : 0 < T := by linarith only [hT₀.trans ((le_max_left _ _).trans hT)]
  have hσ : 0 < Real.sqrt T := Real.sqrt_pos.2 hTpos
  have hσone : 1 ≤ Real.sqrt T := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith only [hT₀.trans ((le_max_left _ _).trans hT)])
  have hAone : 1 ≤ A := one_le_twoEndedGrowthSize η v P d ξ T
  have hA : 0 < A := zero_lt_one.trans_le hAone
  have hσr : Real.sqrt T ≤ growthRadius η d v P ξ T :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_right hTpos.le hAone)
  have hl8 : 8 ≤ l.toReal := by
    have hh := (mul_le_mul (hK₀.trans (le_max_left K₀ K₁)) hσr hσ.le
      ((by norm_num : (0 : ℝ) ≤ 8).trans (hK₀.trans (le_max_left _ _)))).trans hper
    exact le_of_mul_le_mul_right hh hσ
  have hl1 : 1 ≤ l := by
    rw [← ENNReal.ofReal_toReal hlt.ne]
    simpa using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ l.toReal by linarith only [hl8])
  have hd' : 0 < d' := div_pos hw.d_pos hσ
  have hd'1 : d' ≤ 1 := (div_le_iff₀ hσ).mpr (by simpa only [one_mul] using hw.d_le_one.trans hσone)
  have hper₀ : K₀ * growthRadius η d v P ξ T ≤ l.toReal * Real.sqrt T :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)).trans hper
  have hper₁ : K₁ * growthRadius η d v P ξ T ≤ l.toReal * Real.sqrt T :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)).trans hper
  obtain ⟨hN, -, -⟩ := landed l hlt Ω P ξ hξ Ωl Pl ξl hξl d v hw T
    ((le_max_left _ _).trans hT) hper₀ μ hμ
  obtain ⟨-, hup, hX1, hY1⟩ := core l hlt Ω P ξ hξ Ωl Pl ξl hξl d v hw T
    ((le_max_right _ _).trans hT) hper₁ μ hμ
  obtain ⟨hup1, hupY⟩ := hup 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨-, hk⟩ := hnorm d' l hd' hd'1 hl1
  obtain ⟨hk₀, hk₁⟩ := hk 1 ⟨zero_le_one, le_rfl⟩
  rw [mul_one] at hk₀
  have hkpos : 0 < linearSmoothedCovariance η d' l 1 0 := hn₀.trans_le hk₀
  refine ⟨⟨(inv_anti₀ (zero_lt_one.trans_le hC₀) hCC₀).trans hN.1, hN.2.trans hCC₀⟩, ?_, ?_⟩
  · rw [pointVariance_eq]
    have hA2 : 0 < A ^ 2 := by positivity
    have hn₁ : 0 < n₁ := hkpos.trans_le hk₁
    refine mem_Icc_inv_of (div_pos ha hn₁) (by rwa [inv_div]) hC2 ⟨?_, ?_⟩
    · rw [le_div_iff₀ hA2, inv_mul_eq_div, le_div_iff₀ hkpos]
      calc
        a / n₁ * A ^ 2 * linearSmoothedCovariance η d' l 1 0 ≤ a / n₁ * A ^ 2 * n₁ := by
          gcongr
        _ = a * A ^ 2 := by field_simp
        _ ≤ _ := hX1
    · rw [div_le_iff₀ hA2, inv_mul_eq_div, div_le_iff₀ hkpos]
      calc
        _ ≤ b * A ^ 2 := hup1.2
        _ = b / n₀ * A ^ 2 * n₀ := by field_simp
        _ ≤ _ := by gcongr
  · rw [measuredNoise_eq]
    have hA3 : 0 < A ^ 3 := by positivity
    exact mem_Icc_inv_of ha hC3 hC4
      ⟨(le_div_iff₀ hA3).2 hY1, (div_le_iff₀ hA3).2 hupY.2⟩

/-- **Proposition 7.10 of paper 2** (Large radii), in units of `R_*`. -/
public theorem largeRadii : LargeRadii.Stmt := by
  intro η V hV
  obtain ⟨K, C, T₀, hK, hC, hT₀, win⟩ := largeRadiiWindow η (max V 1) (le_max_right _ _)
  refine ⟨max K C, T₀, hC.trans (le_max_right _ _), hT₀, ?_⟩
  intro Ω _ P _ ξ hξ l Ωl _ Pl _ ξl hξl v R L hv hvV hR hTR hl A d hper μ hμ
  obtain ⟨ξr, hξr, -⟩ := Foundations.regularVersion ⊤ Ω P ξ hξ
  have hw := starCutoff_twoSidedWindow hv (hvV.trans (le_max_left V 1))
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hsq : Real.sqrt (R ^ 2) = R := Real.sqrt_sq hR0.le
  have hAeq : A = twoEndedGrowthSize η (starCutoff v) v P ξr (R ^ 2) :=
    (size_congr hv.le hξ hξr.toIsWhiteNoise _).trans
      (size_eq_twoEndedGrowthSize hξr.toIsWhiteNoise _)
  have hAone : 1 ≤ A := by rw [hAeq]; exact one_le_twoEndedGrowthSize η v P _ ξr _
  have hL0 : 0 ≤ L := (mul_nonneg (by linarith only [hK, le_max_left K C])
    (Real.sqrt_nonneg _)).trans hper
  have hlreal : l.toReal = L / R := by rw [hl, ENNReal.toReal_ofReal (div_nonneg hL0 hR0.le)]
  have hp : K * growthRadius η (starCutoff v) v P ξr (R ^ 2) ≤ l.toReal * Real.sqrt (R ^ 2) := by
    rw [hlreal, hsq, div_mul_cancel₀ _ hR0.ne']
    unfold growthRadius
    rw [← hAeq]
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)).trans hper
  have hμ' : IsStationaryLaw η (starCutoff v / Real.sqrt (R ^ 2)) v l μ := by rwa [hsq]
  have h := win l (by rw [hl]; exact ENNReal.ofReal_lt_top) Ω P ξr hξr Ωl Pl ξl hξl _ v hw
    (R ^ 2) hTR hp μ hμ'
  simp only [hsq, ← hAeq] at h
  obtain ⟨hN, hV', hQ⟩ := h
  have hwid {x : ℝ} (hx : x ∈ Icc C⁻¹ C) : x ∈ Icc (max K C)⁻¹ (max K C) :=
    ⟨(inv_anti₀ (zero_lt_one.trans_le hC) (le_max_right _ _)).trans hx.1,
      hx.2.trans (le_max_right _ _)⟩
  exact ⟨hwid hN, hwid hV', hwid hQ⟩

end KPZ.Strong
