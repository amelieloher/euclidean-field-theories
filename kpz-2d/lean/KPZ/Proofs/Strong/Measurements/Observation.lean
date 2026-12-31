module

public import KPZ.Statements.Strong.MeasurementsObservation
import KPZ.Proofs.Strong.Measurements.LargeCore
import KPZ.Proofs.Strong.Measurements.BoundedCore
import KPZ.Proofs.Strong.Measurements.LawAverage
import KPZ.Proofs.Strong.Measurements.LargeRadii
import KPZ.Proofs.Closed.LargeStrongRadiusMeasurements
import KPZ.Proofs.Closed.BoundedStrongRadiusMeasurements
import KPZ.Proofs.Observation.Normalization
import KPZ.Proofs.Sanity

/-!
# Proposition 7.10 and Lemma 7.11 of paper 2 at a law of observation times with an atom at one

The per-time bounds of `large_core` and `bounded_core` (upper bounds at every time in `[0, 1]`,
lower bounds at the time one) are averaged over ν (`law_average_bounds`); the normalisations satisfy
`n₀ a₀ ≤ n₀ c_ν ≤ b_ν ≤ n₁` (`KPZ.Observation.Normalization.pointVarianceNormalization_bounds`) and
`a₀ ≤ c_ν ≤ 1` (`meanTime_bounds`). The diffusivity is that of the statements of the original paper.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Strong

open MeasurementsProof

/-- Bounds for `y⁻¹ * I` from bounds on `I` and on `y`. -/
private theorem inv_mul_mem_Icc {I y p q m M : ℝ} (hp : 0 ≤ p) (hm : 0 < m)
    (hI : I ∈ Icc p q) (hy : y ∈ Icc m M) : y⁻¹ * I ∈ Icc (p / M) (q / m) := by
  have hy0 : 0 < y := hm.trans_le hy.1
  rw [← div_eq_inv_mul]
  exact ⟨div_le_div₀ (hp.trans hI.1) hI.1 hy0 hy.2,
    div_le_div₀ (hp.trans (hI.1.trans hI.2)) hI.2 hm hy.1⟩

/-- **Proposition 7.10 of paper 2 for every law of observation times with an atom at one.** -/
public theorem largeRadiiAt : LargeRadiiAt.Stmt := by
  intro η Cw a₀ hCw ha₀
  obtain ⟨K₀, C₀, T₀, hK₀, hC₀, hT₀, landed⟩ := KPZ.largeStrongRadiusMeasurements η Cw hCw
  obtain ⟨K₁, a, b, T₁, hK₁, ha, hb, hT₁, core⟩ := large_core η Cw hCw
  obtain ⟨n₀, n₁, hn₀, hnorm⟩ := Observation.Normalization.pointVarianceNormalization_bounds η
  let n := max n₁ 1
  have hn : 0 < n := zero_lt_one.trans_le (le_max_right _ _)
  let C := max C₀ (max (n / (a₀ * a)) (max (b / (n₀ * a₀)) (max (a₀ * a)⁻¹ (b / a₀))))
  have hCC₀ : C₀ ≤ C := le_max_left _ _
  have hC1 : n / (a₀ * a) ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC2 : b / (n₀ * a₀) ≤ C :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hC3 : (a₀ * a)⁻¹ ≤ C :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)
  have hC4 : b / a₀ ≤ C :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)
  refine ⟨max K₀ K₁, C, max T₀ T₁, hK₀.trans (le_max_left _ _), hC₀.trans hCC₀,
    hT₀.trans (le_max_left _ _), ?_⟩
  intro ν hν hatom l hlt Ω _ P _ ξ hξ Ωl _ Pl _ ξl hξl d v hw T hT hper A d' μ hμ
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
  have hd'1 : d' ≤ 1 :=
    (div_le_iff₀ hσ).mpr (by simpa only [one_mul] using hw.d_le_one.trans hσone)
  have hper₀ : K₀ * growthRadius η d v P ξ T ≤ l.toReal * Real.sqrt T :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)).trans hper
  have hper₁ : K₁ * growthRadius η d v P ξ T ≤ l.toReal * Real.sqrt T :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)).trans hper
  obtain ⟨hN, -, -⟩ := landed l hlt Ω P ξ hξ Ωl Pl ξl hξl d v hw T
    ((le_max_left _ _).trans hT) hper₀ μ hμ
  obtain ⟨⟨f, g, hf, hg, hfg⟩, hup, hX1, hY1⟩ := core l hlt Ω P ξ hξ Ωl Pl ξl hξl d v hw T
    ((le_max_right _ _).trans hT) hper₁ μ hμ
  have hXav := law_average_bounds hν ha₀.le hatom hf (fun t ht => (hfg t ht).1)
    (fun t ht => (hup t ht).1) hX1
  have hYav := law_average_bounds hν ha₀.le hatom hg (fun t ht => (hfg t ht).2)
    (fun t ht => (hup t ht).2) hY1
  obtain ⟨hc₀, hc₁⟩ := meanTime_bounds hν ha₀.le hatom
  obtain ⟨-, hb₀, hb₁⟩ := hnorm ν hν d' l hd' hd'1 hl1
  have hbν : Observation.pointVarianceNormalization ν η d' l ∈ Icc (n₀ * a₀) n :=
    ⟨(mul_le_mul_of_nonneg_left hc₀ hn₀.le).trans hb₀, hb₁.trans (le_max_left _ _)⟩
  have hcν : Observation.meanTime ν ∈ Icc a₀ 1 := ⟨hc₀, hc₁⟩
  have hp2 : 0 ≤ a₀ * (a * A ^ 2) := by positivity
  have hp3 : 0 ≤ a₀ * (a * A ^ 3) := by positivity
  have hV := inv_mul_mem_Icc hp2 (mul_pos hn₀ ha₀) hXav hbν
  have hQ := inv_mul_mem_Icc hp3 ha₀ hYav hcν
  rw [← observation_pointVariance_eq] at hV
  rw [← observation_measuredNoise_eq, div_one] at hQ
  refine ⟨⟨(inv_anti₀ (zero_lt_one.trans_le hC₀) hCC₀).trans hN.1, hN.2.trans hCC₀⟩, ?_, ?_⟩
  · have hA2 : 0 < A ^ 2 := by positivity
    refine mem_Icc_inv_of (p := a₀ * a / n) (q := b / (n₀ * a₀)) (by positivity)
      (by rwa [inv_div]) hC2 ⟨?_, ?_⟩
    · rw [le_div_iff₀ hA2]
      calc
        a₀ * a / n * A ^ 2 = a₀ * (a * A ^ 2) / n := by ring
        _ ≤ _ := hV.1
    · rw [div_le_iff₀ hA2]
      calc
        _ ≤ b * A ^ 2 / (n₀ * a₀) := hV.2
        _ = _ := by ring
  · have hA3 : 0 < A ^ 3 := by positivity
    refine mem_Icc_inv_of (p := a₀ * a) (q := b / a₀) (by positivity) hC3 hC4 ⟨?_, ?_⟩
    · rw [le_div_iff₀ hA3]
      calc
        a₀ * a * A ^ 3 = a₀ * (a * A ^ 3) := by ring
        _ ≤ _ := hQ.1
    · rw [div_le_iff₀ hA3]
      calc
        _ ≤ b * A ^ 3 / a₀ := hQ.2
        _ = _ := by ring

/-- **Lemma 7.11 of paper 2 for every law of observation times with an atom at one.** -/
public theorem radiiOfOrderOneAt : RadiiOfOrderOneAt.Stmt := by
  intro η V' T₀ a₀ hV' hT₀ ha₀
  obtain ⟨K₀, C₀, c₀, hK₀, hC₀, hc₀, landed⟩ :=
    KPZ.boundedStrongRadiusMeasurements η V' T₀ hV' hT₀
  obtain ⟨K₁, a, b, hK₁, ha, hb, core⟩ := bounded_core η V' T₀ hV' hT₀
  obtain ⟨n₀, n₁, hn₀, hnorm⟩ := Observation.Normalization.pointVarianceNormalization_bounds η
  let n := max n₁ 1
  have hn : 0 < n := zero_lt_one.trans_le (le_max_right _ _)
  let K := max K₀ K₁
  let C := max (K * Real.sqrt T₀) (max C₀ (max (b / (n₀ * a₀)) (b / a₀)))
  let c := min (a₀ * a / n) (a₀ * a)
  have hCK : K * Real.sqrt T₀ ≤ C := le_max_left _ _
  have hCC₀ : C₀ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCb₀ : b / (n₀ * a₀) ≤ C :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hCb : b / a₀ ≤ C := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨C, c, hC₀.trans hCC₀, lt_min (by positivity) (by positivity), ?_⟩
  intro ν hν hatom l Ωl _ Pl _ ξl hξl ε v hw R L hR hRT hl hCL d μ hμ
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
  obtain ⟨⟨f, g, hf, hg, hfg⟩, hup, hX1, hY1⟩ := core l hlt Ωl Pl ξl hξl ε v hw (R ^ 2) hT
    ((le_max_right _ _).trans hKl) μ hμ'
  rw [hsq] at hX1 hY1 hup hfg
  have hXav := law_average_bounds hν ha₀.le hatom hf (fun t ht => (hfg t ht).1)
    (fun t ht => (hup t ht).1) hX1
  have hYav := law_average_bounds hν ha₀.le hatom hg (fun t ht => (hfg t ht).2)
    (fun t ht => (hup t ht).2) hY1
  obtain ⟨hc₀', hc₁⟩ := meanTime_bounds hν ha₀.le hatom
  have hd : 0 < d := div_pos hw.d_pos hR0
  have hd1 : d ≤ 1 := (div_le_one hR0).2 (hw.d_le_one.trans hR)
  obtain ⟨-, hb₀, hb₁⟩ := hnorm ν hν d l hd hd1 hl1
  have hbν : Observation.pointVarianceNormalization ν η d l ∈ Icc (n₀ * a₀) n :=
    ⟨(mul_le_mul_of_nonneg_left hc₀' hn₀.le).trans hb₀, hb₁.trans (le_max_left _ _)⟩
  have hcν : Observation.meanTime ν ∈ Icc a₀ 1 := ⟨hc₀', hc₁⟩
  have hV := inv_mul_mem_Icc (mul_pos ha₀ ha).le (mul_pos hn₀ ha₀) hXav hbν
  have hQ := inv_mul_mem_Icc (mul_pos ha₀ ha).le ha₀ hYav hcν
  rw [← observation_pointVariance_eq] at hV
  rw [← observation_measuredNoise_eq, div_one] at hQ
  exact ⟨⟨hN.1, hN.2.trans hCC₀⟩, ⟨(min_le_left _ _).trans hV.1, hV.2.trans hCb₀⟩,
    ⟨(min_le_right _ _).trans hQ.1, hQ.2.trans hCb⟩⟩

end KPZ.Strong
