module

public import KPZ.Statements.Sec10.Stationary
public import KPZ.Statements.Sec10.Boxes
import KPZ.Proofs.Sec10.Stationary.Spatial
import KPZ.Proofs.Sec10.Stationary.Future
import KPZ.Proofs.Sec10.Stationary.Translation
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Closed.FoundationsStationaryInvariance

/-! Proposition 10.4, from the periodic box bound.
The disk and annulus estimates give the spatial assertion. The time increment
uses Gaussian smoothing, with the noise fully removed at short times. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

open StationaryProof

public theorem stationaryHeightBounds_of (h : PeriodicBoxBounds.Stmt) : StationaryHeightBounds.Stmt := by
  intro η Cw hw₁
  obtain ⟨KS, hKS, hS⟩ := stationary_spatial (η := η) hw₁ h
  obtain ⟨KT, hKT, hT⟩ := stationary_future_origin (η := η) hw₁ h
  refine ⟨max KS KT, hKS.trans (le_max_left _ _), ?_⟩
  intro p hp
  obtain ⟨CS, hCS, hS⟩ := hS p hp
  obtain ⟨CT, hCT, hT⟩ := hT p hp
  refine ⟨max CS CT, hCS.trans_le (le_max_left _ _), ?_⟩
  intro l hl₈ hlt Ω _ P _ ξ hξ Ωl _ Pl _ ξl hξl d v hw μ hμ H hH hmap hind y
  have hd := hw.d_pos
  have hv := hw.v_pos.le
  have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_ofReal (hw.d_le_one.trans
    (by norm_num : (1 : ℝ) ≤ 8))).trans (by simpa using hl₈)
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hper := (Foundations.StationaryProof.start_support hl hlt hμ hH hmap).mono fun _ h => h.1
  constructor
  · intro t ht hside
    have hr : 0 ≤ growthRadius η d v P ξ t := Real.sqrt_nonneg _
    have hside' := (mul_le_mul_of_nonneg_right (le_max_left KS KT) hr).trans hside
    obtain ⟨hmem, hn⟩ := hS hl₈ hlt hξ hξl hw hμ hH hmap hind ht hside' y
    have hA : 0 ≤ twoEndedGrowthSize η d v P ξ t := by unfold twoEndedGrowthSize; positivity
    exact ⟨hmem, hn.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hA))⟩
  · intro t b ht hb hside
    let H' := Energy.translateHeight y ∘ H
    have hH' : Measurable H' := (Energy.measurable_translateHeight y).comp hH
    have hmap' : Pl.map H' = μ := by
      dsimp only [H']
      rw [← Measure.map_map (Energy.measurable_translateHeight y) hH, hmap]
      exact Energy.map_translateHeight Foundations.stationaryInvariance hd hv hdl hlt hμ y
    have hi : MeasurableSpace.comap H' inferInstance ≤ MeasurableSpace.comap H inferInstance := by
      dsimp only [H']
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (Energy.measurable_translateHeight y).comap_le
    have hind' := indep_of_indep_of_le_left hind hi
    let u := max t (max b 2)
    have hr : 0 ≤ growthRadius η d v P ξ u := Real.sqrt_nonneg _
    have hside' := (mul_le_mul_of_nonneg_right (le_max_right KS KT) hr).trans hside
    obtain ⟨hmem, hn⟩ := hT hl₈ hlt hξ hξl hw hμ hH' hmap' hind' ht hb hside'
    have he := stationary_future_translate (η := η) hd hv hdl hlt hξl hH hper hind ht b
      (velocity η d v P ξ * t) y (ENNReal.ofReal p)
    have hA : 0 ≤ twoEndedGrowthSize η d v P ξ u := by unfold twoEndedGrowthSize; positivity
    have hnorm := (ENNReal.ofReal_le_ofReal hn).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right CS CT) hA))
    rw [ofReal_lpNorm hmem] at hnorm
    exact ⟨he.trans_lt hmem.eLpNorm_lt_top, he.trans_le hnorm⟩

end KPZ
