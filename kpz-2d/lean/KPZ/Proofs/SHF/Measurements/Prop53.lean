module

public import KPZ.Statements.SHF.Coupling
import KPZ.Proofs.SHF.Measurements.Assembly
import KPZ.Proofs.SHF.Measurements.LimitSideEv
import KPZ.Proofs.SHF.Measurements.PrelimitMoments
import KPZ.Proofs.SHF.Measurements.SpreadPrelimit
import KPZ.Proofs.SHF.Measurements.PrelimitIdentities
import KPZ.Proofs.SHF.Measurements.LscLimit
import KPZ.Proofs.SHF.Measurements.SeqFacts
import KPZ.Proofs.SHF.Coupling.Covariance
import KPZ.Proofs.Foundations.Maps.Torus
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Proposition 5.3 (Convergence of the measurements)

Source: `paper-shf/sections/05-coupling.tex:74-98` (Proposition 5.3, `p.meas`, and its proof).

`KPZ.SHF.measurementLimits : MeasurementLimits.Stmt`. The constant is `C(r) = C₅.₂(log₊ max(r, 1))`
with `C₅.₂` the function of Lemma 5.2 (`covarianceBound`); the ingredients are listed in
`KPZ.Proofs.SHF.Measurements.Assembly`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace KPZ.SHF

open MeasurementsProof

/-- **Proposition 5.3 (Convergence of the measurements)** (`05-coupling.tex:74-84`). -/
theorem measurementLimits : MeasurementLimits.Stmt := by
  unfold MeasurementLimits.Stmt
  intro η
  obtain ⟨C₅, hC₅pos, hC₅⟩ := covarianceBound η
  refine ⟨fun r => C₅ (max (Real.log (max r 1)) 0), fun r => hC₅pos _, fun r hr => ?_, ?_⟩
  · simp only [max_eq_right hr, max_self]
  intro θ S φ hφ Ω _ P _ ν1 ν2 Z1 Z2 Ψ hC R hR
  dsimp only
  have hφt := hφ.tendsto_atTop
  have hR₀ : 0 < unitLength η θ := length_pos S.toStationarySequence
  have hL := limit_side_ev hC (prelimit_pos S hφt)
    (fun t b y hb => by
      obtain ⟨M, hM⟩ := prelimit_moments S hφt t b y hb
      exact ⟨M, hM.mono fun k hk => hk.1⟩)
    (fun t b y hb => by
      obtain ⟨M, hM⟩ := prelimit_moments S hφt t b y hb
      exact ⟨M, hM.mono fun k hk => hk.2⟩) hR
  dsimp only at hL
  obtain ⟨⟨hfin, hid, hEk⟩, hy⟩ := hL
  obtain ⟨hbd, hE⟩ := eventually_prelimit_facts hC₅ S hφt hR
  set C' := C₅ (max (Real.log (R / unitLength η θ)) 0) with hC'
  have hC'pos : 0 < C' := hC₅pos _
  have hCeq : C₅ (max (Real.log (max (R / unitLength η θ) 1)) 0) = C' := by
    rw [log_max_one (div_pos hR hR₀)]
  set T := (R ^ 2).toNNReal
  set κ := fun y => futureCovariance P (ν1 T) (ν2 T) (R ^ 2) y with hκ
  -- the convergence of `½E[U^{(k)}(0)U^{(k)}(y)]`
  have hA : ∀ y, Tendsto (fun k => halfU S (φ k) R y) atTop (𝓝 (κ y)) := fun y =>
    (hy y).2.2.2
  have hside := S.tendsto_side.comp hφt
  have hκb : ∀ y, 0 ≤ κ y ∧ κ y ≤ C' * (1 + ‖y‖ / R) ^ (-3 : ℝ) := by
    intro y
    have hev := (eventually_mem_cell hside y).and hbd
    exact ⟨ge_of_tendsto (hA y) (hev.mono fun k hk => (hk.2 y hk.1).1),
      le_of_tendsto (hA y) (hev.mono fun k hk => (hk.2 y hk.1).2)⟩
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hEnn := ge_of_tendsto hEk hE
  have hS1 : 1 ≤ limitSpread P (ν1 0) R := by
    rw [hid]
    have := div_nonneg hEnn hlog.le
    linarith
  refine ⟨hfin, hid, hS1, fun y => ⟨(hy y).1, (hy y).2.1, (hy y).2.2.1, (hκb y).1, ?_⟩, ?_⟩
  · rw [hCeq]
    exact (hκb y).2
  -- the measurements of the mollified equation converge
  unfold MeasurementsConverge
  intro μ hμ N
  dsimp only
  have hev := eventually_facts S.toStationarySequence hφt hR
  have hgood : ∀ᶠ k in atTop, S.eps (φ k) ≤ 1 ∧ S.eps (φ k) ≤ R ∧
      8 ≤ S.side (φ k) ∧ R ≤ S.side (φ k) := by
    filter_upwards [hev] with k hk
    obtain ⟨-, heps, hside'⟩ := hk
    have h1 := le_max_left R 1
    have h2 := le_max_right R 1
    exact ⟨heps.trans (min_le_right _ _), heps.trans (min_le_left _ _), by linarith,
      by linarith⟩
  -- the spread
  have hsp : Tendsto (fun k => spread (μ k)) atTop (𝓝 (limitSpread P (ν1 0) R)) := by
    rw [hid]
    refine ((hEk.div_const _).const_add 1).congr' ?_
    filter_upwards [hgood] with k hk
    exact (spread_prelimit S.toStationarySequence hR hk.2.1 hk.2.2.2 (hμ k)).symm
  -- the covariance
  have hcov : ∀ y : Plane, Tendsto (fun k => prelimitCovariance η (S.eps (φ k) / R)
      (S.v (φ k)) (μ k) (N.P k) (N.ξ k) 1 (R⁻¹ • y)) atTop (𝓝 (κ y)) := by
    intro y
    refine (hA y).congr' ?_
    filter_upwards [hgood] with k hk
    exact (prelimitCovariance_eq_halfU S hk.2.2.1 hk.1 hR (hμ k) (N.white k) y).symm
  -- the point variance
  have hlsc := lsc_tendsto η (d := fun k => S.eps (φ k) / R)
    (l := fun k => ENNReal.ofReal (S.side (φ k) / R)) (fun k => div_pos (S.eps_pos _) hR)
    (by simpa using (S.tendsto_eps.comp hφt).div_const R)
    (by
      refine tendsto_atTop_mono (fun k => ?_) (hside.atTop_div_const hR)
      rw [ENNReal.toReal_ofReal']
      exact le_max_left _ _)
    (fun k => ENNReal.ofReal_lt_top)
  have hpv : Tendsto (fun k => Weak.pointVariance η (S.eps (φ k) / R) (S.v (φ k)) (μ k) (N.P k)
      (N.ξ k)) atTop (𝓝 (limitVariance P (ν1 T) (ν2 T) R)) := by
    have hlim := (hlsc.inv₀ (by positivity)).mul (hA 0)
    rw [inv_div] at hlim
    refine hlim.congr' ?_
    filter_upwards [hgood] with k hk
    exact (pointVariance_eq_halfU S hk.2.2.1 hk.1 hR (hμ k) (N.white k)).symm
  -- the noise measurement: dominated convergence
  have hint : Integrable (fun z : Plane => C' * (1 + ‖z‖ / R) ^ (-3 : ℝ)) := by
    have h3 : (Module.finrank ℝ Plane : ℝ) < 3 := by
      rw [finrank_euclideanSpace_fin]
      norm_num
    have h := ((integrable_one_add_norm (μ := (volume : Measure Plane)) h3).comp_smul
      (inv_ne_zero hR.ne')).const_mul C'
    refine h.congr (ae_of_all _ fun z => ?_)
    simp only
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), inv_mul_eq_div]
  have hDCT : Tendsto (fun k => ∫ z, (cell (ENNReal.ofReal (S.side (φ k)))).indicator
      (halfU S (φ k) R) z) atTop (𝓝 (∫ z, κ z)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hint ?_
    · filter_upwards [hgood] with k hk
      exact ((integrableOn_halfU S hk.2.2.1 hk.1 hR).integrable_indicator
        (Maps.measurableSet_cell _)).aestronglyMeasurable
    · filter_upwards [hbd] with k hk
      refine ae_of_all _ fun z => ?_
      by_cases hz : z ∈ cell (ENNReal.ofReal (S.side (φ k)))
      · rw [Set.indicator_of_mem hz, Real.norm_of_nonneg (hk z hz).1]
        exact (hk z hz).2
      · rw [Set.indicator_of_notMem hz, norm_zero]
        positivity
    · refine ae_of_all _ fun z => (hA z).congr' ?_
      filter_upwards [eventually_mem_cell hside z] with k hk
      exact (Set.indicator_of_mem hk _).symm
  have hQ : Tendsto (fun k => Weak.measuredNoise η (S.eps (φ k) / R) (S.v (φ k)) (μ k) (N.P k)
      (N.ξ k)) atTop (𝓝 (limitNoise P (ν1 T) (ν2 T) R)) := by
    refine (hDCT.const_mul (R ^ 2)⁻¹).congr' ?_
    filter_upwards [hgood] with k hk
    rw [measuredNoise_eq_halfU S hk.2.2.1 hk.1 hR (hμ k) (N.white k),
      integral_indicator (Maps.measurableSet_cell _)]
  refine ⟨hsp, hcov, hpv, hQ, ?_⟩
  -- the coupling
  unfold Weak.measuredCoupling limitCoupling
  exact hQ.div (hsp.pow 3) (pow_ne_zero 3 (by linarith))

end KPZ.SHF
