module

public import KPZ.Statements.Sec11.Limit
import KPZ.Statements.Sec11.LimitInstances
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-! The anchoring of the smoothed height passes to its fixed-time limit
(Step 2 of the proof of Theorem 11.1). -/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace KPZ

open scoped ENNReal

private theorem smooth_slice (f : Height) (hf : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (r b c A : ℝ) :
    ⇑(toHeight (fun x => (smoothedHeight 1 f (r • x) - b - c) / A)) =
      fun x => (smoothedHeight 1 f (r • x) - b - c) / A := by
  have hc : Continuous (smoothedHeight 1 f) :=
    (Foundations.smoothedHeightCalculus f hf 1 one_pos).2.1.continuous
  apply toHeight_of_continuous
  exact (((hc.comp (continuous_id.const_smul r)).sub continuous_const).sub continuous_const).div_const A

/-- At each deterministic time the prelimit slice is the smoothed stationary height in
the rescaled coordinates. -/
public theorem stationaryScale_heightSlice_apply_ae {η : Mollifier} {Cw : ℝ}
    (S : StationaryScale η Cw) (t : ℝ) :
    ∀ᵐ ω ∂S.P, ∀ x, S.heightSlice t ω x =
      (smoothedHeight 1 (S.H (S.T * t) ω) (S.radius η • x) -
        smoothedHeight 1 (S.H 0 ω) 0 -
        velocity η S.d S.v S.Pp S.ξp * (S.T * t)) / S.size η S.T := by
  obtain ⟨n, hn⟩ := exists_nat_ge (-(S.T * t))
  have ht : -(n : ℝ) ≤ S.T * t := by simpa only [neg_neg] using neg_le_neg hn
  filter_upwards [(S.stationary.solves n).periodic] with ω hω x
  have hp : IsPeriodic S.side (S.H (S.T * t) ω) := hω _ ht
  have hl : 0 < S.side := lt_of_lt_of_le (by norm_num) S.side_ge
  have hb := KPZ.Foundations.Tools.bounded_of_periodic hl S.side_lt (h := S.H (S.T * t) ω) hp
  unfold StationaryScale.heightSlice
  rw [smooth_slice _ hb]

public theorem heightSlice_at_origin {η : Mollifier} {Cw : ℝ}
    (S : StationaryScale η Cw) : ∀ᵐ ω ∂S.P, S.heightSlice 0 ω 0 = 0 := by
  filter_upwards [stationaryScale_heightSlice_apply_ae S 0] with ω hω
  rw [hω]
  simp only [smul_zero, mul_zero, sub_self, zero_div]

/-- The height of a strong limit vanishes at its space-time origin almost surely. -/
public theorem strongLimitAlong_ae_height_at_origin {η : Mollifier} {Cw : ℝ}
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Z : Ω → Landscape × LimitHeight} {S : ℕ → StationaryScale η Cw}
    (h : StrongLimitAlong P Z S) : ∀ᵐ ω ∂P, (Z ω).2 (0, 0) = 0 := by
  let eval : ((Fin 0 → KernelSlice) × (Fin 1 → Height)) → ℝ :=
    fun f => f.2 0 0
  have heval : Continuous eval :=
    (continuous_eval_const 0).comp ((continuous_apply 0).comp continuous_snd)
  have hc := (h.2.2 0 1 Fin.elim0 (fun _ => 0)).continuous_comp heval
  have hzero (n : ℕ) : (fun ω : (S n).Ω => eval
      ((fun i => (S n).continuousSlice η (Fin.elim0 i) ω),
        fun _ => (S n).heightSlice 0 ω)) =ᵐ[(S n).P] fun _ => 0 :=
    heightSlice_at_origin (S n)
  have hc := hc.congr hzero EventuallyEq.rfl
  have hn : TendstoInDistribution (fun n (_ : (S n).Ω) => (0 : ℝ)) atTop
      (fun _ : Ω => (0 : ℝ)) (fun n => (S n).P) P := by
    refine ⟨fun _ => measurable_const.aemeasurable, measurable_const.aemeasurable, ?_⟩
    simp only [Measure.map_const, measure_univ, one_smul]
    exact tendsto_const_nhds
  have hlaw := tendstoInDistribution_unique _ hc hn
  have hm : AEMeasurable (fun ω => (Z ω).2 (0, 0)) P := hc.aemeasurable_limit
  rw [ae_iff]
  change P ((fun ω => (Z ω).2 (0, 0)) ⁻¹' ({0} : Set ℝ)ᶜ) = 0
  rw [← Measure.map_apply_of_aemeasurable hm (measurableSet_singleton (0 : ℝ)).compl]
  change P.map (fun ω => (Z ω).2 (0, 0)) = P.map (fun _ : Ω => (0 : ℝ)) at hlaw
  rw [hlaw, Measure.map_const, measure_univ, one_smul]
  rw [Measure.dirac_apply]
  simp

end KPZ
