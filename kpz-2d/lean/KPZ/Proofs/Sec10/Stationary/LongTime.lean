module

public import KPZ.Statements.Sec10.Boxes
public import KPZ.Defs.StationaryLaw
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import KPZ.Proofs.Sec10.Stationary.Spatial
import KPZ.Proofs.Sec10.Stationary.TimeNorm
import KPZ.Proofs.Sec10.Stationary.RepBounds
import KPZ.Proofs.Sec10.Stationary.BoxInput
import KPZ.Proofs.Sec10.Stationary.BootstrapStep
import KPZ.Proofs.Sec10.Stationary.Scales
import KPZ.Proofs.Sec10.Stationary.RadiusLog
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable

/-! The once-smoothed time increment at the origin for `t ≥ 2`,
Step 3 of the proof of Proposition 10.4. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.StationaryProof

public theorem stationary_long_time {η : Mollifier} {Cw : ℝ} (hw₁ : 1 ≤ Cw)
    (hbox : PeriodicBoxBounds.Stmt) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧
    ∀ {l : ℝ≥0∞}, 8 ≤ l → l < ⊤ →
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {ξ : NoiseSpace ⊤ → Ω → ℝ}, IsRegularWhiteNoise ⊤ ξ P →
    ∀ {Ωl : Type} [MeasurableSpace Ωl] {Pl : Measure Ωl} [IsProbabilityMeasure Pl]
      {ξl : NoiseSpace l → Ωl → ℝ}, IsRegularWhiteNoise l ξl Pl →
    ∀ {d v : ℝ}, TwoSidedWindow Cw d v →
    ∀ {μ : Measure Height}, IsStationaryLaw η d v l μ →
    ∀ {H : Ωl → Height}, Measurable H → Pl.map H = μ →
      Indep (MeasurableSpace.comap H inferInstance) (noiseSigma ξl (Ici 0 ×ˢ univ)) Pl →
    ∀ {t : ℝ}, 2 ≤ t → K * growthRadius η d v P ξ t ≤ l.toReal →
      let V := fun ω => smoothedHeight 1 (flow η d v ξl 0 t (H ω) ω) 0 -
        smoothedHeight 1 (H ω) 0 - velocity η d v P ξ * t
      MemLp V (ENNReal.ofReal p) Pl ∧ lpNorm V (ENNReal.ofReal p) Pl ≤ C * twoEndedGrowthSize η d v P ξ t := by
  obtain ⟨KS, hKS, hspatial⟩ := stationary_spatial (η := η) hw₁ hbox
  obtain ⟨KB, hKB, htheta⟩ := stationaryTheta_from_box (η := η) hw₁ hbox
  obtain ⟨CR, hCR, hrep⟩ := stationary_rep_bounds η Cw hw₁
  obtain ⟨G, δ, hG, hδ, hRat⟩ := stationary_growth_ratios η Cw hw₁
  refine ⟨max KS KB, hKS.trans (le_max_left _ _), ?_⟩
  intro p hp
  have hp₂ : 1 ≤ p * 2 := by linarith
  obtain ⟨CS, hCS, hS⟩ := hspatial (p * 2) hp₂
  obtain ⟨CB, hCB, hB⟩ := htheta (p * 2) hp₂
  let CM := Real.log 50 + 2 * (G / δ + 2) + p * CR ^ (1 / p)
  have hCM : 0 ≤ CM := by
    dsimp only [CM]
    have hp₀ : 0 ≤ p := zero_le_one.trans hp
    have hG₀ : 0 ≤ G := zero_le_one.trans hG
    exact add_nonneg (add_nonneg (Real.log_nonneg (by norm_num)) (by positivity)) (by positivity)
  refine ⟨8 * 1152 ^ 2 * (1 + CS + CB) ^ 2 + CM, by positivity, ?_⟩
  intro l hl₈ hlt Ω _ P _ ξ hξ Ωl _ Pl _ ξl hξl d v hw μ hμ H hH hmap hind t ht hside
  let A := twoEndedGrowthSize η d v P ξ t
  let r := growthRadius η d v P ξ t
  let γ := velocity η d v P ξ
  let X := fun ω => (weightedOsc r 0 (H ω)).toReal / A
  let Θ := stationaryTheta η d v ξl t r γ A
  have hA : 1 ≤ A := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hAp := zero_lt_one.trans_le hA
  have hr : 0 < r := Real.sqrt_pos.2 (mul_pos (by linarith) hAp)
  have hRsc : r ^ 2 = t * A := Real.sq_sqrt (mul_nonneg (by linarith) hAp.le)
  have hr' : 6 / 5 ≤ r := by
    apply (sq_le_sq₀ (by norm_num) hr.le).1
    rw [hRsc]
    exact (by linarith : (6 / 5 : ℝ) ^ 2 ≤ t).trans
      (le_mul_of_one_le_right (by linarith) hA)
  have hd := hw.d_pos
  have hv := hw.v_pos.le
  have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_ofReal (hw.d_le_one.trans
    (by norm_num : (1 : ℝ) ≤ 8))).trans (by simpa using hl₈)
  have hSm := hS hl₈ hlt hξ hξl hw hμ hH hmap hind ht
    ((mul_le_mul_of_nonneg_right (le_max_left KS KB) hr.le).trans hside) 0
  have he := hSm.2.trans_eq (by rw [mul_comm])
  obtain ⟨hXm, hXn, hXfin⟩ := box_to_normalized hAp (by linarith : 0 < p * 2) hCS.le hSm.1 he
  have hXb : ∀ᵐ ω ∂Pl, ∀ x : Plane, |smoothedHeight 1 (H ω) x - smoothedHeight 1 (H ω) 0| ≤
      A * X ω * (1 + ‖x‖ / r) ^ (9 / 10 : ℝ) := by
    filter_upwards [hXfin] with ω hω
    intro x
    have hh := weightedOsc_point hr 0 hω x
    simpa only [X, heightWeight, sub_zero, mul_comm A, div_mul_cancel₀ _ hAp.ne'] using hh
  obtain ⟨hΘm, hΘn, hΘb⟩ := hB hl₈ hlt hξ hξl hw ht
    ((mul_le_mul_of_nonneg_right (le_max_right KS KB) hr.le).trans hside)
  have hX₀ ω : 0 ≤ X ω := div_nonneg ENNReal.toReal_nonneg hAp.le
  have hΘ₀ := stationaryTheta_nonneg η d v ξl t r γ hAp.le
  obtain ⟨M, hMm, hMn, hpoint⟩ := hrep hl₈ hlt hξl hw hμ hH hmap hind ht hA hr' hRsc
    X Θ hX₀ hΘ₀ hXb hΘb p hp
  have hlog : Real.log r ≤ (G / δ + 2) * A :=
    radius_log_uniform (fun s => show 1 ≤ twoEndedGrowthSize η d v P ξ s from
      le_add_of_nonneg_right (Real.sqrt_nonneg _)) hG hδ
        (fun s hs => (hRat Ω P ξ hξ d v hw 2 s le_rfl hs).1) ht
  have hMn' : lpNorm M (ENNReal.ofReal p) Pl ≤ CM * A := by
    have hh := removal_grid_log hA (by linarith only [hr']) hlog
    dsimp only [CM]
    nlinarith only [hMn, hh, mul_le_mul_of_nonneg_left hA
      (show 0 ≤ p * CR ^ (1 / p) from mul_nonneg (zero_le_one.trans hp) (by positivity))]
  let V := fun ω => smoothedHeight 1 (flow η d v ξl 0 t (H ω) ω) 0 -
    smoothedHeight 1 (H ω) 0 - γ * t
  have hm (F : Ωl → Height) (hF : Measurable F) :
      Measurable (fun ω => smoothedHeight 1 (F ω) 0) :=
    Foundations.maximiserMeasurable.1.comp ((measurable_const.prodMk hF).prodMk measurable_const)
  have hVm := ((hm _ (Foundations.StationaryProof.measurable_random_flow (η := η) hd hv hdl hξl
    (by linarith : 0 ≤ t) hH)).sub (hm _ hH)).sub_const (γ * t)
  have hpt : ∀ᵐ ω ∂Pl, |V ω| ≤ (8 * 1152 ^ 2 * A) * (1 + X ω + Θ ω) ^ 2 + |M ω| := by
    filter_upwards [hpoint] with ω hω
    have hXω := hX₀ ω
    have hΘω := hΘ₀ ω
    have hbase : 1 ≤ 1152 * (1 + X ω + Θ ω) := by linarith
    have hpw : (1152 * (1 + X ω + Θ ω)) ^ (10 / 11 : ℝ) ≤ 1152 * (1 + X ω + Θ ω) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hbase
        (show (10 / 11 : ℝ) ≤ 1 by norm_num)
    refine hω.2.trans (add_le_add ?_ (le_abs_self _))
    calc
      _ ≤ 8 * A * (1152 * (1 + X ω + Θ ω)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hpw 2) (by positivity)
      _ = _ := by ring
  obtain ⟨hmem, hn⟩ := quadratic_increment_norm hp
    (show 0 ≤ 8 * 1152 ^ 2 * A by positivity) hX₀ hΘ₀ hXm hΘm hMm hVm.aemeasurable hpt
  refine ⟨hmem, hn.trans ?_⟩
  calc
    _ ≤ (8 * 1152 ^ 2 * A) * (1 + CS + CB) ^ 2 + CM * A := by
      refine add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ 2) (by positivity)) hMn'
      · exact add_nonneg (add_nonneg zero_le_one lpNorm_nonneg) lpNorm_nonneg
      · exact add_le_add (add_le_add_right hXn 1) hΘn
    _ = _ := by ring

end KPZ.StationaryProof
