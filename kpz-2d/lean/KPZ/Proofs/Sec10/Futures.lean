module

public import KPZ.Statements.Sec10.Contrast
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Closed.SizeGrows
import KPZ.Proofs.Closed.StationaryHeightBounds
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Sec08.StationaryRemoval.Laws
import KPZ.Proofs.Sec10.Futures.Events
import KPZ.Proofs.Sec10.Futures.Heat
import KPZ.Proofs.Sec10.HighValues
import KPZ.Proofs.Sec10.Represent
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-! Lemma 10.6. Combine a high value of the
first two-ended field with an upper bound on the second future and a lower
bound on the removal correction. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace KPZ

open Foundations FuturesProof

private theorem futures_thresholds {a δ C c : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hC : 0 < C) (hc : 0 < c) :
    ∃ T : ℝ, ∀ t ≥ T, ∀ A ≥ a * (t / 2) ^ δ, 2 ≤ t →
      2 * Real.log t + (1 + Real.log 2) ≤ A / 2 ∧ C * Real.exp (-A / 2) ≤ c / 4 := by
  let k := a / (2 : ℝ) ^ δ
  have hk : 0 < k := by dsimp [k]; positivity
  have hlog := (isLittleO_log_rpow_atTop hδ).def (show 0 < k / 8 by positivity)
  have hgrow := (tendsto_rpow_atTop hδ).const_mul_atTop hk
  have hlarge := hgrow.eventually_ge_atTop (4 * (1 + Real.log 2))
  have hrem := hgrow.eventually_ge_atTop (2 * Real.log (4 * C / c))
  refine eventually_atTop.1 ?_
  change ∀ᶠ t : ℝ in atTop, ∀ A ≥ a * (t / 2) ^ δ, 2 ≤ t →
    2 * Real.log t + (1 + Real.log 2) ≤ A / 2 ∧ C * Real.exp (-A / 2) ≤ c / 4
  filter_upwards [hlog, hlarge, hrem] with t hl hg hr A hA ht
  have hpow : 0 ≤ t ^ δ := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)), Real.norm_of_nonneg hpow] at hl
  have he : a * (t / 2) ^ δ = k * t ^ δ := by
    rw [Real.div_rpow (by linarith : 0 ≤ t) (by norm_num : (0 : ℝ) ≤ 2)]
    dsimp only [k]
    ring
  rw [he] at hA
  refine ⟨by linarith only [hl, hg, hA], ?_⟩
  have hz : 0 < 4 * C / c := by positivity
  have hh : Real.exp (-A / 2) ≤ (4 * C / c)⁻¹ := by
    rw [← Real.exp_log hz, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    linarith only [hr, hA]
  exact (mul_le_mul_of_nonneg_left hh hC.le).trans_eq (by field_simp)

public theorem independentFutureContrast : IndependentFutureContrast.Stmt := by
  intro η Cw hCw
  obtain ⟨KS, hKS, hstationary⟩ := stationaryHeightBounds η Cw hCw
  obtain ⟨D, hD, hstationary⟩ := hstationary 1 le_rfl
  obtain ⟨KR, TR, c, hKR, hTR, hc, hhigh⟩ :=
    periodicHighValues η Cw (2 * D + 2) hCw (by positivity)
  obtain ⟨C, hC, hrep⟩ := stationaryRepresentation η Cw hCw 1 one_pos
  obtain ⟨δ, a, _, hδ, _, ha, _, hgrowth⟩ := sizeGrows η Cw hCw
  obtain ⟨T, hT⟩ := futures_thresholds ha hδ hC hc
  refine ⟨max KS KR, max TR T, c / 4, hKS.trans (le_max_left _ _),
    hTR.trans (le_max_left _ _), by positivity, ?_⟩
  intro l hl₈ hlt Ω _ P _ ξ hξ Ωl mΩ Pl _ ξ₁ ξ₂ hξ₁ hξ₂ d v hw μ hμ H hH hmap
  dsimp only
  intro hind hjoint t b htt hb hside
  have htr := (le_max_left TR T).trans htt
  have ht := hTR.trans htr
  have ht₀ : 0 < t := by linarith
  have hb₁ : 1 ≤ b := hb.elim (fun h => h.ge) (fun h => h.symm ▸ (by linarith : 1 ≤ t))
  have hbt : b ≤ t := hb.elim (fun h => h.trans_le (by linarith)) (fun h => h.le)
  have hmax : max t (max b 2) = t := max_eq_left (max_le hbt ht)
  let A := twoEndedGrowthSize η d v P ξ t
  let γ := velocity η d v P ξ * t
  have hA₁ (s : ℝ) : 1 ≤ twoEndedGrowthSize η d v P ξ s :=
    le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hA : 0 < A := zero_lt_one.trans_le (hA₁ t)
  have hpow : a * (t / 2) ^ δ ≤ A :=
    (hgrowth Ω P ξ hξ d v hw 2 t le_rfl ht).1.trans (div_le_self hA.le (hA₁ 2))
  obtain ⟨hlog, hsmall⟩ := hT t ((le_max_right TR T).trans htt) A hpow ht
  have hr : 0 ≤ growthRadius η d v P ξ t := Real.sqrt_nonneg _
  have hsideS := (mul_le_mul_of_nonneg_right (le_max_left KS KR) hr).trans hside
  have hsideR := (mul_le_mul_of_nonneg_right (le_max_right KS KR) hr).trans hside
  have hd := hw.d_pos
  have hv := hw.v_pos.le
  have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_ofReal (hw.d_le_one.trans
    (by norm_num : (1 : ℝ) ≤ 8))).trans (by simpa only [ENNReal.ofReal_ofNat] using hl₈)
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  let m₁ := noiseSigma ξ₁ (Ici 0 ×ˢ univ)
  let m₂ := noiseSigma ξ₂ (Ici 0 ×ˢ univ)
  let mH := MeasurableSpace.comap H inferInstance
  let _ : MeasurableSpace Ωl := mΩ
  have hm₁ : m₁ ≤ mΩ := Regional.noiseSigma_le hξ₁.toIsWhiteNoise
  have hm₂ : m₂ ≤ mΩ := Regional.noiseSigma_le hξ₂.toIsWhiteNoise
  have hmH : mH ≤ mΩ := hH.comap_le
  have hind₁ : Indep mH m₁ Pl := indep_of_indep_of_le_right hjoint le_sup_left
  have hind₂ : Indep mH m₂ Pl := indep_of_indep_of_le_right hjoint le_sup_right
  have hind' : Indep m₁ (mH ⊔ m₂) Pl := by
    apply (StationaryRemovalProof.indep_join_left hmH hm₂ hm₁ hind.symm ?_).symm
    rw [sup_comm]
    exact hjoint
  have hper := (StationaryProof.start_support hl hlt hμ hH hmap).mono fun _ h => h.1
  let Y (ζ : NoiseSpace l → Ωl → ℝ) (ω : Ωl) :=
    smoothedHeight b (flow η d v ζ 0 t (H ω) ω) 0 - smoothedHeight 1 (H ω) 0
  let W (ω : Ωl) := twoEndedHeight η d v ξ₁ 1 (t + 1) 0 0 ω
  obtain ⟨Z, hZ, hZeq⟩ := point_version (η := η) hd hv hdl hξ₁ ht
  obtain ⟨V, hV, hVeq⟩ :=
    increment_version (η := η) (b := b) (γ := γ) hd hv hdl hlt hξ₂ ht₀.le H hper
  obtain ⟨R, hR, hmoment, hidentity⟩ :=
    hrep l hl₈ hlt Ωl Pl ξ₁ hξ₁ d v hw μ hμ H hH hmap hind₁ t ht 0
  have hY₁ : ∀ᵐ ω ∂Pl, W ω + R ω - (2 * Real.log t + (1 + Real.log 2)) ≤ Y ξ₁ ω := by
    have hperiodic := (flowBasic η d v l hd hv hdl hlt Ωl Pl ξ₁ hξ₁ 0 t ht₀.le).2.2.1
    have hconv := (twoEndedConvex η d v l hd hv hdl Ωl Pl ξ₁ hξ₁.toIsWhiteNoise 1 (t + 1)
      (by linarith)).2.2.1
    filter_upwards [hper, hperiodic, hidentity] with ω hh hp hident
    obtain ⟨C₀, hC₀⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := H ω) hh
    let U := flow η d v ξ₁ 0 t (H ω) ω
    obtain ⟨CU, hCU⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := U) (hp _ hh).1
    let F (x : Plane) := twoEndedHeight η d v ξ₁ 1 (t + 1) x 0 ω
    have hFc : ConvexOn ℝ univ fun x : Plane =>
        F x + Real.log (heatKernel t (0 - x)) + ‖x‖ ^ 2 / 2 := by
      obtain ⟨_, hcx⟩ := hconv ω
      refine ⟨convex_univ, fun x _ y _ α β hα hβ hab => ?_⟩
      have hh := hcx (x := (x, 0)) (y := (y, 0)) (a := α) (b := β)
        (mem_univ _) (mem_univ _) hα hβ hab
      simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, norm_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        show t + 1 - 1 = t by ring, F] using hh
    obtain ⟨hint, hval⟩ := hident
    have hL := represented_lower (H ω) (fun x => (le_abs_self _).trans (hC₀ x))
      F ht₀ hFc hint
    have hS := smooth_lower ht hb U (fun x => (le_abs_self _).trans (hCU x))
    change smoothedHeight 1 U 0 = Real.log (∫ x, heatKernel t (0 - x) *
      Real.exp (smoothedHeight 1 (H ω) x + F x)) + R ω at hval
    change F 0 + R ω - (2 * Real.log t + (1 + Real.log 2)) ≤
      smoothedHeight b U 0 - smoothedHeight 1 (H ω) 0
    linarith only [hL, hS, hval]
  have hW := hhigh l hl₈ hlt Ω P ξ hξ Ωl Pl ξ₁ hξ₁ d v hw 1 t htr hsideR
  let E := {ω | γ + (2 * D + 2) * A < Z ω}
  let G := {ω | V ω ≤ 2 * D * A}
  let B := {ω | R ω < -A / 2}
  let S := {ω | A < Y ξ₁ ω - Y ξ₂ ω}
  have hEm : MeasurableSet[m₁] E := measurableSet_lt measurable_const hZ
  have hGm : MeasurableSet[mH ⊔ m₂] G := measurableSet_le hV measurable_const
  have hE : ENNReal.ofReal c ≤ Pl E := by
    rw [← measure_congr (show {ω | γ + (2 * D + 2) * A < W ω} =ᵐ[Pl] E from
      hZeq.mono fun ω hω => propext (by
        change W ω = Z ω at hω
        change _ < W ω ↔ _ < Z ω
        rw [hω]))]
    simpa only [add_comm 1 t] using hW
  have hheight := (hstationary l hl₈ hlt Ω P ξ hξ Ωl Pl ξ₂ hξ₂ d v hw μ hμ H hH hmap hind₂ 0).2
    t b ht₀.le hb₁
  rw [hmax] at hheight
  obtain ⟨hLp, hnorm⟩ := hheight hsideS
  have htail := upper_tail hLp.aestronglyMeasurable.aemeasurable hD hA
    (by simpa only [ENNReal.ofReal_one] using hnorm)
  have hGt : Pl Gᶜ ≤ ENNReal.ofReal (1 / 2) := by
    rw [← measure_congr (show {ω | 2 * D * A < Y ξ₂ ω - γ} =ᵐ[Pl] Gᶜ from
      hVeq.mono fun ω hω => propext (by
        change _ < Y ξ₂ ω - γ ↔ ¬ V ω ≤ _
        change Y ξ₂ ω - γ = V ω at hω
        rw [hω, not_le]))]
    exact htail
  have hG : ENNReal.ofReal (1 / 2) ≤ Pl G := by
    have he := (measure_add_measure_compl (μ := Pl) ((sup_le hmH hm₂) _ hGm))
    rw [measure_univ] at he
    have hh := add_le_add_right hGt (Pl G)
    rw [he] at hh
    have hone : (1 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    rw [hone] at hh
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 hh
  have hEG : ENNReal.ofReal (c / 2) ≤ Pl (E ∩ G) := by
    rw [(Indep_iff m₁ (mH ⊔ m₂) Pl).1 hind' E G hEm hGm,
      show c / 2 = c * (1 / 2) by ring, ENNReal.ofReal_mul hc.le]
    exact mul_le_mul' hE hG
  have hB : Pl B ≤ ENNReal.ofReal (c / 4) :=
    (removal_tail hR hmoment).trans (ENNReal.ofReal_le_ofReal hsmall)
  have hcover : E ∩ G ≤ᵐ[Pl] S ∪ B := by
    filter_upwards [hY₁, hZeq, hVeq] with ω hy hz hv' he
    by_cases hbad : ω ∈ B
    · exact Or.inr hbad
    · left
      obtain ⟨he, hg⟩ := he
      have hRlow : -A / 2 ≤ R ω := le_of_not_gt hbad
      change γ + (2 * D + 2) * A < Z ω at he
      change V ω ≤ 2 * D * A at hg
      change W ω = Z ω at hz
      change Y ξ₂ ω - γ = V ω at hv'
      change A < Y ξ₁ ω - Y ξ₂ ω
      rw [← hz] at he
      rw [← hv'] at hg
      linarith only [hy, he, hg, hlog, hRlow]
  have hs := hEG.trans ((measure_mono_ae hcover).trans ((measure_union_le S B).trans
    (add_le_add_right hB (Pl S))))
  rw [show (c / 2 : ℝ) = c / 4 + c / 4 by ring,
    ENNReal.ofReal_add (by positivity) (by positivity)] at hs
  have hfinal := (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 hs
  refine hfinal.trans (measure_mono fun ω hω => ?_)
  change A < Y ξ₁ ω - Y ξ₂ ω at hω
  dsimp only [Y] at hω
  change A < smoothedHeight b (flow η d v ξ₁ 0 t (H ω) ω) 0 -
    smoothedHeight b (flow η d v ξ₂ 0 t (H ω) ω) 0
  linarith only [hω]

end KPZ
