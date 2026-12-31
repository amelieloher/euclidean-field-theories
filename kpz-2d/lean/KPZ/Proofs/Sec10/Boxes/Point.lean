module

public import KPZ.Statements.Sec10.Boxes
import KPZ.Proofs.Sec10.Boxes.Confinement
import KPZ.Proofs.Sec10.Boxes.Moments
import KPZ.Proofs.Sec10.Comparison
import KPZ.Proofs.Closed.MeanAndHighValues
import KPZ.Proofs.Closed.ConcavityTailsPartHeight
import KPZ.Proofs.Closed.SampledPathTails
import KPZ.Proofs.Foundations.CellCoupling
import KPZ.Proofs.Foundations.Law.Invariance
import KPZ.Proofs.Foundations.Law.TwoEndedLaw
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Sanity

/-! The origin estimate of Lemma 10.2. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace KPZ.Boxes

private theorem abs_le_of_real_events {W : Type} [MeasurableSpace W] {Q : Measure W}
    [IsProbabilityMeasure Q] {F : W → ℝ} (hF : Measurable F) {m R : ℝ} {Bad₁ Bad₂ Bad₃ : Set W}
    (hbad₁ : Q.real Bad₁ ≤ 1 / 8) (hbad₂ : Q.real Bad₂ ≤ 1 / 8)
    (hbad₃ : Q.real Bad₃ ≤ 1 / 8)
    (hgood : ∀ᵐ ω ∂Q, ω ∉ Bad₁ → ω ∉ Bad₂ → ω ∉ Bad₃ → F ω ∈ Icc (m - R) (m + R)) :
    1 / 2 ≤ Q.real {ω | F ω ∈ Icc (m - R) (m + R)} := by
  let G := {ω | F ω ∈ Icc (m - R) (m + R)}
  have hmG : MeasurableSet G := hF measurableSet_Icc
  have hsub : ∀ᵐ ω ∂Q, ω ∈ Gᶜ → ω ∈ (Bad₁ ∪ Bad₂) ∪ Bad₃ := by
    filter_upwards [hgood] with ω hω hG
    by_contra hn
    simp only [mem_union, not_or] at hn
    exact hG (hω hn.1.1 hn.1.2 hn.2)
  have hc : Q.real Gᶜ ≤ 1 / 8 + 1 / 8 + 1 / 8 :=
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans
      ((measureReal_union_le _ _).trans (add_le_add
        ((measureReal_union_le _ _).trans (add_le_add hbad₁ hbad₂)) hbad₃))
  have hs : Q.real G + Q.real Gᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hmG.compl (μ := Q), union_compl_self]
    simp [Measure.real]
  change 1 / 2 ≤ Q.real G
  linarith only [hc, hs]

private theorem mean_close_of_event {W : Type} [MeasurableSpace W] {Q : Measure W}
    [IsProbabilityMeasure Q] {G : W → ℝ} (hG : Measurable G) {m b R : ℝ} (hb : 0 < b)
    (hwide : 1 / 2 ≤ Q.real {ω | G ω ∈ Icc (m - R) (m + R)})
    (hcenter : eLpNorm (fun ω => G ω - ∫ ω', G ω' ∂Q) 1 Q ≤ ENNReal.ofReal b) :
    |(∫ ω, G ω ∂Q) - m| ≤ R + 4 * b := by
  let g := ∫ ω, G ω ∂Q
  have ht := prob_ge_of_norm_one (hG.sub measurable_const) (by positivity : 0 < 4 * b) hb.le hcenter
  rw [show b / (4 * b) = 1 / 4 by field_simp] at ht
  by_contra! hlarge
  have hsub : {ω | G ω ∈ Icc (m - R) (m + R)} ⊆ {ω | 4 * b ≤ |G ω - g|} := by
    intro ω hω
    have ha : |G ω - m| ≤ R := abs_le.mpr ⟨by linarith only [hω.1], by linarith only [hω.2]⟩
    have h := abs_sub_le g (G ω) m
    rw [abs_sub_comm g (G ω)] at h
    change 4 * b ≤ |G ω - g|
    linarith only [ha, h, hlarge]
  have h := (hwide.trans (measureReal_mono hsub)).trans ht
  norm_num at h

/-- The uniform large-period point estimate, with the period threshold preceding the moment. -/
public theorem point_norm (η : Mollifier) (Cw : ℝ) (hCw : 1 ≤ Cw) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ p : ℝ, 1 ≤ p → ∃ D : ℝ, 0 < D ∧
    ∀ (l : ℝ≥0∞), 8 ≤ l → l < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ (Ωl : Type) [MeasurableSpace Ωl] (Pl : Measure Ωl) [IsProbabilityMeasure Pl]
      (ξl : NoiseSpace l → Ωl → ℝ), IsRegularWhiteNoise l ξl Pl →
    ∀ (d v : ℝ), TwoSidedWindow Cw d v →
    ∀ (s t : ℝ), 2 ≤ t → K * growthRadius η d v P ξ t ≤ l.toReal →
    ∀ x y : Plane,
      eLpNorm (fun ω => twoEndedHeight η d v ξl s (s+t) x y ω - velocity η d v P ξ * t)
        (ENNReal.ofReal p) Pl ≤ ENNReal.ofReal (D * twoEndedGrowthSize η d v P ξ t) := by
  obtain ⟨C, c, hC, hc, hconc⟩ := concavityTails_partHeight
  obtain ⟨C₀, c₀, hC₀, hc₀, htail⟩ := sampledPathTails
  obtain ⟨D₀, _, hD₀, hmean⟩ := meanAndHighValues η Cw hCw
  obtain ⟨L, hL, hsmall⟩ := cutoff_exists (C := C₀) hc₀ (by norm_num : (0 : ℝ) < 1 / 8)
  let M (p : ℝ) := p / c * C ^ (1 / p)
  have hM {p : ℝ} (hp : 0 < p) : 0 < M p := by
    dsimp [M]
    positivity
  let B := M 1 + D₀ + 2
  let R := 8 * B + 1
  let E := 2 * C * (1 + 2 * R)
  have hB : 0 < B := by dsimp [B]; linarith only [hM zero_lt_one, hD₀]
  have hR : 0 < R := by dsimp [R]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  refine ⟨4 * L, by linarith, fun p hp => ?_⟩
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine ⟨(M p + 4 * M 1) * E + R, by positivity, ?_⟩
  intro l hl hlt Ω _ P _ ξ hξ Ωl _ Pl _ ξl hξl d v hw s t ht hperiod x y
  have ht0 : (0 : ℝ) + 2 ≤ t := by simpa using ht
  have hd := hw.d_pos
  have hv := hw.v_pos
  have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_ofReal hw.d_le_one).trans
    (by simpa only [ENNReal.ofReal_one] using (show (1 : ℝ≥0∞) ≤ l from (by norm_num : (1 : ℝ≥0∞) ≤ 8).trans hl))
  obtain ⟨W, mW, Q, ζl, ζ, hQ, hζl, hζ, hcouple⟩ :=
    Foundations.cellCoupling η l (lt_of_lt_of_le (by norm_num) hl) hlt
  let : MeasurableSpace W := mW
  let : IsProbabilityMeasure Q := hQ
  have hP (u : ℝ) (hu : 2 ≤ u) :=
    Foundations.twoEndedConvex η d v ⊤ hd hv.le le_top Ω P ξ hξ.toIsWhiteNoise 0 u (by simpa using hu)
  have hZ (u : ℝ) (hu : 2 ≤ u) :=
    Foundations.twoEndedConvex η d v ⊤ hd hv.le le_top W Q ζ hζ.toIsWhiteNoise 0 u (by simpa using hu)
  have hmap (u : ℝ) (hu : 2 ≤ u) :
      P.map (twoEndedHeight η d v ξ 0 u 0 0) = Q.map (twoEndedHeight η d v ζ 0 u 0 0) :=
    eval_law ((hP u hu).2.1 0 0) ((hZ u hu).2.1 0 0)
      (Foundations.twoEndedLaw η d v ⊤ hd hv.le le_top Ω P ξ hξ.toIsWhiteNoise W Q ζ
        hζ.toIsWhiteNoise 1 (fun _ => 0) (fun _ => u) (fun _ => 0) (fun _ => 0)
        (fun _ => by simpa using hu))
  have hA : twoEndedGrowthSize η d v P ξ t = twoEndedGrowthSize η d v Q ζ t := by
    unfold twoEndedGrowthSize
    simpa only [variance_map measurable_id.aemeasurable ((hP t ht).2.1 0 0).aemeasurable,
      variance_map measurable_id.aemeasurable ((hZ t ht).2.1 0 0).aemeasurable, Function.id_comp]
      using congrArg (fun N => 1 + Real.sqrt (variance id N)) (hmap t ht)
  have hvel : velocity η d v P ξ = velocity η d v Q ζ := by
    unfold velocity limUnder
    apply congrArg lim
    apply Filter.map_congr
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with u hu
    have h₁ := integral_map (μ := P) ((hP u hu).2.1 0 0).aemeasurable (f := id) measurable_id.aestronglyMeasurable
    have h₂ := integral_map (μ := Q) ((hZ u hu).2.1 0 0).aemeasurable (f := id) measurable_id.aestronglyMeasurable
    rw [hmap u hu] at h₁
    simpa only [meanHeight, id_eq] using congrArg (fun a : ℝ => a / u) (h₁.symm.trans h₂)
  rw [hA, hvel]
  let A := twoEndedGrowthSize η d v Q ζ t
  let Al := twoEndedGrowthSize η d v Q ζl t
  let m := velocity η d v Q ζ * t
  let F := twoEndedHeight η d v ζ 0 t 0 0
  let G := twoEndedHeight η d v ζl 0 t 0 0
  let U := twoEndedHeight η d v ξl s (s + t) x y
  have hA1 : 1 ≤ A := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hAl1 : 1 ≤ Al := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hA0 : 0 < A := zero_lt_one.trans_le hA1
  have hAl0 : 0 < Al := zero_lt_one.trans_le hAl1
  have hF : Measurable F := (hZ t ht).2.1 0 0
  have hGdata := Foundations.twoEndedConvex η d v l hd hv.le hdl W Q ζl hζl.toIsWhiteNoise 0 t ht0
  have hG : Measurable G := hGdata.2.1 0 0
  have hnormF : eLpNorm (fun ω => F ω - m) 1 Q ≤ ENNReal.ofReal ((M 1 + D₀) * A) := by
    have hcenter := norm_of_exp (f := fun ω => F ω - ∫ ω', F ω' ∂Q) (hF.sub measurable_const)
      hc hA0 hC zero_lt_one (by
        simpa only [sub_zero] using (hconc η d v ⊤ hd hv le_top W Q ζ hζ 0 t ht0 0 0).2.1)
    rw [ENNReal.ofReal_one] at hcenter
    have hshift := norm_add_const (Q := Q) (f := fun ω => F ω - ∫ ω', F ω' ∂Q) le_rfl
      ((∫ ω, F ω ∂Q) - m)
    rw [ENNReal.ofReal_one] at hshift
    simp only [sub_add_sub_cancel] at hshift
    have hdef : |(∫ ω, F ω ∂Q) - m| ≤ D₀ * A := by
      simpa only [deficit, meanHeight, abs_sub_comm] using (hmean W Q ζ hζ d v hw t ht).1
    refine hshift.trans ((add_le_add hcenter (ENNReal.ofReal_le_ofReal hdef)).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  let I := Icc 1 (t - 1)
  have hI : IsActiveSet I := by
    classical
    refine ⟨{I}, ?_, by simp⟩
    intro S hS
    rw [Finset.mem_singleton.mp hS]
    exact ⟨ordConnected_Icc, isCompact_Icc.isBounded⟩
  let ν := Measure.dirac ((0 : Plane), (0 : Plane))
  have hcompare := (periodicMassComparison η 1 le_rfl l hlt W Q ζl hζl W Q ζ hζ d v hd hv.le hdl
    0 t (by linarith) I hI ν inferInstance).2.2.2.2.2.2 m
  have hlog {a : ℝ} : Real.log (ENNReal.ofReal (Real.exp a)).toReal = a := by
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  have hlF : (fun ω => max (Real.log (mass η d v ζ I 0 t (Kernel.const W ν) ω).toReal - m) 0)
      =ᵐ[Q] (fun ω => max (F ω - m) 0) := by
    filter_upwards [(hZ t ht).1] with ω hω
    have hh := hω 0 0
    rw [show mass η d v ζ I 0 t (Kernel.const W ν) ω = twoEndedMass η d v ζ 0 t 0 0 ω from by
      simp only [twoEndedMass, zero_add, I, ν]]
    rw [hh, hlog]
  have hlG : (fun ω => max (Real.log (mass η d v ζl I 0 t (Kernel.const W ν) ω).toReal - m) 0)
      =ᵐ[Q] (fun ω => max (G ω - m) 0) := by
    filter_upwards [hGdata.1] with ω hω
    have hh := hω 0 0
    rw [show mass η d v ζl I 0 t (Kernel.const W ν) ω = twoEndedMass η d v ζl 0 t 0 0 ω from by
      simp only [twoEndedMass, zero_add, I, ν]]
    rw [hh, hlog]
  rw [eLpNorm_congr_ae hlF, eLpNorm_congr_ae hlG, ENNReal.ofReal_one] at hcompare
  have hposF : eLpNorm (fun ω => max (F ω - m) 0) 1 Q ≤ ENNReal.ofReal ((M 1 + D₀) * A) :=
    (eLpNorm_mono ((hF.sub measurable_const).max (measurable_const (a := (0 : ℝ)))).aestronglyMeasurable
      (fun ω => by
        change ‖max (F ω - m) 0‖ ≤ ‖F ω - m‖
        rw [Real.norm_of_nonneg (le_max_right ..), Real.norm_eq_abs]
        exact max_le (le_abs_self _) (abs_nonneg _))).trans hnormF
  have hposG : eLpNorm (fun ω => max (G ω - m) 0) 1 Q ≤ ENNReal.ofReal (B * A) := by
    refine hcompare.2.2.trans ((add_le_add hposF le_rfl).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    dsimp [B]
    nlinarith only [hA1]
  have hnormF' : eLpNorm (fun ω => F ω - m) 1 Q ≤ ENNReal.ofReal (B * A) := by
    refine hnormF.trans (ENNReal.ofReal_le_ofReal ?_)
    dsimp [B]
    nlinarith only [hA0]
  have hkr : L * growthRadius η d v Q ζ t ≤ l.toReal / 4 := by
    rw [growthRadius, hA] at hperiod
    unfold growthRadius
    linarith only [hperiod]
  have hpath := (htail η d v ⊤ hd hv le_top W Q ζ hζ 0 t ht0 0 0).2 L (by linarith)
  simp only [zero_add, sub_zero, sub_self, smul_zero, neg_mul] at hpath
  obtain ⟨Bad, _, hbad, hgood⟩ := coupled_lower η Q ζl ζ hζl hζ hd hv.le hdl ht hkr hpath
    (by positivity) (fun J hJ => hcouple d v hd hv.le hdl 0 t (by linarith) J hJ 0 0)
  have hlarge : 0 < 8 * B * A := by positivity
  have hbad₁ := prob_ge_of_norm_one (hF.sub measurable_const) hlarge (by positivity) hnormF'
  have hbad₂ := prob_ge_of_norm_one ((hG.sub measurable_const).max measurable_const)
    hlarge (by positivity) hposG
  rw [show B * A / (8 * B * A) = 1 / 8 by field_simp] at hbad₁ hbad₂
  have hlog2 : Real.log 2 ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith only [hh]
  have hwide : 1 / 2 ≤ Q.real {ω | G ω ∈ Icc (m - R * A) (m + R * A)} := by
    apply abs_le_of_real_events hG hbad₁ hbad₂ (hbad.trans hsmall)
    filter_upwards [hgood] with ω hω h₁ h₂ h₃
    have h₁' : |F ω - m| < 8 * B * A := lt_of_not_ge h₁
    have h₂' : max (G ω - m) 0 < 8 * B * A := by
      have hu : |max (G ω - m) 0| < 8 * B * A := lt_of_not_ge h₂
      rwa [abs_of_nonneg (le_max_right ..)] at hu
    have hr : R * A = 8 * B * A + A := by dsimp [R]; ring
    exact ⟨by linarith only [hω h₃, (abs_lt.mp h₁').1, hr, hlog2, hA1],
      by linarith only [(le_max_left (G ω - m) 0).trans h₂'.le, hr, hA0]⟩
  have hGtail := hconc η d v l hd hv hdl W Q ζl hζl 0 t ht0 0 0
  have hscale : Al ≤ E * A := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hGtail.2.2.2 (m - R * A) (m + R * A))
    rw [ENNReal.toReal_ofReal (by
      simp only [sub_zero]
      have he : m + R * A - (m - R * A) = 2 * R * A := by ring
      rw [he]
      positivity)] at h
    simp only [sub_zero] at h
    change Q.real {ω | G ω ∈ Icc (m - R * A) (m + R * A)} ≤ _ at h
    have hh := (le_div_iff₀ hAl0).mp (hwide.trans h)
    dsimp [E]
    nlinarith only [hh, mul_nonneg hC.le (sub_nonneg.mpr hA1)]
  have hnormG (q : ℝ) (hq : 0 < q) :
      eLpNorm (fun ω => G ω - ∫ ω', G ω' ∂Q) (ENNReal.ofReal q) Q ≤
        ENNReal.ofReal (M q * Al) :=
    norm_of_exp (f := fun ω => G ω - ∫ ω', G ω' ∂Q) (hG.sub measurable_const) hc hAl0 hC hq (by simpa only [sub_zero] using hGtail.2.1)
  have hcenter : |(∫ ω, G ω ∂Q) - m| ≤ R * A + 4 * (M 1 * Al) :=
    mean_close_of_event hG (mul_pos (hM zero_lt_one) hAl0) hwide
      (by simpa only [ENNReal.ofReal_one] using hnormG 1 zero_lt_one)
  have hboundG : eLpNorm (fun ω => G ω - m) (ENNReal.ofReal p) Q ≤
      ENNReal.ofReal (((M p + 4 * M 1) * E + R) * A) := by
    have hshift := norm_add_const (Q := Q) (f := fun ω => G ω - ∫ ω', G ω' ∂Q) hp
      ((∫ ω, G ω ∂Q) - m)
    simp only [sub_add_sub_cancel] at hshift
    refine hshift.trans ((add_le_add (hnormG p hp0) (ENNReal.ofReal_le_ofReal hcenter)).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have he := mul_le_mul_of_nonneg_left hscale (by positivity : 0 ≤ M p + 4 * M 1)
    linarith only [he]
  have hT : 0 < t := by linarith
  let a := t⁻¹ • (y - x)
  have ha : t • a = y - x := by unfold a; rw [smul_smul, mul_inv_cancel₀ hT.ne', one_smul]
  have hU : Measurable U := (Foundations.twoEndedConvex η d v l hd hv.le hdl Ωl Pl ξl
    hξl.toIsWhiteNoise s (s + t) (by linarith)).2.1 x y
  have hU₀ := (Foundations.twoEndedConvex η d v l hd hv.le hdl Ωl Pl ξl hξl.toIsWhiteNoise
    0 t ht0).2.1 0 0
  have hinv := (Foundations.twoEndedInvariance η d v l hd hv.le hdl Ωl Pl ξl hξl.toIsWhiteNoise
    x a s 1 (fun _ => 0) (fun _ => t) (fun _ => 0) (fun _ => 0) (fun _ => ht0)).1
  have hm := (eval_law hU hU₀ (by
    simpa only [zero_add, add_zero, zero_smul, ha, add_sub_cancel, add_comm t s] using hinv)).trans
    (eval_law hU₀ hG (Foundations.twoEndedLaw η d v l hd hv.le hdl Ωl Pl ξl hξl.toIsWhiteNoise
      W Q ζl hζl.toIsWhiteNoise 1 (fun _ => 0) (fun _ => t) (fun _ => 0) (fun _ => 0) (fun _ => ht0)))
  let f := fun a : ℝ => a - m
  have hf : Measurable f := measurable_id.sub measurable_const
  have he {V : Type} [MeasurableSpace V] {N : Measure V} {H : V → ℝ} (hH : Measurable H) :
      eLpNorm (fun ω => H ω - m) (ENNReal.ofReal p) N = eLpNorm f (ENNReal.ofReal p) (N.map H) :=
    eLpNorm_comp_measurePreserving hf.aestronglyMeasurable ⟨hH, rfl⟩
  change eLpNorm (fun ω => U ω - m) _ _ ≤ ENNReal.ofReal (_ * A)
  rw [he hU, hm, ← he hG]
  exact hboundG

end KPZ.Boxes
