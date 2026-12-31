module

public import KPZ.Proofs.Sec06.Covariance.Samples
public import KPZ.Proofs.Sec06.Covariance.Tests
public import KPZ.Statements.Sec10.Defs.Covariance
public import KPZ.Statements.Transform
import KPZ.Proofs.Sec06.Covariance.Units
import KPZ.Proofs.Closed.HeightChange
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Closed.FoundationsFlowTransform
import KPZ.Proofs.Closed.FoundationsStationaryUnits
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Maps.MapNoise
import KPZ.Proofs.Foundations.Maps.SpaceTimeMaps
import KPZ.Proofs.Foundations.MeasurementIntegrals
import KPZ.Proofs.Sec10.MeasurementReduction.StationaryCellVariance
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import KPZ.Proofs.Common.HeightMoments

/-! Reconstruction and eighth-moment estimates for the two future readouts,
Steps 1 and 2 of the proof of Lemma 6.10. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.CovarianceExpansion

open Foundations

/-- The linear combination of logarithms in the two independent futures. -/
@[expose] public noncomputable def logReadoutDifference {Ω : Type} [MeasurableSpace Ω]
    {l : ℝ≥0∞} (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace l → Ω → ℝ)
    (T s : ℝ) (x : Plane) (z : Height × (Ω × Ω)) : ℝ :=
  Real.log (futureTestIntegral η d v ξ T 0 (heatTest l s x) z) -
    Real.log (futureTestIntegral η d v ξ T 1 (heatTest l s x) z)

private theorem subtract_moment {E : Type} [MeasurableSpace E] {ν : Measure E}
    {f g : E → ℝ} {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hf : MemLp f 8 ν) (hg : MemLp g 8 ν)
    (hF : eLpNorm f 8 ν ≤ ENNReal.ofReal M) (hG : eLpNorm g 8 ν ≤ ENNReal.ofReal N) :
    MemLp (fun z => f z - g z) 8 ν ∧
      eLpNorm (fun z => f z - g z) 8 ν ≤ ENNReal.ofReal (M + N) := by
  refine ⟨hf.sub hg, ?_⟩
  rw [ENNReal.ofReal_add hM hN]
  exact (eLpNorm_sub_le (p := 8) (μ := ν) (f := f) (g := g) (by norm_num)).trans
    (add_le_add hF hG)

private theorem copy_measurePreserving {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Height} [IsProbabilityMeasure μ]
    (i : Fin 2) :
    MeasurePreserving (fun z : Height × (Ω × Ω) => (z.1, if i = 0 then z.2.1 else z.2.2))
      (observationInputLaw μ P) (μ.prod P) := by
  by_cases hi : i = 0
  · simp only [hi, ite_true]
    exact (MeasurePreserving.id μ).prod (measurePreserving_fst (μ := P) (ν := P))
  · simp only [hi, ite_false]
    exact (MeasurePreserving.id μ).prod (measurePreserving_snd (μ := P) (ν := P))

private theorem moment_of_heightChange
    {η : Mollifier} {l : ℝ≥0∞} {d v T u₈ C : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height}
    (hξ : IsRegularWhiteNoise l ξ P) (hl : 1 ≤ l) (_hlt : l < ⊤)
    (hμ : IsStationaryLaw η d v l μ) (hT : T ∈ Icc (0 : ℝ) 1) (hw : WeakCoupling η u₈ d v)
    (hu₈ : u₈ ≤ 1) (x : Plane)
    (hc : eLpNorm (fun z : Height × Ω => valueAlong η d v ξ (1 + T) T z.1 x z.2)
      (ENNReal.ofReal 8) (μ.prod P) ≤ ENNReal.ofReal (C * Real.sqrt (referenceCoupling η d v * T))) :
    let V := fun i : Fin 2 => fun z : Height × (Ω × Ω) =>
      valueAlong η d v ξ (1 + T) T z.1 x (if i = 0 then z.2.1 else z.2.2)
    ∀ i, Measurable (V i) ∧ MemLp (V i) 8 (observationInputLaw μ P) ∧
      eLpNorm (V i) 8 (observationInputLaw μ P) ≤ ENNReal.ofReal (max C 1) := by
  intro V i
  let : IsProbabilityMeasure μ := hμ.1
  let G (z : Height × Ω) := valueAlong η d v ξ (1 + T) T z.1 x z.2
  have hm := StationaryProof.measurable_flow (η := η) hw.d_pos hw.v_pos.le
    ((ENNReal.ofReal_le_one.mpr hw.d_le_one).trans hl) hξ hT.1
  have hG : Measurable G :=
    ((KPZ.measurable_smooth_at (1 + T - T) x).comp hm).sub
      ((KPZ.measurable_smooth_at (1 + T) x).comp measurable_fst)
  have hsqrt : Real.sqrt (referenceCoupling η d v * T) ≤ 1 := by
    refine Real.sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩
    rw [one_pow]
    exact (mul_le_mul (hw.coupling_le.trans hu₈) hT.2 hT.1 zero_le_one).trans_eq (one_mul _)
  have he : eLpNorm G 8 (μ.prod P) ≤ ENNReal.ofReal (max C 1) := by
    have hc' : eLpNorm G 8 (μ.prod P) ≤
        ENNReal.ofReal (C * Real.sqrt (referenceCoupling η d v * T)) := by
      simpa only [ENNReal.ofReal_ofNat] using hc
    exact hc'.trans (ENNReal.ofReal_le_ofReal (calc
      _ ≤ max C 1 * Real.sqrt (referenceCoupling η d v * T) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
      _ ≤ _ := mul_le_of_le_one_right (zero_le_one.trans (le_max_right _ _)) hsqrt))
  let pr (z : Height × (Ω × Ω)) := (z.1, if i = 0 then z.2.1 else z.2.2)
  have hpr : MeasurePreserving pr (observationInputLaw μ P) (μ.prod P) := copy_measurePreserving i
  have hrepr : V i = G ∘ pr := rfl
  rw [hrepr]
  have hme : Measurable (G ∘ pr) := hG.comp hpr.measurable
  have hb : eLpNorm (G ∘ pr) 8 (observationInputLaw μ P) ≤ ENNReal.ofReal (max C 1) := by
    rw [eLpNorm_comp_measurePreserving hG.aestronglyMeasurable hpr]
    exact he
  have hi : MemLp (G ∘ pr) 8 (observationInputLaw μ P) :=
    hb.trans_lt ENNReal.ofReal_lt_top
  exact And.intro hme (And.intro hi hb)

/-- In the common smoothing units the covariance is the mean product of two
differences, and each log difference has a uniform eighth moment. -/
public theorem readout_reduction (η : Mollifier) :
    ∃ u₈ B : ℝ, 0 < u₈ ∧ 1 ≤ B ∧
    ∀ {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {ξ : NoiseSpace l → Ω → ℝ} {d v a t : ℝ} {μ : Measure Height},
      IsRegularWhiteNoise l ξ P → 1 ≤ l → l < ⊤ → IsStationaryLaw η d v l μ →
      t ∈ Icc (0 : ℝ) 1 → 1 ≤ a → a ≤ l.toReal →
      WeakCoupling η u₈ d v → WeakCoupling η u₈ (d / a) v →
      let L := l / ENNReal.ofReal a
      let F := fun h : Height => h.comp ⟨fun x => a • x, continuous_const_smul a⟩
      let ζ : NoiseSpace L → Ω → ℝ := mapNoise (spaceTimeUnitChange a) (a⁻¹ ^ 2) ξ
      let T := t / a ^ 2
      let s := 1 / a ^ 2
      let M := observationInputLaw (μ.map F) P
      let Y := futureIncrement η (d / a) v ζ T
      let D := fun z => Y 0 z - Y 1 z
      let Lg := logReadoutDifference η (d / a) v ζ T s
      IsRegularWhiteNoise L ζ P ∧ IsStationaryLaw η (d / a) v L (μ.map F) ∧
      (∀ i, MemLp (Y i) 8 M ∧ eLpNorm (Y i) 8 M ≤ ENNReal.ofReal B) ∧
      (∀ x, MemLp (Lg x) 8 M ∧ eLpNorm (Lg x) 8 M ≤ ENNReal.ofReal B) ∧
      ∀ y : Plane,
        2 * stationaryMeanCovariance η d v μ P ξ t 1 0 y =
          ∫ z, (D z + Lg 0 z) * (D z + Lg (a⁻¹ • y) z) ∂M := by
  obtain ⟨u, C, hu, hHeight⟩ := heightChange η 8 (by norm_num)
  let B₀ := max C 1
  have hB₀ : 1 ≤ B₀ := le_max_right _ _
  refine ⟨min u 1, 4 * B₀, lt_min hu one_pos, by linarith, ?_⟩
  intro l Ω _ P _ ξ d v a t μ hξ hl hlt hμ ht ha haL hw hw' L F ζ T s M Y D Lg
  let : IsProbabilityMeasure μ := hμ.1
  have h₀a := zero_lt_one.trans_le ha
  have h₀l := zero_lt_one.trans_le hl
  have hdl := (ENNReal.ofReal_le_one.mpr hw.d_le_one).trans hl
  have hLt : L < ⊤ := ENNReal.div_lt_top hlt.ne (ENNReal.ofReal_pos.mpr h₀a).ne'
  have hL : 1 ≤ L := by
    have h₁ : ENNReal.ofReal a ≤ l :=
      (ENNReal.ofReal_le_ofReal haL).trans_eq (ENNReal.ofReal_toReal hlt.ne)
    calc
      1 = ENNReal.ofReal a / ENNReal.ofReal a :=
        (ENNReal.div_self (ENNReal.ofReal_pos.mpr h₀a).ne' ENNReal.ofReal_ne_top).symm
      _ ≤ L := ENNReal.div_le_div_right h₁ _
  have hdL := (ENNReal.ofReal_le_one.mpr hw'.d_le_one).trans hL
  have hζ : IsRegularWhiteNoise L ζ P := by
    obtain ⟨hS, hmap⟩ := (spaceTimeMaps l h₀l).2.2 a h₀a
    exact (mapNoise_isWhiteNoise l L _ _ hS (by positivity) hmap Ω P ξ hξ.toIsWhiteNoise).2.1 hξ
  have hμL : IsStationaryLaw η (d / a) v L (μ.map F) :=
    stationaryUnits η d v l hw.d_pos hw.v_pos.le hdl hlt μ hμ a h₀a
  let : IsProbabilityMeasure (μ.map F) := hμL.1
  have hT : T ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 (sq_nonneg _), div_le_one_of_le₀ (ht.2.trans (one_le_pow₀ ha)) (sq_nonneg _)⟩
  have hs : 0 < s := by dsimp [s]; positivity
  have hAdm {q : ℝ} {t : ℝ≥0∞} (hq : q ∈ Icc (0 : ℝ) 1) :
      IsAdmissibleTime t (1 + q - q) ∧ IsAdmissibleTime t (1 + q) := by
    rw [add_sub_cancel_right]
    exact ⟨⟨le_rfl, Or.inl (by norm_num)⟩, ⟨by linarith [hq.1], Or.inl (by linarith [hq.2])⟩⟩
  have hV (x : Plane) := moment_of_heightChange hξ hl hlt hμ ht hw (min_le_right _ _) x
    (hHeight d v {hw with coupling_le := hw.coupling_le.trans (min_le_left _ _)}
      l hl hlt μ hμ Ω P ξ hξ (1 + t) t ht.1 ht.2 (hAdm ht).1 (hAdm ht).2 x t ⟨ht.1, le_rfl⟩)
  have hY₀ := moment_of_heightChange hζ hL hLt hμL hT hw' (min_le_right _ _) 0
    (hHeight (d / a) v {hw' with coupling_le := hw'.coupling_le.trans (min_le_left _ _)}
      L hL hLt (μ.map F) hμL Ω P ζ hζ (1 + T) T hT.1 hT.2 (hAdm hT).1 (hAdm hT).2 0 T ⟨hT.1, le_rfl⟩)
  have hY i : Measurable (Y i) ∧ MemLp (Y i) 8 M ∧ eLpNorm (Y i) 8 M ≤ ENNReal.ofReal B₀ := by
    have he (z : Height × (Ω × Ω)) : Y i z =
        valueAlong η (d / a) v ζ (1 + T) T z.1 0 (if i = 0 then z.2.1 else z.2.2) := by
      simp only [Y, futureIncrement, valueAlong, add_sub_cancel_right]
    rw [funext he]
    exact hY₀ i
  have hD := subtract_moment (zero_le_one.trans hB₀) (zero_le_one.trans hB₀)
    (hY 0).2.1 (hY 1).2.1 (hY 0).2.2 (hY 1).2.2
  let Q : Height × (Ω × Ω) → Height × (Ω × Ω) := Prod.map F id
  have hF : Measurable F := (ContinuousMap.continuous_precomp _).measurable
  have hQ : MeasurePreserving Q (observationInputLaw μ P) M :=
    (show MeasurePreserving F μ (μ.map F) from ⟨hF, rfl⟩).prod (MeasurePreserving.id _)
  let U (i : Fin 2) (z : Height × (Ω × Ω)) :=
    flow η (d / a) v ζ 0 T z.1 (if i = 0 then z.2.1 else z.2.2)
  let V (i : Fin 2) (z : Height × (Ω × Ω)) :=
    flow η d v ξ 0 t z.1 (if i = 0 then z.2.1 else z.2.2)
  let W (b : ℝ) (x : Plane) (z : Height × (Ω × Ω)) :=
    smoothedHeight b (U 0 z) x - smoothedHeight b (U 1 z) x
  let W₀ (x : Plane) (z : Height × (Ω × Ω)) :=
    smoothedHeight 1 (V 0 z) x - smoothedHeight 1 (V 1 z) x
  let ψ : Height × Ω → Height := fun q => flow η (d / a) v ζ 0 T q.1 q.2
  have hψ : Measurable ψ := StationaryProof.measurable_flow (η := η) hw'.d_pos hw'.v_pos.le hdL hζ hT.1
  have hU (i : Fin 2) : Measurable (U i) := by
    change Measurable (ψ ∘ (fun z : Height × (Ω × Ω) => (z.1, if i = 0 then z.2.1 else z.2.2)))
    exact hψ.comp (copy_measurePreserving (P := P) (μ := μ.map F) i).measurable
  have hWm (b : ℝ) (x : Plane) : Measurable (W b x) := by
    change Measurable (((fun h : Height => smoothedHeight b h x) ∘ U 0) -
      ((fun h : Height => smoothedHeight b h x) ∘ U 1))
    exact ((KPZ.measurable_smooth_at b x).comp (hU 0)).sub ((KPZ.measurable_smooth_at b x).comp
      (hU 1))
  have hsnd := measurePreserving_snd (μ := μ) (ν := P.prod P)
  have hfst := measurePreserving_fst (μ := μ) (ν := P.prod P)
  have hcopy₀ := (measurePreserving_fst (μ := P) (ν := P)).comp hsnd
  have hcopy₁ := (measurePreserving_snd (μ := P) (ν := P)).comp hsnd
  have hHP : ∀ᵐ z ∂observationInputLaw μ P, IsPeriodic l z.1 :=
    hfst.quasiMeasurePreserving.ae (hμ.2.1.mono fun _ h => h.1)
  have hTfr := (flowTransform η d v l hw.d_pos hw.v_pos.le hdl hlt Ω P ξ hξ 0 t ht.1).2.2 a h₀a
  have hQf : ∀ᵐ z ∂observationInputLaw μ P, ∀ i, U i (Q z) = F (V i z) := by
    filter_upwards [hHP, hcopy₀.quasiMeasurePreserving.ae hTfr,
      hcopy₁.quasiMeasurePreserving.ae hTfr] with z hp hz₀ hz₁
    intro i
    by_cases hi : i = 0
    · dsimp only [U, V, Q, Prod.map_fst, Prod.map_snd, id_eq]
      rw [ite_eq_left hi]
      simpa only [zero_div, Function.comp_apply] using hz₀ z.1 hp
    · dsimp only [U, V, Q, Prod.map_fst, Prod.map_snd, id_eq]
      rw [ite_eq_right hi]
      simpa only [zero_div, Function.comp_apply] using hz₁ z.1 hp
  have hQw (x : Plane) : W s x ∘ Q =ᵐ[observationInputLaw μ P] W₀ (a • x) := by
    filter_upwards [hQf] with z hz
    change smoothedHeight s (U 0 (Q z)) x - smoothedHeight s (U 1 (Q z)) x =
      smoothedHeight 1 (V 0 z) (a • x) - smoothedHeight 1 (V 1 z) (a • x)
    rw [hz 0, hz 1]
    exact congrArg₂ (· - ·) (smooth_rescale h₀a one_pos (V 0 z) x).symm
      (smooth_rescale h₀a one_pos (V 1 z) x).symm
  have hW₀ (x : Plane) :
      MemLp (W₀ x) 8 (observationInputLaw μ P) ∧
        eLpNorm (W₀ x) 8 (observationInputLaw μ P) ≤ ENNReal.ofReal (B₀ + B₀) := by
    have he (z : Height × (Ω × Ω)) : W₀ x z =
        valueAlong η d v ξ (1 + t) t z.1 x z.2.1 -
          valueAlong η d v ξ (1 + t) t z.1 x z.2.2 := by
      dsimp [W₀, V, valueAlong]
      ring_nf
    rw [funext he]
    exact subtract_moment (zero_le_one.trans hB₀) (zero_le_one.trans hB₀)
      (hV x 0).2.1 (hV x 1).2.1 (hV x 0).2.2 (hV x 1).2.2
  have hW (x : Plane) : MemLp (W s x) 8 M ∧ eLpNorm (W s x) 8 M ≤ ENNReal.ofReal (B₀ + B₀) := by
    have hb := (hW₀ (a • x)).2
    rw [← eLpNorm_congr_ae (hQw x), eLpNorm_comp_measurePreserving
      (hWm s x).aestronglyMeasurable hQ] at hb
    exact ⟨hb.trans_lt ENNReal.ofReal_lt_top, hb⟩
  have hUL : ∀ᵐ z ∂M, ∀ i, IsPeriodic L (U i z) := by
    have hinit := (measurePreserving_fst (μ := μ.map F) (ν := P.prod P)).quasiMeasurePreserving.ae
      (hμL.2.1.mono fun _ h => h.1)
    have hper := (flowBasic η (d / a) v L hw'.d_pos hw'.v_pos.le hdL hLt Ω P ζ hζ 0 T hT.1).2.2.1
    have hcopy := measurePreserving_snd (μ := μ.map F) (ν := P.prod P)
    filter_upwards [hinit,
      ((measurePreserving_fst (μ := P) (ν := P)).comp hcopy).quasiMeasurePreserving.ae hper,
      ((measurePreserving_snd (μ := P) (ν := P)).comp hcopy).quasiMeasurePreserving.ae hper]
      with z hh hz₀ hz₁
    intro i
    fin_cases i
    · exact (hz₀ z.1 hh).1
    · exact (hz₁ z.1 hh).1
  have hLog (x : Plane) : Lg x =ᵐ[M] fun z => W s x z - D z := by
    filter_upwards [hUL] with z hz
    have he₀ := smoothedHeight_eq_log_heatTest (zero_lt_one.trans_le hL) hLt hs x (U 0 z) (hz 0)
    have he₁ := smoothedHeight_eq_log_heatTest (zero_lt_one.trans_le hL) hLt hs x (U 1 z) (hz 1)
    change Lg x z = _
    dsimp only [W]
    rw [he₀, he₁]
    simp [Lg, logReadoutDifference, futureTestIntegral, D, Y, futureIncrement, U,
      observationMaximiser]
    ring
  refine ⟨hζ, hμL, fun i => ⟨(hY i).2.1, (hY i).2.2.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩,
    ?_, ?_⟩
  · intro x
    have hm := subtract_moment (by positivity : 0 ≤ B₀ + B₀) (by positivity : 0 ≤ B₀ + B₀)
      (hW x).1 hD.1 (hW x).2 hD.2
    rw [memLp_congr_ae (hLog x), eLpNorm_congr_ae (hLog x)]
    exact ⟨hm.1, hm.2.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩
  · intro y
    have hy : a • (a⁻¹ • y) = y := by rw [smul_smul, mul_inv_cancel₀ h₀a.ne', one_smul]
    have hcov := ((stationaryMeasurementIntegrals η Ω P l ξ hξ hl hlt d ⟨hw.d_pos, hw.d_le_one⟩
      v hw.v_pos μ hμ).2.1 1 1 one_pos zero_le_one).2.2.2 t ht y |>.2
    change 2 * stationaryMeanCovariance η d v μ P ξ t 1 0 y =
      ∫ z, W₀ 0 z * W₀ y z ∂observationInputLaw μ P at hcov
    rw [hcov]
    calc
      _ = ∫ z, W s 0 (Q z) * W s (a⁻¹ • y) (Q z) ∂observationInputLaw μ P := by
        apply integral_congr_ae
        filter_upwards [hQw 0, hQw (a⁻¹ • y)] with z hz₀ hz₁
        exact congrArg₂ (· * ·) (by simpa only [Function.comp_apply, smul_zero] using hz₀.symm)
          (by simpa only [Function.comp_apply, hy] using hz₁.symm)
      _ = ∫ z, W s 0 z * W s (a⁻¹ • y) z ∂M := by
        let G (z : Height × (Ω × Ω)) := W s 0 z * W s (a⁻¹ • y) z
        have hG : AEStronglyMeasurable G ((observationInputLaw μ P).map Q) := by
          rw [hQ.map_eq]
          exact ((hWm s 0).mul (hWm s (a⁻¹ • y))).aestronglyMeasurable
        have he := integral_map hQ.measurable.aemeasurable hG
        rw [hQ.map_eq] at he
        exact he.symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hLog 0, hLog (a⁻¹ • y)] with z hz₀ hz₁
        rw [hz₀, hz₁]
        ring

end KPZ.CovarianceExpansion
