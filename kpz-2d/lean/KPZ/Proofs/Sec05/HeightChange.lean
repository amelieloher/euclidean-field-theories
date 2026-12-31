module

public import KPZ.Statements.Sec05.Energy
public import KPZ.Statements.Foundations.Stationary
public import KPZ.Statements.Foundations.Value
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Foundations.Flow.Tools.HeightLaw
import KPZ.Proofs.Sec08.MomentKernels.Potential
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-!
# Change of the height

Corollary 5.11. The pointwise-in-time formulation
uses the even value moments and the stationary energy bound.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace KPZ

open Foundations

private noncomputable def translateHeight (x : Plane) (h : Height) : Height :=
  h.comp ⟨AffineIsometryEquiv.vaddConst ℝ x, (AffineIsometryEquiv.vaddConst ℝ x).continuous⟩

private theorem translateHeight_apply (x : Plane) (h : Height) (y : Plane) :
    translateHeight x h y = h (y + x) := rfl

private theorem smoothed_translate (s : ℝ) (h : Height) (x : Plane) :
    smoothedHeight s (translateHeight x h) 0 = smoothedHeight s h x := by
  unfold smoothedHeight
  congr 1
  rw [← integral_add_right_eq_self (fun y => heatKernel s (x - y) * Real.exp (h y)) x]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    dsimp only
    rw [translateHeight_apply, show x - (y + x) = 0 - y by abel]

private theorem maximiser_translate (s : ℝ) (h : Height) (x : Plane) :
    (maximiser s (translateHeight x h) 0).map (fun y => y + x) = maximiser s h x := by
  let f (y : Plane) := ENNReal.ofReal
    (heatKernel s (x - y) * Real.exp (h y - smoothedHeight s h x))
  have hadd : Measurable (fun y : Plane => y + x) := measurable_id.add_const x
  have he : maximiser s (translateHeight x h) 0 = volume.withDensity (fun y => f (y + x)) := by
    unfold maximiser
    congr 1
    funext y
    rw [smoothed_translate, translateHeight_apply]
    dsimp only [f]
    rw [show x - (y + x) = 0 - y by abel]
  ext A hA
  rw [he, Measure.map_apply hadd hA, withDensity_apply _ (hadd hA), maximiser,
    withDensity_apply _ hA, ← lintegral_indicator (hadd hA), ← lintegral_indicator hA]
  change (∫⁻ y : Plane, ((fun z => z + x) ⁻¹' A).indicator (f ∘ fun z => z + x) y) =
    ∫⁻ y, A.indicator f y
  have hcomp (y : Plane) :
      ((fun z => z + x) ⁻¹' A).indicator (f ∘ fun z => z + x) y =
        A.indicator f (y + x) := by
    by_cases hy : y + x ∈ A <;> simp [hy, Set.indicator]
  simp_rw [hcomp]
  exact lintegral_add_right_eq_self (μ := volume) _ x

private noncomputable def heightEnergy (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞)
    (s : ℝ) (x : Plane) (h : Height) : ℝ :=
  pairing η d v l (maximiser s h x) (maximiser s h x)

private theorem heightEnergy_translate {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hl : 0 < l) (s : ℝ) (x : Plane) (h : Height) :
    heightEnergy η d v l s 0 (translateHeight x h) = heightEnergy η d v l s x h := by
  let m := maximiser s (translateHeight x h) 0
  let w := torusPotential η d v l
  have hw : Continuous w := moments_continuous_periodized_pairPotential η hd hl
  have hadd : Measurable (fun y : Plane => y + x) := measurable_id.add_const x
  have hinner (y : Plane) :
      (∫ z, w (y - z) ∂m.map (fun z => z + x)) = ∫ z, w ((y - x) - z) ∂m := by
    have hc : Continuous (fun z : Plane => w (y - z)) :=
      hw.comp (continuous_const.sub continuous_id)
    rw [integral_map hadd.aemeasurable hc.aestronglyMeasurable]
    apply integral_congr_ae
    exact ae_of_all _ fun z => congrArg w (by abel)
  let _ : SigmaFinite m := by dsimp only [m, maximiser]; infer_instance
  have hmeas : Measurable (fun y : Plane => ∫ z, w ((y - x) - z) ∂m) := by
    have hc : Continuous (fun p : Plane × Plane => w ((p.1 - x) - p.2)) :=
      hw.comp ((continuous_fst.sub continuous_const).sub continuous_snd)
    exact hc.stronglyMeasurable.integral_prod_right'.measurable
  change (∫ y, ∫ z, w (y - z) ∂m ∂m) = _
  unfold heightEnergy pairing
  rw [← maximiser_translate s h x]
  let m' := m.map (fun y => y + x)
  change (∫ y, ∫ z, w (y - z) ∂m ∂m) = ∫ y, ∫ z, w (y - z) ∂m' ∂m'
  simp_rw [show ∀ y, (∫ z, w (y - z) ∂m') = _ from hinner]
  rw [integral_map hadd.aemeasurable hmeas.aestronglyMeasurable]
  simp only [add_sub_cancel_right]

private theorem heightEnergy_add_const {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    (η : Mollifier) (d v : ℝ) {s : ℝ} (hs : 0 < s) (x : Plane) (h : Height)
    (hh : IsPeriodic l h) (c : ℝ) :
    heightEnergy η d v l s x (h + ContinuousMap.const Plane c) = heightEnergy η d v l s x h := by
  obtain ⟨B, hB⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := h) hh
  have hp := HeightHeat.average_pos hs h.continuous.measurable
    (fun z => (le_abs_self (h z)).trans (hB z)) x
  have hf : smoothedHeight s (h + ContinuousMap.const Plane c : Height) x =
      smoothedHeight s h x + c := by
    simp only [smoothedHeight, ContinuousMap.add_apply, ContinuousMap.const_apply, Real.exp_add,
      ← mul_assoc, integral_mul_const, Real.log_mul hp.ne' (Real.exp_ne_zero _), Real.log_exp]
  have hm : maximiser s (h + ContinuousMap.const Plane c : Height) x = maximiser s h x := by
    unfold maximiser
    congr 1
    funext y
    rw [hf]
    simp only [ContinuousMap.add_apply, ContinuousMap.const_apply, add_sub_add_right_eq_sub]
  simp only [heightEnergy, hm]

private theorem measurable_heightEnergy {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hl : 0 < l) (s : ℝ) (x : Plane) :
    Measurable (heightEnergy η d v l s x) := by
  let g (z : (ℝ × Height) × (Plane × Plane)) :=
    pairing η d v l (maximiser z.1.1 z.1.2 z.2.1) (maximiser z.1.1 z.1.2 z.2.2)
  change Measurable (g ∘ fun h => ((s, h), (x, x)))
  have hg : Measurable g := maximiserMeasurable.2.2.1 η d v l hd hl
  exact hg.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)

private theorem norm_pow_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Measurable f) {n : ℕ} (hn : 0 < n) (he : Even n) :
    eLpNorm f (ENNReal.ofReal (n : ℝ)) μ ^ n =
      ∫⁻ a, ENNReal.ofReal (f a ^ n) ∂μ := by
  let p : ℝ≥0 := n
  have hp : p ≠ 0 := by
    change (n : ℝ≥0) ≠ 0
    exact_mod_cast hn.ne'
  have hcast : ENNReal.ofReal (n : ℝ) = (p : ℝ≥0∞) := by simp [p]
  rw [hcast, ← ENNReal.rpow_natCast,
    show (n : ℝ) = (p : ℝ) by simp [p], eLpNorm_nnreal_pow_eq_lintegral hp hf.aestronglyMeasurable]
  apply lintegral_congr
  intro a
  rw [show (p : ℝ) = (n : ℝ) by simp [p], ENNReal.rpow_natCast, ← ofReal_norm,
    Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _), he.pow_abs]

private theorem stationary_heightEnergy_moment
    (hK : StationaryKernel.Stmt) (hI : StationaryInvariance.Stmt)
    {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P)
    {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (x : Plane) (n : ℕ) :
    (∫⁻ h, ∫⁻ ω, ENNReal.ofReal (heightEnergy η d v l s x (flow η d v ξ 0 t h ω) ^ n)
      ∂P ∂μ) = ∫⁻ h, ENNReal.ofReal (heightEnergy η d v l s 0 h ^ n) ∂μ := by
  let F (x : Plane) (h : Height) := ENNReal.ofReal (heightEnergy η d v l s x h ^ n)
  have hF (x : Plane) : Measurable (F x) :=
    ((measurable_heightEnergy (η := η) (v := v) hd hl s x).pow_const n).ennreal_ofReal
  -- The heat average is finite on periodic heights. Extend the observable by zero
  -- elsewhere so that it is invariant under additive constants on all of Height.
  let A : Set Height := {h | IsPeriodic l h}
  have hA : MeasurableSet A := Tools.measurableSet_isPeriodic l
  have hper : ∀ᵐ h ∂μ, h ∈ A := hμ.2.1.mono fun _ hh => hh.1
  have hflow := (flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 t ht).2.2.1
  have hinv (h : Height) (c : ℝ) : A.indicator (F x) (h + ContinuousMap.const Plane c) =
      A.indicator (F x) h := by
    have hh : h + ContinuousMap.const Plane c ∈ A ↔ h ∈ A := by
      change IsPeriodic l (h + ContinuousMap.const Plane c : Height) ↔ IsPeriodic l h
      simp only [IsPeriodic, ContinuousMap.add_apply, ContinuousMap.const_apply, add_left_inj]
    by_cases hp : h ∈ A
    · rw [indicator_of_mem hp, indicator_of_mem (hh.mpr hp)]
      simp only [F, heightEnergy_add_const hl hlt η d v hs x h hp c]
    · rw [indicator_of_notMem hp, indicator_of_notMem (mt hh.mp hp)]
  have he (h : Height) (hh : h ∈ A) :
      ∀ᵐ ω ∂P, flow η d v ξ 0 t h ω ∈ A := hflow.mono fun _ hω => (hω h hh).1
  have htrans : μ.map (translateHeight x) = μ := by
    apply (hI η d v l hd hv hdl hlt μ hμ).2 (AffineIsometryEquiv.vaddConst ℝ x)
    intro y z
    change y - z ∈ lattice l ↔ (y + x) - (z + x) ∈ lattice l
    rw [show (y + x) - (z + x) = y - z by abel]
  have hmt : Measurable (translateHeight x) :=
    (ContinuousMap.continuous_precomp _).measurable
  calc
    _ = ∫⁻ h, ∫⁻ ω, A.indicator (F x) (flow η d v ξ 0 t h ω) ∂P ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hper] with h hh
      apply lintegral_congr_ae
      filter_upwards [he h hh] with ω hω
      exact (indicator_of_mem hω (F x)).symm
    _ = ∫⁻ h, A.indicator (F x) h ∂μ :=
      hK η d v l hd hv hdl hlt μ hμ Ω P ξ hξ 0 t ht _ ((hF x).indicator hA) hinv
    _ = ∫⁻ h, F x h ∂μ :=
      lintegral_congr_ae (hper.mono fun _ hh => indicator_of_mem hh _)
    _ = ∫⁻ h : Height, F (0 : Plane) (translateHeight x h) ∂μ := by
      apply lintegral_congr
      intro h
      simp only [F, heightEnergy_translate hd hl]
    _ = _ := by
      rw [← lintegral_map (hF 0) hmt, htrans]

/-- Corollary 5.11 in its fixed-time formulation. -/
public theorem heightChange_of (h1 : MaximiserEnergy.Stmt) (h2 : ValueMoment.Stmt)
    (h3 : StationaryKernel.Stmt) (h4 : StationaryInvariance.Stmt) : HeightChange.Stmt := by
  intro η p hp
  let q := ⌈p⌉₊
  let n : ℕ := 2 * q
  have hq : 1 ≤ q := by
    have := Nat.le_ceil p
    by_contra! h
    have hzero : q = 0 := by omega
    change p ≤ (q : ℝ) at this
    rw [hzero, Nat.cast_zero] at this
    linarith
  have hn : 0 < n := by omega
  have hne : Even n := even_two_mul q
  have hpn : p ≤ (n : ℝ) := by
    have h := Nat.le_ceil p
    dsimp only [n]
    push_cast
    exact h.trans (by linarith)
  obtain ⟨u₀, E, hu₀, hE⟩ := h1 η n (by exact_mod_cast hn)
  obtain ⟨V, hV⟩ := h2 q hq
  let A := max E 1
  let D := max V 1
  let B := 2 * D * A ^ n
  have hA : 1 ≤ A := le_max_right _ _
  have hD : 1 ≤ D := le_max_right _ _
  have hB : 2 ≤ B := by
    have hAn : 1 ≤ A ^ n := one_le_pow₀ hA
    calc
      2 = 2 * 1 * 1 := by ring
      _ ≤ B := by unfold B; gcongr
  refine ⟨min u₀ 1, B, lt_min hu₀ zero_lt_one, ?_⟩
  intro d v hw l hl₁ hlt μ hμ Ω _ P _ ξ hξ S T hT hT₁ hST hS x
  let u := referenceCoupling η d v
  have hu : 0 ≤ u := hw.coupling_pos.le
  have hu₁ : u ≤ 1 := hw.coupling_le.trans (min_le_right _ _)
  have hw' : WeakCoupling η u₀ d v :=
    { hw with coupling_le := hw.coupling_le.trans (min_le_left _ _) }
  have hl : 0 < l := zero_lt_one.trans_le hl₁
  have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_one.mpr hw.d_le_one).trans hl₁
  have hTS : T < S := by have := hST.1; linarith
  have hper : ∀ᵐ h : Height ∂μ, IsPeriodic l h := hμ.2.1.mono fun _ hh => hh.1
  let _ : IsProbabilityMeasure μ := hμ.1
  have hbound (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∫⁻ h, ∫⁻ ω, ENNReal.ofReal (heightEnergy η d v l (S - t) x
        (flow η d v ξ 0 t h ω) ^ n) ∂P ∂μ) ≤ ENNReal.ofReal ((A * u) ^ n) := by
    have hs : IsAdmissibleTime l (S - t) :=
      ⟨hST.1.trans (sub_le_sub_left ht.2 S),
        hS.2.imp_left fun h => (sub_le_self S ht.1).trans h⟩
    rw [stationary_heightEnergy_moment h3 h4 hw.d_pos hw.v_pos.le hl hdl hlt hμ hξ
      (zero_lt_one.trans_le hs.1) ht.1, ← norm_pow_eq (measurable_heightEnergy hw.d_pos hl _ _)
        hn hne, ENNReal.ofReal_pow (mul_nonneg (zero_le_one.trans hA) hu)]
    apply pow_le_pow_left'
    exact (hE d v hw' l hl₁ hlt μ hμ (S - t) hs).2.trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hu))
  intro t ht
  have hmoment := hV η d v l hw.d_pos hw.v_pos.le hdl hlt Ω P ξ hξ μ hμ.1 hper x S T
    (A * u) hT hTS (mul_nonneg (zero_le_one.trans hA) hu) hbound t ht
  let Y (z : Height × Ω) := valueAlong η d v ξ S t z.1 x z.2
  have hF := (flowBasic η d v l hw.d_pos hw.v_pos.le hdl hlt Ω P ξ hξ 0 t ht.1).1
  have hY : Measurable Y :=
    (maximiserMeasurable.1.comp ((measurable_const.prodMk hF).prodMk measurable_const)).sub
      (maximiserMeasurable.1.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_const))
  have hyPow : eLpNorm Y (ENNReal.ofReal (n : ℝ)) (μ.prod P) ^ n ≤
      ENNReal.ofReal (V * ((A * u * T) ^ q + (A * u * T) ^ n)) := by
    rw [norm_pow_eq hY hn hne, lintegral_prod _ (hY.pow_const n).ennreal_ofReal.aemeasurable]
    exact hmoment
  let r := u * T
  have hr : 0 ≤ r := mul_nonneg hu hT
  have hr₁ : r ≤ 1 := (mul_le_mul_of_nonneg_right hu₁ hT).trans (by simpa only [one_mul] using hT₁)
  have hAn : 1 ≤ A ^ n := one_le_pow₀ hA
  have hAqn : A ^ q ≤ A ^ n := pow_le_pow_right₀ hA (by omega)
  have hrnq : r ^ n ≤ r ^ q := pow_le_pow_of_le_one hr hr₁ (by omega)
  have hroot : Real.sqrt r ^ n = r ^ q := by
    dsimp only [n]
    rw [pow_mul, Real.sq_sqrt hr]
  have hterms : (A * u * T) ^ q + (A * u * T) ^ n ≤ 2 * A ^ n * r ^ q := by
    have heq : A * u * T = A * r := mul_assoc _ _ _
    rw [heq, mul_pow A r q, mul_pow A r n, two_mul, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hAqn (pow_nonneg hr _))
      (mul_le_mul_of_nonneg_left hrnq (zero_le_one.trans hAn))
  have hBpow : B ≤ B ^ n := by
    simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ B by linarith) (show 1 ≤ n by omega)
  have hreal : V * ((A * u * T) ^ q + (A * u * T) ^ n) ≤ (B * Real.sqrt r) ^ n := by
    calc
      _ ≤ D * ((A * u * T) ^ q + (A * u * T) ^ n) := by
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ D * (2 * A ^ n * r ^ q) := mul_le_mul_of_nonneg_left hterms (zero_le_one.trans hD)
      _ = B * r ^ q := by unfold B; ring
      _ ≤ B ^ n * r ^ q := mul_le_mul_of_nonneg_right hBpow (pow_nonneg hr _)
      _ = _ := by rw [mul_pow B (Real.sqrt r) n, hroot]
  have hfinalPow := hyPow.trans (ENNReal.ofReal_le_ofReal hreal)
  rw [ENNReal.ofReal_pow (mul_nonneg (by linarith : 0 ≤ B) (Real.sqrt_nonneg _)),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast] at hfinalPow
  have hfinal := (ENNReal.rpow_le_rpow_iff (by exact_mod_cast hn : 0 < (n : ℝ))).mp hfinalPow
  exact (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hpn)).trans hfinal

end KPZ
