module

public import KPZ.Statements.Foundations.ConditionalSplit
import KPZ.Proofs.Foundations.StartTransport.FreeEnd
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Sec08.BoundedInput.FreeStart
import KPZ.Proofs.Sec08.BoundedInput.FreeTail
import KPZ.Proofs.Sec08.Rough.Moments
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-! Initial endpoint and free segment estimates for Step 1 of the proof of Proposition 10.5. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.LocalisationProof

open Foundations

/-- A Markov version of the reference endpoint law. -/
public theorem endpoint_version {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) {S : ℝ} (hS : 0 < S) (y : Plane)
    {H : Ω → Height} (hH : Measurable H) (hper : ∀ᵐ ω ∂P, IsPeriodic l (H ω)) :
    ∃ ν : Kernel Ω (Plane × Plane), IsMarkovKernel ν ∧
      ∀ᵐ ω ∂P, ν ω = (maximiser S (H ω) y).prod (Measure.dirac y) := by
  obtain ⟨κ, hκ, he⟩ := maximiserMeasurable.2.2.2 S hS l hl hlt y
  let ν := (κ ×ₖ Kernel.const Height (Measure.dirac y)).comap H hH
  refine ⟨ν, inferInstance, ?_⟩
  filter_upwards [hper] with ω hω
  simp only [ν, Kernel.comap_apply, Kernel.prod_apply, Kernel.const_apply, he _ hω]

private theorem inverse_power_bound {M u q : ℝ} (hM : 0 < M) (hq : 0 < q)
    (hMu : M ≤ u) : 1 ≤ u ^ q * M ^ (-q) := by
  rw [Real.rpow_neg hM.le, ← div_eq_mul_inv,
    one_le_div (Real.rpow_pos_of_pos hM _)]
  exact Real.rpow_le_rpow hM.le hMu hq.le

/-- Bound the exponential by a power at the dimensionless radius. -/
public theorem gaussian_power_bound {a M q : ℝ} (ha : 0 < a) (hM : 1 ≤ M)
    (hq : 0 < q) : Real.exp (-(a * M ^ 2)) ≤ (q / a) ^ q * M ^ (-q) := by
  have hM₀ := zero_lt_one.trans_le hM
  have hM₂ : M ≤ M ^ 2 := by nlinarith only [mul_nonneg hM₀.le (sub_nonneg.mpr hM)]
  have he := Rough.rpow_le_rpow_mul_exp (show 0 ≤ a * M ^ 2 by positivity) hq
  have hpow : M ^ q ≤ (q / a) ^ q * Real.exp (a * M ^ 2) := by
    calc
      _ ≤ (M ^ 2) ^ q := Real.rpow_le_rpow hM₀.le hM₂ hq.le
      _ = a⁻¹ ^ q * (a * M ^ 2) ^ q := by
        rw [← Real.mul_rpow (by positivity) (by positivity), inv_mul_cancel_left₀ ha.ne']
      _ ≤ a⁻¹ ^ q * (q ^ q * Real.exp (a * M ^ 2)) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by rw [← mul_assoc, ← Real.mul_rpow (by positivity) hq.le, inv_mul_eq_div]
  rw [Real.rpow_neg hM₀.le, ← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos hM₀ _), mul_comm]
  calc
    _ ≤ ((q / a) ^ q * Real.exp (a * M ^ 2)) * Real.exp (-(a * M ^ 2)) :=
      mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private theorem initial_tail_pointwise {s R q M : ℝ} (hs : 0 < s) (hR : 0 < R)
    (hRs : s ≤ R ^ 2) (hq : 0 < q) (hM : 1 ≤ M) {g : Plane → ℝ} (hg : Measurable g)
    {B : ℝ} (hgB : ∀ x, g x ≤ B) (y : Plane) :
    maximiser s g y {x | M * R / 2 < ‖x - y‖} ≤
      ENNReal.ofReal ((2 * (32 * q) ^ q +
        (32 * (s / R ^ 2) * |smoothedHeight (2 * s) g y - smoothedHeight s g y|) ^ q)
        * M ^ (-q)) := by
  let X := smoothedHeight (2 * s) g y - smoothedHeight s g y
  have hM₀ := zero_lt_one.trans_le hM
  have hR₂ : 0 < R ^ 2 := by positivity
  have hm₂ : M ≤ M ^ 2 := by
    nlinarith only [mul_nonneg hM₀.le (sub_nonneg.mpr hM)]
  by_cases hx : X ≤ M ^ 2 * R ^ 2 / (32 * s)
  · have hh := BoundedInputProof.maximiser_tail hs (T := s / 2) (by linarith)
      (D := M * R / 2) (by positivity) hg hgB y
    have hexp : X - (M * R / 2) ^ 2 / (8 * (s / 2)) ≤ -(1 / 32 * M ^ 2) := by
      have he : (M * R / 2) ^ 2 / (8 * (s / 2)) = 2 * (M ^ 2 * R ^ 2 / (32 * s)) := by
        ring
      rw [he]
      have h := mul_le_mul_of_nonneg_left
        ((le_div_iff₀ (show 0 < 32 * s by positivity)).2 (by linarith only [hRs]) :
          (1 / 32 : ℝ) ≤ R ^ 2 / (32 * s)) (sq_nonneg M)
      have h' : (1 / 32 : ℝ) * M ^ 2 ≤ M ^ 2 * R ^ 2 / (32 * s) := by
        rw [mul_comm (1 / 32 : ℝ), mul_div_assoc]
        exact h
      linarith only [h', hx]
    refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
    change 2 * Real.exp (X - (M * R / 2) ^ 2 / (8 * (s / 2))) ≤ _
    have hb := gaussian_power_bound (a := 1 / 32) (by norm_num) hM hq
    rw [show q / (1 / 32) = 32 * q by ring] at hb
    calc
      _ ≤ 2 * ((32 * q) ^ q * M ^ (-q)) :=
        mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hexp).trans hb) (by norm_num)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · have hX : M ≤ 32 * (s / R ^ 2) * |X| := by
      have hh := (div_le_iff₀ (show 0 < 32 * s by positivity)).1
        ((le_of_lt (lt_of_not_ge hx)).trans (le_abs_self X))
      calc
        M ≤ M ^ 2 := hm₂
        _ ≤ (32 * s * |X|) / R ^ 2 := (le_div_iff₀ hR₂).2 (by simpa only [mul_comm |X|] using hh)
        _ = _ := by ring
    let := HeightHeat.maximiser_probability hs hg hgB y
    refine (measure_mono (subset_univ _)).trans ?_
    rw [measure_univ, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact (inverse_power_bound hM₀ hq hX).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity))

private theorem smoothed_measurable {Ω : Type} [MeasurableSpace Ω] {H : Ω → Height}
    (hH : Measurable H) (s : ℝ) (y : Plane) :
    Measurable (fun ω => smoothedHeight s (H ω) y) :=
  maximiserMeasurable.1.comp ((measurable_const.prodMk hH).prodMk measurable_const)

/-- The initial endpoint estimate in units of the observation radius. -/
public theorem initial_tail {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s R q M B : ℝ} (hs : 0 < s) (hR : 0 < R)
    (hRs : s ≤ R ^ 2) (hq : 0 < q) (hM : 1 ≤ M) (hB : 0 ≤ B)
    (y : Plane) {H : Ω → Height} (hH : Measurable H)
    {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) (hper : ∀ᵐ ω ∂P, IsPeriodic l (H ω))
    (hX : eLpNorm (fun ω => smoothedHeight (2 * s) (H ω) y - smoothedHeight s (H ω) y)
      (ENNReal.ofReal q) P ≤ ENNReal.ofReal (B * (R ^ 2 / s))) :
    (∫⁻ ω, maximiser s (H ω) y {x | M * R / 2 < ‖x - y‖} ∂P) ≤
      ENNReal.ofReal ((2 * (32 * q) ^ q + (32 * B) ^ q) * M ^ (-q)) := by
  let X (ω : Ω) := smoothedHeight (2 * s) (H ω) y - smoothedHeight s (H ω) y
  let Z (ω : Ω) := (32 * (s / R ^ 2)) * X ω
  have hZm : Measurable Z := measurable_const.mul
    ((smoothed_measurable hH (2 * s) y).sub (smoothed_measurable hH s y))
  have hZn : eLpNorm Z (ENNReal.ofReal q) P ≤ ENNReal.ofReal (32 * B) := by
    change eLpNorm ((32 * (s / R ^ 2)) • X) _ _ ≤ _
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left hX zero_le).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [hs.ne', hR.ne']
  have hm : Measurable (fun ω => ENNReal.ofReal (|Z ω| ^ q)) := ENNReal.measurable_ofReal.comp
    ((Real.continuous_rpow_const hq.le).measurable.comp (continuous_abs.measurable.comp hZm))
  have hmoment : (∫⁻ ω, ENNReal.ofReal (|Z ω| ^ q) ∂P) ≤ ENNReal.ofReal ((32 * B) ^ q) := by
    have h := ENNReal.rpow_le_rpow hZn hq.le
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hq).ne'
      ENNReal.ofReal_ne_top hZm.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le, ← ENNReal.rpow_mul,
      one_div, inv_mul_cancel₀ hq.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le] at h
    simpa only [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le] using h
  have hpoint : ∀ᵐ ω ∂P, maximiser s (H ω) y {x | M * R / 2 < ‖x - y‖} ≤
      ENNReal.ofReal (M ^ (-q)) *
        (ENNReal.ofReal (2 * (32 * q) ^ q) + ENNReal.ofReal (|Z ω| ^ q)) := by
    filter_upwards [hper] with ω hω
    obtain ⟨K, hK⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := H ω) hω
    refine (initial_tail_pointwise hs hR hRs hq hM (H ω).continuous.measurable
      (fun x => (le_abs_self _).trans (hK x)) y).trans_eq ?_
    have he : |Z ω| = (32 * (s / R ^ 2)) * |X ω| := by
      simp only [Z, abs_mul, abs_of_nonneg (show 0 ≤ 32 * (s / R ^ 2) by positivity)]
    rw [he, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    exact mul_comm _ _
  refine (lintegral_mono_ae hpoint).trans ?_
  have hmadd : Measurable (fun ω => ENNReal.ofReal (2 * (32 * q) ^ q) + ENNReal.ofReal (|Z ω| ^ q)) :=
    measurable_const.add hm
  rw [lintegral_const_mul _ hmadd, lintegral_add_left
    (measurable_const (a := ENNReal.ofReal (2 * (32 * q) ^ q))),
    lintegral_const, measure_univ, mul_one]
  refine (mul_le_mul_of_nonneg_left (add_le_add_right hmoment _) zero_le).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  exact mul_comm _ _

/-- Leaving a disk during an arbitrary closed time interval. -/
@[expose] public def segmentExcursion (t u D : ℝ) (y : Plane) : Set Path :=
  {X | ∃ s ∈ Icc t u, D < ‖X s - y‖}

public theorem measurable_segmentExcursion (t u D : ℝ) (y : Plane) :
    MeasurableSet (segmentExcursion t u D y) := by
  have he : segmentExcursion t u D y = ⋃ s : Icc t u, {X : Path | D < ‖X s - y‖} := by
    ext X
    simp only [segmentExcursion, mem_ofPred_eq, mem_iUnion, Subtype.exists]
    exact ⟨fun ⟨s, hs, h⟩ => ⟨s, hs, h⟩, fun ⟨s, hs, h⟩ => ⟨s, hs, h⟩⟩
  rw [he]
  exact (isOpen_iUnion fun s : Icc t u =>
    isOpen_lt continuous_const ((continuous_eval_const s.val).sub continuous_const).norm).measurableSet

private theorem bridge_segment_bound :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ {t s D : ℝ}, 0 < s → 0 ≤ D → ∀ x y : Plane,
      bridge t (t + s) x y (segmentExcursion t (t + s) D y) ≤
        (if D / 2 < ‖x - y‖ then 1 else 0) +
          ENNReal.ofReal (C * Real.exp (-(c * (D ^ 2 / (4 * s))))) := by
  obtain ⟨C, c, hC, hc, hb⟩ := BoundedInputProof.bridge_excursion_bound
  refine ⟨C, c, hC, hc, ?_⟩
  intro t s D hs hD x y
  have hshift : bridge t (t + s) x y (segmentExcursion t (t + s) D y) =
      bridge 0 s x y (BoundedInputProof.excursion s D y) := by
    have hm (r u : ℝ) : Measurable (bridgePath r u x y) :=
      (Measurability.measurable_bridgePath r u).comp (measurable_prodMk_left (x := (x, y)))
    rw [bridge, bridge, Measure.map_apply (hm t (t + s)) (measurable_segmentExcursion ..),
      Measure.map_apply (hm 0 s) (BoundedInputProof.measurable_excursion ..)]
    congr 1
    ext a
    change (∃ r ∈ Icc t (t + s), D < ‖bridgePath t (t + s) x y a r - y‖) ↔
      (∃ r ∈ Icc 0 s, D < ‖bridgePath 0 s x y a r - y‖)
    have he (r : ℝ) : bridgePath t (t + s) x y a r = bridgePath 0 s x y a (r - t) := by
      simp only [bridgePath, add_sub_cancel_left, sub_zero, ContinuousMap.coe_mk]
    constructor
    · rintro ⟨r, hr, h⟩
      exact ⟨r - t, ⟨by linarith [hr.1], by linarith [hr.2]⟩, he r ▸ h⟩
    · rintro ⟨r, hr, h⟩
      refine ⟨t + r, ⟨by linarith [hr.1], by linarith [hr.2]⟩, ?_⟩
      rwa [he, add_sub_cancel_left]
  rw [hshift]
  exact hb hs hD x y

/-- The probability measure and the free-end excursion formula. -/
public theorem free_end_law {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Mollifier} {l : ℝ≥0∞} (hlt : l < ⊤)
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P)
    {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    {a t s : ℝ} (hat : a ≤ t) (hs : 0 < s) (y : Plane) {H : Ω → Height} (hH : Measurable H)
    (hper : ∀ᵐ ω ∂P, IsPeriodic l (H ω)) (ν : Kernel Ω (Plane × Plane))
    (hν : IsMarkovKernel ν)
    (hνeq : ∀ᵐ ω ∂P, ν ω = (maximiser (t + s - a) (H ω) y).prod (Measure.dirac y)) :
    let L := sampledLaw η d v P ξ (Icc a t) a (t + s) ν
    IsProbabilityMeasure L ∧ ∀ D : ℝ,
      L (Prod.snd ⁻¹' segmentExcursion t (t + s) D y) =
        ∫⁻ ω, ∫⁻ x, bridge t (t + s) x y (segmentExcursion t (t + s) D y)
          ∂maximiser s (flow η d v ξ a t (H ω) ω) y ∂P := by
  intro L
  let F : Ω × Path → Ω × Path := fun p => (p.1, Path.clamp t (t + s) p.2)
  have hmclamp : Measurable (Path.clamp t (t + s)) :=
    ContinuousMap.measurable_iff_eval.2 fun u => ContinuousMap.measurable_eval (max t (min (t + s) u))
  have hF : Measurable F := measurable_fst.prodMk (hmclamp.comp measurable_snd)
  obtain ⟨κ, hκ, hκeq, hmap⟩ := sampledLawFreeEnd η l hlt Ω P ξ hξ d v hd hv hdl a t s hat hs
    y H hH hper ν hν hνeq
  change L.map F = P ⊗ₘ κ at hmap
  refine ⟨⟨?_⟩, ?_⟩
  · simpa only [Measure.map_apply hF MeasurableSet.univ, preimage_univ] using
      (congrArg (fun Q : Measure (Ω × Path) => Q univ) hmap).trans (measure_univ (μ := P ⊗ₘ κ))
  intro D
  let E := segmentExcursion t (t + s) D y
  have hE := measurable_segmentExcursion t (t + s) D y
  have he : F ⁻¹' (univ ×ˢ E) = Prod.snd ⁻¹' E := by
    ext p
    have hc (r : ℝ) (hr : r ∈ Icc t (t + s)) : Path.clamp t (t + s) p.2 r = p.2 r := by
      change p.2 (max t (min (t + s) r)) = p.2 r
      rw [min_eq_right hr.2, max_eq_right hr.1]
    simp only [F, mem_preimage, mem_prod, mem_univ, true_and, E, segmentExcursion, mem_ofPred_eq]
    exact ⟨fun ⟨r, hr, h⟩ => ⟨r, hr, hc r hr ▸ h⟩, fun ⟨r, hr, h⟩ => ⟨r, hr, hc r hr ▸ h⟩⟩
  rw [← he, ← Measure.map_apply hF (MeasurableSet.univ.prod hE), hmap,
    Measure.compProd_apply_prod MeasurableSet.univ hE, Measure.restrict_univ]
  exact lintegral_congr_ae (hκeq.mono fun ω hω => hω E hE)

private theorem bridge_power_tail (q : ℝ) (hq : 0 < q) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {t s R M : ℝ}, 0 < s → 0 < R → s ≤ R ^ 2 → 1 ≤ M → ∀ x y : Plane,
      bridge t (t + s) x y (segmentExcursion t (t + s) (M * R) y) ≤
        {x | M * R / 2 < ‖x - y‖}.indicator (1 : Plane → ℝ≥0∞) x +
          ENNReal.ofReal (A * M ^ (-q)) := by
  obtain ⟨C₀, c, hC₀, hc, hbr⟩ := bridge_segment_bound
  refine ⟨C₀ * (q / (c / 4)) ^ q, by positivity, ?_⟩
  intro t s R M hs hR hRs hM x y
  refine (hbr hs (show 0 ≤ M * R by positivity) x y).trans ?_
  simp only [Set.indicator, mem_ofPred_eq, Pi.one_apply]
  apply add_le_add_right
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left
    ((Real.exp_le_exp.mpr ?_).trans (gaussian_power_bound (by positivity) hM hq)) hC₀
  rw [neg_le_neg_iff, mul_pow, mul_div_assoc]
  have h := (le_div_iff₀ (show 0 < 4 * s by positivity)).2
    (show (1 / 4 : ℝ) * (4 * s) ≤ R ^ 2 by linarith)
  calc
    _ = c * (M ^ 2 * (1 / 4)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (sq_nonneg _)) hc.le

private theorem bridge_tail_integral {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {t s : ℝ} (hs : 0 < s) (V : Height) (hVp : IsPeriodic l V) (y : Plane)
    {D : Set Plane} (hD : MeasurableSet D) {E : Set Path} {A : ℝ≥0∞}
    (hb : ∀ x, bridge t (t + s) x y E ≤ D.indicator (1 : Plane → ℝ≥0∞) x + A) :
    (∫⁻ x, bridge t (t + s) x y E ∂maximiser s V y) ≤ maximiser s V y D + A := by
  obtain ⟨K, hK⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := V) hVp
  let := HeightHeat.maximiser_probability hs V.continuous.measurable
    (fun x => (le_abs_self _).trans (hK x)) y
  refine (lintegral_mono hb).trans_eq ?_
  have hInd : Measurable (D.indicator (1 : Plane → ℝ≥0∞)) := measurable_const.indicator hD
  rw [lintegral_add_left hInd, lintegral_indicator_one hD, lintegral_const, measure_univ, mul_one]

/-- The averaged excursion of the final free bridge. -/
public theorem annealed_free_end (q B : ℝ) (hq : 0 < q) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {l : ℝ≥0∞} (_hl : 0 < l) (_hlt : l < ⊤)
      {t s R : ℝ} (_hs : 0 < s) (_hR : 0 < R) (_hRs : s ≤ R ^ 2)
      (y : Plane) {V : Ω → Height} (_hV : Measurable V)
      (_hVp : ∀ᵐ ω ∂P, IsPeriodic l (V ω))
      (_hX : eLpNorm (fun ω => smoothedHeight (2 * s) (V ω) y - smoothedHeight s (V ω) y)
        (ENNReal.ofReal q) P ≤ ENNReal.ofReal (B * (R ^ 2 / s)))
      (M : ℝ), 1 ≤ M →
      (∫⁻ ω, ∫⁻ x, bridge t (t + s) x y (segmentExcursion t (t + s) (M * R) y)
        ∂maximiser s (V ω) y ∂P) ≤ ENNReal.ofReal (C * M ^ (-q)) := by
  obtain ⟨A, hA, hbr⟩ := bridge_power_tail q hq
  refine ⟨2 * (32 * q) ^ q + (32 * B) ^ q + A, by positivity, ?_⟩
  intro Ω _ P _ l hl hlt t s R hs hR hRs y V hV hVp hX M hM
  let E := segmentExcursion t (t + s) (M * R) y
  let D : Set Plane := {x | M * R / 2 < ‖x - y‖}
  have hD : MeasurableSet D := measurableSet_lt measurable_const
    ((continuous_id.sub continuous_const).norm.measurable)
  have hb (x : Plane) : bridge t (t + s) x y E ≤
      D.indicator (1 : Plane → ℝ≥0∞) x + ENNReal.ofReal (A * M ^ (-q)) :=
    hbr (t := t) hs hR hRs hM x y
  have hpoint : ∀ᵐ ω ∂P, (∫⁻ x, bridge t (t + s) x y E ∂maximiser s (V ω) y) ≤
      maximiser s (V ω) y D + ENNReal.ofReal (A * M ^ (-q)) :=
    hVp.mono fun ω hωp => bridge_tail_integral (t := t) hl hlt hs (V ω) hωp y hD hb
  refine (lintegral_mono_ae hpoint).trans ?_
  have hmarg : Measurable (fun ω : Ω => maximiser s (V ω) y) := by
    change Measurable ((fun p : (ℝ × Height) × Plane => maximiser p.1.1 p.1.2 p.2) ∘
      (fun ω : Ω => ((s, V ω), y)))
    exact maximiserMeasurable.2.1.comp ((measurable_const.prodMk hV).prodMk measurable_const)
  have hμ : Measurable (fun ω : Ω => maximiser s (V ω) y D) :=
    (Measure.measurable_coe hD).comp hmarg
  rw [lintegral_add_left hμ, lintegral_const, measure_univ, mul_one]
  refine (add_le_add_left (initial_tail hs hR hRs hq hM hB y hV hl hlt hVp hX) _).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]

end KPZ.LocalisationProof
