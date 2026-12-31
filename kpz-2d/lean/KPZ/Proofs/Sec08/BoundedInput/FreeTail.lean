module

public import KPZ.Defs.ValueAlong
import KPZ.Proofs.Sec08.BoundedInput.FreeStart
import KPZ.Proofs.Sec08.BoundedInput.Norm
import KPZ.Proofs.Sec08.Rough.Moments
import KPZ.Proofs.Foundations.BridgeTail
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-! Free initial-point and bridge excursion estimates (Steps 5 and 7 of the proof of
Lemma 8.11). -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.BoundedInputProof

open Foundations

/-- Leaving a disk during the time interval. -/
@[expose] public def excursion (S D : ℝ) (y : Plane) : Set Path :=
  {X | ∃ s ∈ Icc 0 S, D < ‖X s - y‖}

public theorem measurable_excursion (S D : ℝ) (y : Plane) : MeasurableSet (excursion S D y) := by
  have he : excursion S D y = ⋃ s : Icc (0 : ℝ) S, {X : Path | D < ‖X s - y‖} := by
    ext X
    simp only [excursion, mem_ofPred_eq, mem_iUnion, Subtype.exists]
    exact ⟨fun ⟨s, hs, h⟩ => ⟨s, hs, h⟩, fun ⟨s, hs, h⟩ => ⟨s, hs, h⟩⟩
  rw [he]
  exact (isOpen_iUnion fun s : Icc (0 : ℝ) S =>
    isOpen_lt continuous_const ((continuous_eval_const s.val).sub continuous_const).norm).measurableSet

private theorem exp_decay_pow {K q D : ℝ} (hK : 0 < K) (hq : 0 < q) (hD : 1 ≤ D) :
    Real.exp (-(D ^ 2 / K)) ≤ (K * q) ^ q * D ^ (-q) := by
  have hD0 := zero_lt_one.trans_le hD
  have hu : 0 ≤ D ^ 2 / K := by positivity
  have hD2 : D ≤ D ^ 2 := by nlinarith only [mul_nonneg hD0.le (sub_nonneg.mpr hD)]
  have he : D ^ 2 = K * (D ^ 2 / K) := by field_simp
  have H := Rough.rpow_le_rpow_mul_exp hu hq
  have hle : D ^ q ≤ (K * q) ^ q * Real.exp (D ^ 2 / K) := calc
    _ ≤ (D ^ 2) ^ q := Real.rpow_le_rpow hD0.le hD2 hq.le
    _ = K ^ q * (D ^ 2 / K) ^ q := by conv_lhs => rw [he, Real.mul_rpow hK.le hu]
    _ ≤ _ := by
      rw [Real.mul_rpow hK.le hq.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left H (by positivity)
  have hc := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-(D ^ 2 / K))).le
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hc
  rw [Real.rpow_neg hD0.le, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hD0 _)).2 (by simpa only [mul_comm] using hc)

private theorem maximiser_poly {s T q D : ℝ} (hs : 0 < s) (hT : s ≤ 2 * T)
    (hq : 0 < q) (hD : 1 ≤ D)
    {g : Plane → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ x, g x ≤ B) (y : Plane) :
    maximiser s g y {x | D / 2 < ‖x - y‖} ≤
      ENNReal.ofReal ((64 * T) ^ q *
        (2 * q ^ q + |smoothedHeight (2 * s) g y - smoothedHeight s g y| ^ q) * D ^ (-q)) := by
  have hT0 : 0 < T := by linarith
  have hD0 := zero_lt_one.trans_le hD
  have hD2 : D ≤ D ^ 2 := by nlinarith only [mul_nonneg hD0.le (sub_nonneg.mpr hD)]
  let A := smoothedHeight (2 * s) g y - smoothedHeight s g y
  have htail := maximiser_tail hs hT (by positivity : 0 ≤ D / 2) hg hB y
  by_cases he : A ≤ D ^ 2 / (64 * T)
  · have hgauss : A - (D / 2) ^ 2 / (8 * T) ≤ -(D ^ 2 / (64 * T)) := by
      rw [show (D / 2) ^ 2 / (8 * T) = 2 * (D ^ 2 / (64 * T)) by ring]
      linarith only [he]
    refine htail.trans (ENNReal.ofReal_le_ofReal ?_)
    change 2 * Real.exp (A - (D / 2) ^ 2 / (8 * T)) ≤ _
    have hexp := exp_decay_pow (show 0 < 64 * T by positivity) hq hD
    rw [Real.mul_rpow (by positivity) hq.le] at hexp
    nlinarith only [Real.exp_le_exp.mpr hgauss, hexp,
      show 0 ≤ (64 * T) ^ q * |A| ^ q * D ^ (-q) by positivity]
  · have hprob := HeightHeat.maximiser_probability hs hg hB y
    have hc : D ≤ (64 * T) * |A| := calc
      _ ≤ D ^ 2 := hD2
      _ ≤ _ := by
        have hle := (div_le_iff₀ (show 0 < 64 * T by positivity)).1
          ((le_of_lt (lt_of_not_ge he)).trans (le_abs_self A))
        nlinarith only [hle]
    have hr := Real.rpow_le_rpow hD0.le hc hq.le
    rw [Real.mul_rpow (by positivity) (abs_nonneg _)] at hr
    refine (measure_mono (subset_univ _)).trans (hprob.measure_univ.le.trans ?_)
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    change 1 ≤ (64 * T) ^ q * (2 * q ^ q + |A| ^ q) * D ^ (-q)
    rw [Real.rpow_neg hD0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hD0 _), one_mul]
    exact hr.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity))

/-- The expected free initial-point tail, from a moment of the difference
between smoothing at time s and at time 2s. -/
public theorem annealed_initial_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s T q D : ℝ} (hs : 0 < s) (hT : s ≤ 2 * T)
    (hq : 0 < q) (hD : 1 ≤ D) (y : Plane) {H : Ω → Height} (hH : Measurable H)
    {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) (hper : ∀ᵐ ω ∂P, IsPeriodic l (H ω))
    {B : ℝ} (hB : 0 ≤ B)
    (hX : eLpNorm (fun ω => smoothedHeight (2 * s) (H ω) y - smoothedHeight s (H ω) y)
      (ENNReal.ofReal q) P ≤ ENNReal.ofReal B) :
    ∫⁻ ω, maximiser s (H ω) y {x | D / 2 < ‖x - y‖} ∂P ≤
      ENNReal.ofReal ((64 * T) ^ q * (2 * q ^ q + B ^ q) * D ^ (-q)) := by
  have hT0 : 0 < T := by linarith
  let X (ω : Ω) := smoothedHeight (2 * s) (H ω) y - smoothedHeight s (H ω) y
  have hXm : Measurable X :=
    (maximiserMeasurable.1.comp ((measurable_const.prodMk hH).prodMk measurable_const)).sub
      (maximiserMeasurable.1.comp ((measurable_const.prodMk hH).prodMk measurable_const))
  have hm : Measurable (fun ω => ENNReal.ofReal (|X ω| ^ q)) := ENNReal.measurable_ofReal.comp
    ((Real.continuous_rpow_const hq.le).measurable.comp (continuous_abs.measurable.comp hXm))
  have hmoment : (∫⁻ ω, ENNReal.ofReal (|X ω| ^ q) ∂P) ≤ ENNReal.ofReal (B ^ q) := by
    have h := ENNReal.rpow_le_rpow hX hq.le
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity : ENNReal.ofReal q ≠ 0)
      ENNReal.ofReal_ne_top hXm.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le, ← ENNReal.rpow_mul,
      one_div, inv_mul_cancel₀ hq.ne', ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg hB hq.le] at h
    simpa only [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le] using h
  have hpoint : ∀ᵐ ω ∂P, maximiser s (H ω) y {x | D / 2 < ‖x - y‖} ≤
      (ENNReal.ofReal ((64 * T) ^ q) * ENNReal.ofReal (D ^ (-q))) *
        (ENNReal.ofReal (2 * q ^ q) + ENNReal.ofReal (|X ω| ^ q)) := by
    filter_upwards [hper] with ω hω
    obtain ⟨K, hK⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := H ω) hω
    have h := maximiser_poly hs hT hq hD (H ω).continuous.measurable
      (fun x => (le_abs_self _).trans (hK x)) y
    refine h.trans_eq ?_
    change ENNReal.ofReal ((64 * T) ^ q * (2 * q ^ q + |X ω| ^ q) * D ^ (-q)) = _
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    ac_rfl
  refine (lintegral_mono_ae hpoint).trans ?_
  have hmadd : Measurable (fun ω => ENNReal.ofReal (2 * q ^ q) + ENNReal.ofReal (|X ω| ^ q)) :=
    measurable_const.add hm
  rw [lintegral_const_mul _ hmadd, lintegral_add_left (measurable_const (a := ENNReal.ofReal (2 * q ^ q))),
    lintegral_const, measure_univ, mul_one]
  refine (mul_le_mul_of_nonneg_left (add_le_add_right hmoment _) (zero_le)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- For starts within half the radius, the excursion of a free bridge is bounded by
the excursion of its centered part. -/
public theorem bridge_excursion_bound :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ {S D : ℝ}, 0 < S → 0 ≤ D → ∀ x y : Plane,
      bridge 0 S x y (excursion S D y) ≤
        (if D / 2 < ‖x - y‖ then 1 else 0) +
          ENNReal.ofReal (C * Real.exp (-(c * (D ^ 2 / (4 * S))))) := by
  obtain ⟨C, c, hc, htail⟩ := stdBridgeTail
  refine ⟨max 0 C, c, le_max_left _ _, hc, ?_⟩
  intro S D hS hD x y
  by_cases hx : D / 2 < ‖x - y‖
  · rw [ite_eq_left hx]
    have hbr : bridge 0 S x y univ = 1 := by
      rw [← Measurability.bridgeKernel_apply 0 S (x, y), measure_univ]
    exact (measure_mono (subset_univ _)).trans (hbr.le.trans le_self_add)
  rw [ite_eq_right hx, zero_add]
  let z := D / (2 * Real.sqrt S)
  have hz : 0 ≤ z := by dsimp only [z]; positivity
  have hm : Measurable (bridgePath 0 S x y) :=
    (Measurability.measurable_bridgePath 0 S).comp (measurable_prodMk_left (x := (x, y)))
  rw [bridge, Measure.map_apply hm (measurable_excursion S D y)]
  refine (measure_mono (t := {a : C(unitInterval, Plane) | ∃ θ, z ≤ ‖a θ‖}) ?_).trans ?_
  · rintro a ⟨u, -, hu⟩
    let θ := projIcc 0 1 zero_le_one ((u - 0) / (S - 0))
    have hθ0 : 0 ≤ (θ : ℝ) := θ.2.1
    have hθ1 : (θ : ℝ) ≤ 1 := θ.2.2
    have he : bridgePath 0 S x y a u - y =
        (1 - (θ : ℝ)) • (x - y) + Real.sqrt S • a θ := by
      change x + (θ : ℝ) • (y - x) + Real.sqrt (S - 0) • a θ - y = _
      rw [sub_zero, sub_smul, one_smul, smul_sub, smul_sub]
      abel
    rw [he] at hu
    have hnorm := norm_add_le ((1 - (θ : ℝ)) • (x - y)) (Real.sqrt S • a θ)
    rw [_root_.norm_smul, _root_.norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hθ1),
      Real.norm_of_nonneg (Real.sqrt_nonneg S)] at hnorm
    have hchord : (1 - (θ : ℝ)) * ‖x - y‖ ≤ D / 2 := by
      have hh := mul_le_mul_of_nonneg_right (show 1 - (θ : ℝ) ≤ 1 by linarith) (norm_nonneg (x - y))
      rw [one_mul] at hh
      exact hh.trans (le_of_not_gt hx)
    refine ⟨θ, (div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt S)).2 ?_⟩
    nlinarith only [hu, hnorm, hchord]
  · refine (htail z hz).trans (ENNReal.ofReal_le_ofReal ?_)
    have he : z ^ 2 = D ^ 2 / (4 * S) := by
      dsimp only [z]
      rw [div_pow, mul_pow, Real.sq_sqrt hS.le]
      norm_num
    rw [he, neg_mul]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end KPZ.BoundedInputProof

namespace KPZ.BoundedInputProof

/-- The averaged free bridge tail with the tilted initial marginal. -/
public theorem annealed_bridge_tail (T q B : ℝ) (hT : 1 ≤ T) (hq : 0 < q) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {l : ℝ≥0∞}, 0 < l → l < ⊤ →
      ∀ {μ : Measure Height} [IsProbabilityMeasure μ], (∀ᵐ h : Height ∂μ, IsPeriodic l h) →
      ∀ {S : ℝ}, 0 < S → S ≤ 2 * T → ∀ y : Plane,
      (eLpNorm (fun h : Height => smoothedHeight (2 * S) h y - smoothedHeight S h y)
        (ENNReal.ofReal q) μ ≤ ENNReal.ofReal B) →
      ∀ (κ : Kernel Height (Plane × Plane)) [IsMarkovKernel κ],
        (∀ h : Height, IsPeriodic l h → κ h = (maximiser S h y).prod (Measure.dirac y)) →
      ∀ D ≥ 1, (∫⁻ h, ∫⁻ z, bridge 0 S z.1 z.2 (excursion S D y) ∂κ h ∂μ) ≤
        ENNReal.ofReal (C * D ^ (-q)) := by
  obtain ⟨C₀, c, hC₀, hc, hbridge⟩ := bridge_excursion_bound
  have hT0 := zero_lt_one.trans_le hT
  let A := (64 * T) ^ q * (2 * q ^ q + B ^ q)
  let A' := C₀ * ((8 * T / c) * q) ^ q
  refine ⟨A + A', by dsimp only [A, A']; positivity, ?_⟩
  intro l hl hlt μ _ hper S hS hST y hmom κ _ hκ D hD
  have hD0 := zero_lt_one.trans_le hD
  let E := excursion S D y
  let B0 : Set Plane := {x | D / 2 < ‖x - y‖}
  have hB0 : MeasurableSet B0 :=
    measurableSet_lt measurable_const (continuous_id.sub continuous_const).norm.measurable
  let w (h : Height) := maximiser S h y B0
  have hw : Measurable w := by
    have hp : Measurable (fun h : Height => ((S, h), y)) :=
      (measurable_const.prodMk measurable_id).prodMk measurable_const
    have hm : Measurable (fun h : Height => maximiser S h y) := by
      change Measurable ((fun p : (ℝ × Height) × Plane => maximiser p.1.1 p.1.2 p.2) ∘
        (fun h : Height => ((S, h), y)))
      exact Foundations.maximiserMeasurable.2.1.comp hp
    exact (Measure.measurable_coe hB0).comp hm
  have htail : ∀ᵐ h ∂μ, (∫⁻ z, bridge 0 S z.1 z.2 E ∂κ h) ≤
      w h + ENNReal.ofReal (A' * D ^ (-q)) := by
    filter_upwards [hper] with h hh
    have hker : Measurable (fun z : Plane × Plane => bridge 0 S z.1 z.2 E) := by
      have h := (bridgeKernel 0 S).measurable_coe (measurable_excursion S D y)
      have he (z : Plane × Plane) : bridgeKernel 0 S z E = bridge 0 S z.1 z.2 E :=
        congrArg (fun Q : Measure Path => Q E) (Foundations.Measurability.bridgeKernel_apply 0 S z)
      simp_rw [← he]
      exact h
    have hκeq := hκ h hh
    rw [hκeq]
    rw [lintegral_prod _ hker.aemeasurable]
    simp only [lintegral_dirac]
    let M := maximiser S h y
    obtain ⟨K, hK⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := h) hh
    let : IsProbabilityMeasure M := Foundations.HeightHeat.maximiser_probability hS
      h.continuous.measurable (fun x => (le_abs_self _).trans (hK x)) y
    change (∫⁻ x, bridge 0 S x y E ∂M) ≤ _
    have hexp : Real.exp (-(c * (D ^ 2 / (4 * S)))) ≤ ((8 * T / c) * q) ^ q * D ^ (-q) := by
      refine (Real.exp_le_exp.mpr ?_).trans (exp_decay_pow (by positivity) hq hD)
      have hd : D ^ 2 / (8 * T / c) = c * (D ^ 2 / (8 * T)) := by field_simp
      rw [hd, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith only [hST])) hc.le
    have hsm (x : Plane) :
        bridge 0 S x y E ≤ B0.indicator (1 : Plane → ℝ≥0∞) x + ENNReal.ofReal (A' * D ^ (-q)) := by
      have he := hbridge hS hD0.le x y
      simp only [Set.indicator, B0, mem_ofPred_eq, Pi.one_apply] at ⊢
      refine he.trans (add_le_add_right (ENNReal.ofReal_le_ofReal ?_) _)
      dsimp only [A']
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hexp hC₀
    refine (lintegral_mono hsm).trans_eq ?_
    have hInd : Measurable (B0.indicator (1 : Plane → ℝ≥0∞)) := measurable_const.indicator hB0
    rw [lintegral_add_left hInd, lintegral_indicator_one hB0,
      lintegral_const, measure_univ, mul_one]
  refine (lintegral_mono_ae htail).trans ?_
  rw [lintegral_add_left hw, lintegral_const, measure_univ, mul_one]
  have hi := annealed_initial_tail hS hST hq hD y measurable_id hl hlt hper hB hmom
  refine (add_le_add_left hi _).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  dsimp only [A]
  ring

end KPZ.BoundedInputProof
