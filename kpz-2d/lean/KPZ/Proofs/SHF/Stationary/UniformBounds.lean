module

public import KPZ.Statements.SHF.Stationary
import KPZ.Proofs.SHF.Stationary.UniformBounds.Measure
import KPZ.Proofs.SHF.Stationary.UniformBounds.Moments
import KPZ.Proofs.Sec08.BoundedInput
import KPZ.Proofs.Sec08.BoundedInput.FreeTail
import KPZ.Proofs.Closed.FoundationsStationaryLaw
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import Mathlib.Probability.IdentDistrib

/-!
# Lemma 4.3 of the SHF paper (Uniform bounds)

Source: `paper-shf/sections/04-stationary.tex:67-82` (Lemma 4.3 `l.unif`). All three bounds come
from [ALstrong, Lemma 4.7], which is `KPZ.BoundedStationaryInput.Stmt` (original paper, Lemma 8.11,
proved as `KPZ.boundedStationaryInput`), in the unit `min(√b, 1)`
(`UniformBoundsProof.smoothed_increment_bound`, `UniformBoundsProof.smoothed_shift_bound`).

* (e.unif.M) is `smoothed_increment_bound`, since `F_b(ν_t, y) = F_b(H_t, y) - F_1(H_0, 0)`
  (`measureHeight_withDensity`).
* (e.unif.T): the paper reads the left side as the tail at time zero of the path of
  `F_b(H_0, y)`. Here the same bound is obtained from the tail bound of the maximiser by the
  moments of `F_{2b} - F_b` (`BoundedInputProof.annealed_initial_tail`, from the proof of
  Lemma 8.11), with `F_{2b}(H_0, y) - F_b(H_0, y)` bounded by `smoothed_shift_bound` in the
  unit `min(√b, 1)`. As in the paper, `m^y_b(ν_t)` does not change if a constant is added to the
  height, and `H_t - ⟨H_t⟩` has the stationary law (uniqueness, `Foundations.stationaryLaw`).
* (e.unif.S) is the first bound of `BoundedStationaryInput` (`04-stationary.tex:77`).
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF

open UniformBoundsProof Foundations

/-- The equation in units of `R_*` with `v ≤ 1` lies in the window `𝔉(1)`. -/
theorem window_refCutoff {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) : Window 1 (refCutoff v) v where
  d_pos := Real.exp_pos _
  v_pos := hv
  v_le := hv1
  log_le := by
    rw [one_div, Real.log_inv, refCutoff, Real.log_exp, neg_neg]
    have : (2 * Real.pi)⁻¹ * (2 * Real.pi / v) = 1 / v := by
      field_simp
    linarith

/-- The maximiser does not change if a constant is subtracted from the height. -/
theorem maximiser_sub_const {s : ℝ} (hs : 0 < s) {h : Height} {K : ℝ} (hK : ∀ x, |h x| ≤ K)
    (c : ℝ) (y : Plane) :
    maximiser s (h - ContinuousMap.const Plane c : Height) y = maximiser s h y := by
  have hp := HeightHeat.average_pos hs h.continuous.measurable
    (fun z => (le_abs_self (h z)).trans (hK z)) y
  have he : smoothedHeight s (h - ContinuousMap.const Plane c : Height) y =
      smoothedHeight s h y - c := by
    simp only [smoothedHeight, ContinuousMap.sub_apply, ContinuousMap.const_apply, Real.exp_sub,
      ← mul_div_assoc, integral_div, Real.log_div hp.ne' (Real.exp_ne_zero _), Real.log_exp]
  unfold maximiser
  congr 1
  funext x
  rw [he]
  simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply]
  ring_nf

/-- An `ℝ≥0∞`-valued function in `L^p`, `0 < p < ∞`, is finite almost everywhere. -/
theorem ae_lt_top_of_memLp {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ≥0∞}
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤) (hX : MemLp X p P) : ∀ᵐ ω ∂P, X ω < ⊤ := by
  have hl := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hpt hX.eLpNorm_lt_top
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have := ae_lt_top' (hX.aestronglyMeasurable.aemeasurable.enorm.pow_const _) hl.ne
  filter_upwards [this] with ω hω
  refine lt_top_iff_ne_top.2 fun h => ?_
  rw [enorm_eq_self, h, ENNReal.top_rpow_of_pos hpos] at hω
  exact lt_irrefl _ hω

/-- **Lemma 4.3 (Uniform bounds).** -/
public theorem uniformBounds : UniformBounds.Stmt := by
  intro η B p hB hp
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨K₁, hK₁, hM⟩ := smoothed_increment_bound η hB hp
  obtain ⟨D₂, hD₂, hshift⟩ := smoothed_shift_bound η (B := 2 * B) (by linarith) hp
  obtain ⟨CS, hCS, hBSI⟩ := KPZ.boundedStationaryInput η 1 p le_rfl hp0
  obtain ⟨D₀, -, hBSI'⟩ := hBSI 1 le_rfl
  set A := 2 * p ^ p + (2 * D₂) ^ p with hA
  have hA0 : 0 < A := by positivity
  set CT := A * (16 * B) ^ p + B ^ p with hCT_def
  refine ⟨K₁ + CT + CS, by positivity, ?_⟩
  intro v L hv hv1 hL Ω _ P _ ξ H hξ hH ν
  have hl8 : 8 ≤ ENNReal.ofReal L := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hL
  have hlt : ENNReal.ofReal L < ⊤ := ENNReal.ofReal_lt_top
  have hl0 : 0 < ENNReal.ofReal L := lt_of_lt_of_le (by norm_num) hl8
  have hw := window_refCutoff hv hv1
  have hd1 : refCutoff v ≤ 1 := Real.exp_le_one_iff.mpr (by
    have := Real.pi_pos
    rw [neg_nonpos]
    positivity)
  have hdl : ENNReal.ofReal (refCutoff v) ≤ ENNReal.ofReal L :=
    ENNReal.ofReal_le_ofReal (hd1.trans (by linarith))
  have hsm := Foundations.maximiserMeasurable.1
  have hsH (c : ℝ) (z : Plane) : Measurable fun g : Height => smoothedHeight c g z :=
    hsm.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  -- the measures `ν_t` in terms of the heights
  have hν (t : ℝ) : ∀ᵐ ω ∂P, ∃ K : ℝ, ∀ x, |H t ω x| ≤ K := bounded_ae hl0 hlt hH t
  have hνH (b t : ℝ) (hb : 0 < b) (y : Plane) : ∀ᵐ ω ∂P,
      measureHeight b (ν t ω) y = smoothedHeight b (H t ω) y - smoothedHeight 1 (H 0 ω) 0 := by
    filter_upwards [hν t] with ω ⟨K, hK⟩
    have := measureHeight_withDensity hb (H t ω).continuous.measurable
      (fun x => (le_abs_self _).trans (hK x)) (smoothedHeight (1 ^ 2) (H 0 ω) 0) y
    show measureHeight b (heightMeasure H 1 t ω) y = _
    simpa only [one_pow, heightMeasure] using this
  refine ⟨?_, ?_, ?_⟩
  · -- (e.unif.M)
    intro b t y hb hbB ht htB hy
    have hb0 : 0 < b := (inv_pos.mpr hB0).trans_le hb
    rw [eLpNorm_congr_ae (hνH b t hb0 y)]
    exact (hM (refCutoff v) v hw _ hl8 hlt hdl Ω P ξ H hξ hH b t y hb hbB ht htB hy).trans
      (ENNReal.ofReal_le_ofReal (by linarith [show 0 < CT by positivity]))
  · -- (e.unif.T)
    intro b t z y hb hbB ht hz
    have hb0 : 0 < b := (inv_pos.mpr hB0).trans_le hb
    obtain ⟨ha, ha1, hBa, -, hb'B, -, hcB, hab⟩ := unit_facts hB hb hbB
    set R := min (Real.sqrt b) 1 with hR
    have hz0 : 0 < z := ha.trans_le hz
    have hR2 : B⁻¹ ≤ R ^ 2 := by
      rw [one_div] at hcB
      exact inv_le_of_inv_le₀ (pow_pos ha 2) hcB
    have hbR : b ≤ B * R := by
      calc b = b / R ^ 2 * R ^ 2 := by field_simp
        _ ≤ B * R := mul_le_mul hb'B (pow_le_of_le_one ha.le ha1 two_ne_zero) (by positivity)
          hB0.le
    -- the maximisers of `ν_t` and of the centred height
    let G : Ω → Height := fun ω => center (ENNReal.ofReal L) (H t ω)
    have hG : Measurable G := (StationaryProof.measurable_center hl0 hlt).comp (hH.measurable t)
    have hmax : ∀ᵐ ω ∂P, measureMaximiser b (ν t ω) y = maximiser b (G ω) y := by
      filter_upwards [hν t] with ω ⟨K, hK⟩
      rw [show G ω = H t ω - ContinuousMap.const Plane (cellMean (ENNReal.ofReal L) (H t ω))
          from rfl,
        maximiser_sub_const hb0 hK]
      exact measureMaximiser_withDensity hb0 (H t ω).continuous.measurable
        (fun x => (le_abs_self _).trans (hK x)) _ y
    rw [lintegral_congr_ae (hmax.mono fun ω h => by rw [h])]
    -- the law of the centred height is the law of `H_0`
    obtain ⟨m, -, hm⟩ := stationaryLaw η (refCutoff v) v _ hw.d_pos hv.le hdl hlt
    have hid : IdentDistrib G (H 0) P P := by
      refine ⟨hG.aemeasurable, (hH.measurable 0).aemeasurable, ?_⟩
      rw [Measure.map_congr (center_initial hH).symm]
      exact (hm _ (hH.law t)).trans (hm _ (hH.law 0)).symm
    have hper : ∀ᵐ ω ∂P, IsPeriodic (ENNReal.ofReal L) (G ω) :=
      (StationaryProof.start_support hl0 hlt (hH.law t) hG rfl).mono fun _ h => h.1
    -- the moments of `F_{2b} - F_b`
    have hX : eLpNorm (fun ω => smoothedHeight (2 * b) (G ω) y - smoothedHeight b (G ω) y)
        (ENNReal.ofReal p) P ≤ ENNReal.ofReal (2 * D₂) := by
      have hΦ : Measurable fun g : Height => smoothedHeight (2 * b) g y - smoothedHeight b g y :=
        (hsH _ _).sub (hsH _ _)
      rw [show (fun ω => smoothedHeight (2 * b) (G ω) y - smoothedHeight b (G ω) y) =
          (fun g : Height => smoothedHeight (2 * b) g y - smoothedHeight b g y) ∘ G from rfl,
        (hid.comp hΦ).eLpNorm_eq]
      have hB2 : (2 * B)⁻¹ ≤ R ^ 2 := (inv_anti₀ hB0 (by linarith)).trans hR2
      have h₁ := hshift (refCutoff v) v hw _ hl8 hlt hdl Ω P ξ H hξ hH R (2 * b) 0 y ha ha1 hB2
        (hab.trans (by linarith)) (by linarith) le_rfl (by positivity)
      have h₂ := hshift (refCutoff v) v hw _ hl8 hlt hdl Ω P ξ H hξ hH R b 0 y ha ha1 hB2
        hab (by linarith) le_rfl (by positivity)
      have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal hp
      have he : (fun g : Height => smoothedHeight (2 * b) g y - smoothedHeight b g y) ∘ H 0 =
          (fun ω => smoothedHeight (2 * b) (H 0 ω) y - smoothedHeight (R ^ 2) (H 0 ω) y) -
            (fun ω => smoothedHeight b (H 0 ω) y - smoothedHeight (R ^ 2) (H 0 ω) y) := by
        funext ω
        simp only [Function.comp_apply, Pi.sub_apply]
        ring
      rw [he]
      refine (eLpNorm_sub_le hp1).trans ?_
      rw [show 2 * D₂ = D₂ + D₂ by ring, ENNReal.ofReal_add hD₂.le hD₂.le]
      exact add_le_add h₁ h₂
    have hw0 : 0 < z / R := div_pos hz0 ha
    have hwp : 0 ≤ (z / R) ^ (-p) := (Real.rpow_pos_of_pos hw0 _).le
    have hCTle : CT * (z / R) ^ (-p) ≤ (K₁ + CT + CS) * (z / R) ^ (-p) :=
      mul_le_mul_of_nonneg_right (by linarith) hwp
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal hCTle)
    by_cases h2z : 1 ≤ 2 * z
    · have htail := BoundedInputProof.annealed_initial_tail (T := b / 2) hb0 (by linarith) hp0
        h2z y hG hl0 hlt hper (by positivity) hX
      rw [show 2 * z / 2 = z by ring] at htail
      refine htail.trans (ENNReal.ofReal_le_ofReal ?_)
      have key : (64 * (b / 2)) ^ p * A * (2 * z) ^ (-p) = A * (16 * b / z) ^ p := by
        rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), mul_comm _ A,
          mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
        congr 2
        field_simp
        ring
      have hle : (16 * b / z) ^ p ≤ (16 * B) ^ p * (z / R) ^ (-p) := by
        rw [Real.rpow_neg hw0.le, ← Real.inv_rpow hw0.le, ← Real.mul_rpow (by positivity)
          (by positivity)]
        refine Real.rpow_le_rpow (by positivity) ?_ hp0.le
        rw [inv_div, show 16 * B * (R / z) = 16 * (B * R) / z by ring]
        exact div_le_div_of_nonneg_right (by linarith) hz0.le
      rw [key, hCT_def]
      calc A * (16 * b / z) ^ p ≤ A * ((16 * B) ^ p * (z / R) ^ (-p)) :=
            mul_le_mul_of_nonneg_left hle hA0.le
        _ ≤ (A * (16 * B) ^ p + B ^ p) * (z / R) ^ (-p) := by
            have : 0 ≤ B ^ p * (z / R) ^ (-p) := mul_nonneg (by positivity) hwp
            nlinarith
    · rw [not_le] at h2z
      have hone : ∫⁻ ω, maximiser b (G ω) y {x | z < ‖x - y‖} ∂P ≤ 1 := by
        calc ∫⁻ ω, maximiser b (G ω) y {x | z < ‖x - y‖} ∂P ≤ ∫⁻ _, 1 ∂P := by
              refine lintegral_mono_ae ?_
              filter_upwards [hper] with ω hω
              obtain ⟨K, hK⟩ := Tools.bounded_of_periodic hl0 hlt hω
              have := HeightHeat.maximiser_probability hb0 (G ω).continuous.measurable
                (fun x => (le_abs_self _).trans (hK x)) y
              exact prob_le_one
          _ = 1 := by simp
      refine hone.trans ?_
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have hzR : z / R ≤ B := by
        rw [div_le_iff₀ ha]
        have := mul_le_mul_of_nonneg_left hBa hB0.le
        rw [mul_inv_cancel₀ hB0.ne'] at this
        linarith
      have hmono : B ^ (-p) ≤ (z / R) ^ (-p) :=
        Real.rpow_le_rpow_of_nonpos hw0 hzR (by linarith)
      have h1 : B ^ p * B ^ (-p) = 1 := by
        rw [Real.rpow_neg hB0.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hB0 _).ne']
      have : 0 ≤ A * (16 * B) ^ p * (z / R) ^ (-p) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hmono (Real.rpow_pos_of_pos hB0 p).le]
  · -- (e.unif.S)
    intro q hq
    let μ := P.map fun ω => center (ENNReal.ofReal L) (H 0 ω)
    have hmap : P.map (H 0) = μ := Measure.map_congr (center_initial hH).symm
    obtain ⟨hsup, -⟩ := hBSI' _ hl8 hlt Ω P ξ hξ (refCutoff v) v hw hdl μ (hH.law 0) (H 0)
      (hH.measurable 0) hmap (indep_initial hξ hH)
    obtain ⟨hXm, hXb⟩ := hsup q hq
    set X : Ω → ℝ≥0∞ := fun ω => ⨆ x : {x : Plane // ‖x‖ ≤ q}, ENNReal.ofReal
      |smoothedHeight 1 (H 0 ω) x - smoothedHeight 1 (H 0 ω) 0| with hX
    have hfin := ae_lt_top_of_memLp (by positivity) ENNReal.ofReal_ne_top hXm
    refine ⟨fun ω => (X ω).toReal, ?_, ?_⟩
    · filter_upwards [hfin, hνH 1 0 one_pos 0, hν 0] with ω hω _ ⟨K, hK⟩ x hx
      have hx' := measureHeight_withDensity one_pos (H 0 ω).continuous.measurable
        (fun x => (le_abs_self _).trans (hK x)) (smoothedHeight (1 ^ 2) (H 0 ω) 0) x
      simp only [one_pow] at hx'
      change |measureHeight 1 (heightMeasure H 1 0 ω) x| ≤ (X ω).toReal
      rw [show heightMeasure H 1 0 ω = volume.withDensity fun x => ENNReal.ofReal
          (Real.exp (H 0 ω x - smoothedHeight (1 ^ 2) (H 0 ω) 0)) from rfl, one_pow, hx',
        ← ENNReal.ofReal_le_iff_le_toReal hω.ne]
      exact le_iSup_of_le (⟨x, hx⟩ : {x : Plane // ‖x‖ ≤ q}) le_rfl
    · have hMm : AEStronglyMeasurable (fun ω => (X ω).toReal) P :=
        hXm.aestronglyMeasurable.aemeasurable.ennreal_toReal.aestronglyMeasurable
      refine le_trans (eLpNorm_mono_enorm hMm fun ω => ?_)
        (hXb.trans (ENNReal.ofReal_le_ofReal ?_))
      · rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg, enorm_eq_self]
        exact ENNReal.ofReal_toReal_le
      · exact mul_le_mul_of_nonneg_right (by linarith [show 0 < CT by positivity])
          (by positivity)

end KPZ.SHF
