module

public import KPZ.Proofs.Sec11.LimitHeights.Spatial
import KPZ.Proofs.Sec11.LimitHeights.DeletedMass
import KPZ.Proofs.Sec08.StationaryRemoval
import KPZ.Proofs.Sec08.StationaryRemoval.Laws
import KPZ.Proofs.Foundations.Flow.Future.Shift
import KPZ.Proofs.Foundations.StationaryShift.Geometry
import KPZ.Proofs.Foundations.Flow.Pullback.Laws
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Maps.MapNoise
import KPZ.Proofs.Foundations.Maps.SpaceTimeMaps
import KPZ.Proofs.Foundations.Weight.Mass
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Measurability.Mass
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Stationary removal at the physical starting time in Step 1 of the proof of Theorem 11.1. -/

public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace KPZ.LimitHeights

open Foundations

variable {η : Mollifier} {Cw : ℝ} (B : StationaryScale η Cw)

private theorem shift_mass {a b : ℝ} (hab : a < b) {I : Set ℝ} (hI : MeasurableSet I)
    (ν : Kernel B.Ω (Plane × Plane)) [IsMarkovKernel ν] :
    pathMass η B.d B.v (Future.shiftNoiseToZero B.ξ a)
      ((fun d : ℝ => d + a) ⁻¹' I) 0 (b - a) ν 1 =
    pathMass η B.d B.v B.ξ I a b ν 1 := by
  have hm := (WeightAux.mass_shift (η := η) B.window.d_pos B.window.v_pos.le (side_pos B)
    B.white.measurable_uncurry hI hab B.P ν (G := 1) measurable_const (-a) 0 0).1
  have he : (⟨fun d : ℝ => (0 : Plane) + d • 0, by fun_prop⟩ : C(ℝ, Plane)) = 0 := by
    ext d
    simp
  simpa only [he, ContinuousMap.coe_zero, Pi.zero_apply, add_zero, Prod.mk.eta,
    show (fun p : Plane × Plane => p) = id from rfl, Kernel.map_id, add_neg_cancel,
    ← sub_eq_add_neg, sub_neg_eq_add, Pi.one_def, Function.comp_def,
    Future.shiftNoiseToZero] using hm

private theorem log_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ≥0∞} (hX : Measurable X)
    (hfin : ∀ᵐ ω ∂P, X ω ≠ 0 ∧ X ω ≠ ⊤) {C z : ℝ} (hz : 0 ≤ z)
    (h : ∫⁻ ω, (X ω) ^ (2 : ℝ) + (X ω) ^ (-1 : ℝ) ∂P ≤ ENNReal.ofReal C) :
    P {ω | z < |Real.log (X ω).toReal|} ≤ ENNReal.ofReal (C * Real.exp (-z)) := by
  let F (ω : Ω) := (X ω) ^ (2 : ℝ) + (X ω) ^ (-1 : ℝ)
  let a := ENNReal.ofReal (Real.exp z)
  have ha : a ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have ha' : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have hm : Measurable F := (hX.pow_const _).add (hX.pow_const _)
  have he : {ω | z < |Real.log (X ω).toReal|} ≤ᵐ[P] {ω | a ≤ F ω} := by
    filter_upwards [hfin] with ω hw
    intro hd
    change z < |Real.log (X ω).toReal| at hd
    have hu : 0 < (X ω).toReal := ENNReal.toReal_pos hw.1 hw.2
    have hx : ENNReal.ofReal (X ω).toReal = X ω := ENNReal.ofReal_toReal hw.2
    rcases lt_abs.mp hd with hpos | hneg
    · have hlt : Real.exp z < (X ω).toReal := by
        simpa only [Real.exp_log hu] using Real.exp_lt_exp.mpr hpos
      have hh : Real.exp z ≤ (X ω).toReal ^ (2 : ℝ) := calc
        _ ≤ (X ω).toReal := hlt.le
        _ ≤ _ := by
          have hone : 1 ≤ (X ω).toReal :=
            (Real.one_le_exp_iff.mpr hz).trans hlt.le
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hone
            (show (1 : ℝ) ≤ 2 by norm_num)
      apply le_trans _ (le_add_of_nonneg_right (zero_le : 0 ≤ X ω ^ (-1 : ℝ)))
      have hpow : ENNReal.ofReal ((X ω).toReal ^ (2 : ℝ)) = X ω ^ (2 : ℝ) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg hu.le (by norm_num : (0 : ℝ) ≤ 2), hx]
      rw [← hpow]
      exact ENNReal.ofReal_le_ofReal hh
    · have hlt : Real.exp z < ((X ω).toReal)⁻¹ := by
        exact (Real.exp_lt_exp.mpr hneg).trans_eq (by rw [Real.exp_neg, Real.exp_log hu])
      apply le_trans _ (le_add_of_nonneg_left (zero_le : 0 ≤ X ω ^ (2 : ℝ)))
      rw [ENNReal.rpow_neg_one, ← hx, ← ENNReal.ofReal_inv_of_pos hu]
      exact ENNReal.ofReal_le_ofReal hlt.le
  have hmark := meas_ge_le_lintegral_div (μ := P) hm.aemeasurable ha ha'
  calc
    _ ≤ P {ω | a ≤ F ω} := measure_mono_ae he
    _ ≤ ENNReal.ofReal C / a := hmark.trans (ENNReal.div_le_div_right h _)
    _ = _ := by
      change ENNReal.ofReal C / ENNReal.ofReal (Real.exp z) = _
      rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), div_eq_mul_inv, Real.exp_neg]

/-- At each deterministic endpoint the physical deletion identity holds, with a uniform tail
for the logarithm of the ratio. -/
theorem physical_deletion (hw : 1 ≤ Cw) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : StationaryScale η Cw) (s t : ℝ), s + 2 ≤ t → ∀ y : Plane,
      ∃ L : B.Ω → ℝ,
        (∀ z : ℝ, 0 ≤ z → B.P {ω | z < |L ω|} ≤ ENNReal.ofReal (C * Real.exp (-z))) ∧
        ∀ᵐ ω ∂B.P, smoothedHeight 1 (B.H (t - 1) ω) y =
          L ω + Real.log
            (∫⁻ x, ENNReal.ofReal (Real.exp (smoothedHeight 1 (B.H (s - 1) ω) x +
              freeHeight η B.d B.v B.ξ s t x y ω))).toReal := by
  obtain ⟨C, hC, hrem⟩ := removal_partStationary η Cw hw 1 one_pos
  refine ⟨C, hC, ?_⟩
  intro B s t hst y
  let a := s - 1
  let d := t - s
  let H₀ := fun ω => center B.side (B.H a ω)
  let ζ := Future.shiftNoiseToZero B.ξ a
  have hd : 2 ≤ d := by dsimp [d]; linarith
  have hat : a < t := by dsimp [a]; linarith
  have ha : d + 1 = t - a := by dsimp [d, a]; ring
  have hsupp := StationaryProof.start_support (side_pos B) B.side_lt
    B.stationaryMeasure (centered_measurable B a) (B.heightLaw a)
  have hcenter : B.P.map (fun ω => center B.side (H₀ ω)) = B.μ := by
    rw [← B.heightLaw a]
    apply Measure.map_congr
    filter_upwards [hsupp] with ω hω
    ext x
    change H₀ ω x - cellMean B.side (H₀ ω) = H₀ ω x
    rw [hω.2, sub_zero]
  have hζ : IsRegularWhiteNoise B.side ζ B.P :=
    StationaryShift.shifted_regular (side_pos B) B.white (-a) 0
  have hind : Indep (MeasurableSpace.comap H₀ inferInstance)
      (noiseSigma ζ (Ici 0 ×ˢ univ)) B.P :=
    indep_of_indep_of_le_right (Pullback.past_indep B.white (B.stationary.past a))
      ((Future.shift_white_and_sigma (side_pos B) B.white.toIsWhiteNoise a).2)
  obtain ⟨κ, hκ, hκeq⟩ := maximiserMeasurable.2.2.2 (d + 1) (by linarith) B.side
    (side_pos B) B.side_lt y
  let ν := (κ ×ₖ Kernel.const Height (Measure.dirac y)).comap H₀ (centered_measurable B a)
  let : IsMarkovKernel κ := hκ
  let : IsMarkovKernel ν := inferInstanceAs
    (IsMarkovKernel ((κ ×ₖ Kernel.const Height (Measure.dirac y)).comap H₀
      (centered_measurable B a)))
  have hν : ∀ᵐ ω ∂B.P, ν ω = (maximiser (d + 1) (H₀ ω) y).prod (Measure.dirac y) := by
    filter_upwards [hsupp] with ω hω
    rw [Kernel.comap_apply, Kernel.prod_apply, Kernel.const_apply, hκeq _ hω.1]
  have hν' : ∀ᵐ ω ∂B.P, ν ω = (maximiser (t - (s - 1)) (B.H (s - 1) ω) y).prod
      (Measure.dirac y) := by
    filter_upwards [hν, periodic_ae B a] with ω hω hp
    rw [hω, ha, StationaryRemovalProof.maximiser_center (side_pos B) B.side_lt
      (sub_pos.mpr hat) hp]
  obtain ⟨hfin, hm⟩ := hrem B.d B.v B.window.toWindow B.side B.side_ge (cutoff_le_side B)
    B.side_lt B.Ω B.P ζ hζ B.μ B.stationaryMeasure H₀ (centered_measurable B a)
    (hsupp.mono fun _ h => h.1) hcenter hind d 1 2 (by norm_num) hd le_rfl le_rfl y
    (Icc 0 d) measurableSet_Icc Subset.rfl ν inferInstance hν 1 (Or.inl rfl)
  let I := Icc a (t - 1)
  let J := I \ Icc a (s + 1)
  have hI : MeasurableSet I := measurableSet_Icc
  have hJ : MeasurableSet J := hI.diff measurableSet_Icc
  have hi : (fun r : ℝ => r + a) ⁻¹' I = Icc 0 d := by
    ext r
    simp only [I, mem_preimage, mem_Icc]
    dsimp only [a, d]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩
  have hj : (fun r : ℝ => r + a) ⁻¹' J = Icc 0 d \ Icc 0 2 := by
    have hh : (fun r : ℝ => r + a) ⁻¹' Icc a (s + 1) = Icc 0 2 := by
      ext r
      simp only [mem_preimage, mem_Icc]
      dsimp only [a]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩
    change (fun r : ℝ => r + a) ⁻¹' (I \ Icc a (s + 1)) = _
    rw [preimage_sdiff, hi, hh]
  have hmI := shift_mass B hat hI ν
  have hmJ := shift_mass B hat hJ ν
  rw [hi, ← ha] at hmI
  rw [hj, ← ha] at hmJ
  rw [hmI, hmJ] at hm hfin
  let M := pathMass η B.d B.v B.ξ I a t ν 1
  let D := pathMass η B.d B.v B.ξ J a t ν 1
  let X := fun ω => M ω / D ω
  have hX : Measurable X :=
    (Measurability.measurable_pathMass η B.window.d_pos B.window.v_pos.le (side_pos B)
      B.white.measurable_uncurry hI a t ν measurable_const).div
    (Measurability.measurable_pathMass η B.window.d_pos B.window.v_pos.le (side_pos B)
      B.white.measurable_uncurry hJ a t ν measurable_const)
  have hxfin : ∀ᵐ ω ∂B.P, X ω ≠ 0 ∧ X ω ≠ ⊤ := by
    filter_upwards [hfin] with ω hω
    exact ⟨ENNReal.div_ne_zero.mpr ⟨hω.1, hω.2.2.2⟩,
      (ENNReal.div_lt_top hω.2.1 hω.2.2.1).ne⟩
  refine ⟨fun ω => Real.log (X ω).toReal, fun z hz => log_tail hX hxfin hz hm, ?_⟩
  filter_upwards [hfin, fixedTimes_stationary_log_deletion B.window.d_pos B.window.v_pos.le
    (cutoff_le_side B) B.side_lt B.white hst B.H B.stationary y ν hν'] with ω hf he
  exact he hf.2.2.1 hf.2.2.2

end KPZ.LimitHeights
