module

public import KPZ.Defs.SHF.FreeEnergy
public import KPZ.Statements.Foundations.Products
public import KPZ.Proofs.SHF.Fluctuations.DiskMass.Basic
public import KPZ.Proofs.SHF.Junction.MultiBochner
import KPZ.Proofs.SHF.LimitProps.MeanKernel
import KPZ.Proofs.Sec10.Comparison.MassMoments
import KPZ.Proofs.Closed.MomentsPartInverse
import KPZ.Proofs.Foundations.Measurability
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Common.GaussianKernels
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Step 3 of the proof of Lemma 6.2 of the SHF paper: `E[ζ(B₁)^{-p}] ≤ C(p)`

Source: `paper-shf/sections/06-fluctuations.tex:124-130`: "The mass `ζ(B_1)` is a constant
`c ∈ (0,1)` times `e^{G^{[0,1/2]}_{0,1/2}[ω']}` for the deterministic law of ends
`ω'(dx,dx') = c⁻¹ 𝒰_1(x) p_{1/2}(x'-x) 1_{B_1}(x') dx dx'`. By [ALstrong, Lemma 4.3(i)] its
negative moments are bounded by powers of its second moment."

Lean route. `ballMass = ∬ 𝒰_1(x) 1_{B_1}(x') 𝒵_{0,1/2}(dx,dx')` is `c · M` with `M` the mass of the
probability law `ω'` (`ballMass_eq`); `E[M^{-p}] ≤ C E[M²]^C` by Lemma 8.4 of paper 1
(`KPZ.moments_partInverse`, through `mass_const_eq_lawMass`); `M² ≤ 1 + M³` and the third moment
is bounded by `LimitProps.cube_lintegral_kernelFlow_le` (instead of the second moment and
[ALstrong, Lemma 4.3(iii)] of the paper).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.SHF.DiskMassProof

/-- The indicator of the closed unit disk. -/
@[expose] noncomputable def ballInd (z : Plane) : ℝ≥0∞ :=
  (Metric.closedBall (0 : Plane) 1).indicator 1 z

theorem measurable_ballInd : Measurable ballInd :=
  measurable_const.indicator Metric.isClosed_closedBall.measurableSet

theorem ballInd_le_one (z : Plane) : ballInd z ≤ 1 := by
  unfold ballInd
  by_cases h : z ∈ Metric.closedBall (0 : Plane) 1 <;> simp [h]

/-- The function `x ↦ 𝒰_1(x)` in `[0, ∞]`. -/
@[expose] noncomputable def unitDisk (x : Plane) : ℝ≥0∞ := ENNReal.ofReal (uniformDisk 1 x)

theorem measurable_unitDisk : Measurable unitDisk :=
  ENNReal.measurable_ofReal.comp (measurable_uniformDisk 1)

/-- `ζ(B_1) = ∬ 𝒰_1(x) 1_{B_1}(x') 𝒵_{0,1/2}(dx,dx')`. -/
@[expose] noncomputable def ballMass (η : Mollifier) (d v : ℝ) {Ω : Type} [MeasurableSpace Ω]
    (ξ : NoiseSpace ⊤ → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ z, unitDisk z.1 * ballInd z.2 ∂(kernelFlow η d v ξ 0 (1 / 2) ω)

/-- The constant `c = ∬ 𝒰_1(x) p_{1/2}(x'-x) 1_{B_1}(x') dx dx'`. -/
@[expose] noncomputable def ballConst : ℝ≥0∞ := multiEnds unitDisk ballInd (1 / 2) univ

theorem ballConst_eq : ballConst = ∫⁻ w : Plane × Plane,
    unitDisk w.1 * ballInd w.2 * ENNReal.ofReal (heatKernel (1 / 2) (w.2 - w.1)) := by
  rw [ballConst, multiEnds, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

theorem ballConst_le_one : ballConst ≤ 1 := by
  rw [ballConst_eq]
  have h1 := (diskLaw_isProb (q := 1) (t := 1 / 2) one_pos (by norm_num)).measure_univ
  rw [diskLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  rw [← h1]
  refine lintegral_mono fun w => ?_
  unfold unitDisk
  gcongr
  calc ENNReal.ofReal (uniformDisk 1 w.1) * ballInd w.2
      ≤ ENNReal.ofReal (uniformDisk 1 w.1) * 1 := by gcongr; exact ballInd_le_one _
    _ = _ := mul_one _

theorem ballConst_ne_zero : ballConst ≠ 0 := by
  have hm : Measurable fun w : Plane × Plane =>
      unitDisk w.1 * ballInd w.2 * ENNReal.ofReal (heatKernel (1 / 2) (w.2 - w.1)) :=
    ((measurable_unitDisk.comp measurable_fst).mul (measurable_ballInd.comp measurable_snd)).mul
      ((measurable_ofReal_heatKernel _).comp (measurable_snd.sub measurable_fst))
  rw [ballConst_eq]
  refine ((lintegral_pos_iff_support hm).2 ?_).ne'
  set B := Metric.closedBall (0 : Plane) 1
  have hsub : B ×ˢ B ⊆ Function.support fun w : Plane × Plane =>
      unitDisk w.1 * ballInd w.2 * ENNReal.ofReal (heatKernel (1 / 2) (w.2 - w.1)) := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [unitDisk, uniformDisk, ENNReal.ofReal_eq_zero, not_le,
        indicator_of_mem (show x ∈ Metric.closedBall (0 : Plane) 1 from hx)]
      positivity
    · simp [ballInd, B, indicator_of_mem hy]
    · simp only [ENNReal.ofReal_eq_zero, not_le, heatKernel]
      positivity
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  have hB : volume B ≠ 0 := (Metric.measure_closedBall_pos volume 0 one_pos).ne'
  exact pos_iff_ne_zero.2 (mul_ne_zero hB hB)

theorem ballConst_ne_top : ballConst ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top ballConst_le_one

/-- The law of ends `ω' = c⁻¹ 𝒰_1(x) p_{1/2}(x'-x) 1_{B_1}(x') dx dx'`. -/
@[expose] noncomputable def ballLaw : Measure (Plane × Plane) :=
  ballConst⁻¹ • multiEnds unitDisk ballInd (1 / 2)

theorem ballLaw_isProb : IsProbabilityMeasure ballLaw := by
  constructor
  rw [ballLaw, Measure.smul_apply, smul_eq_mul, ← ballConst]
  exact ENNReal.inv_mul_cancel ballConst_ne_zero ballConst_ne_top

section Moments

variable (η : Mollifier) {d v : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}

/-- `ζ(B_1) = c · M^{[0,1/2]}_{0,1/2}[ω']`. -/
theorem ballMass_eq (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) (ω : Ω) :
    ballMass η d v ξ ω = ballConst *
      mass η d v ξ (Icc 0 (1 / 2)) 0 (1 / 2) (ProbabilityTheory.Kernel.const Ω ballLaw) ω := by
  have hg : Measurable fun w : Plane × Plane => unitDisk w.1 * ballInd w.2 :=
    (measurable_unitDisk.comp measurable_fst).mul (measurable_ballInd.comp measurable_snd)
  have h := mass_withDensity η hξ hd hv (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) (1 / 2))) 0 (1 / 2) hg ω
  rw [sub_zero] at h
  have hsm : mass η d v ξ (Icc 0 (1 / 2)) 0 (1 / 2) (ProbabilityTheory.Kernel.const Ω ballLaw) ω =
      ballConst⁻¹ * mass η d v ξ (Icc 0 (1 / 2)) 0 (1 / 2)
        (ProbabilityTheory.Kernel.const Ω (multiEnds unitDisk ballInd (1 / 2))) ω := by
    simp only [mass, ProbabilityTheory.Kernel.const_apply, ballLaw, lintegral_smul_measure,
      smul_eq_mul]
  rw [hsm, ← mul_assoc, ENNReal.mul_inv_cancel ballConst_ne_zero ballConst_ne_top, one_mul]
  rw [multiEnds, h, ballMass, lintegral_kernelFlow η hξ hd hv (by norm_num) hg ω]

/-- **Step 3 of the proof of Lemma 6.2**: `E[ζ(B_1)^{-p}] ≤ C(p)`. -/
theorem ballMass_negMoment (p : ℝ) (hp : 0 < p) : ∃ C : ℝ, 0 < C ∧
    ∀ v : ℝ, 0 < v → v ≤ 1 → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
      ∫⁻ ω, ballMass η (refCutoff v) v ξ ω ^ (-p) ∂P ≤ ENNReal.ofReal C := by
  obtain ⟨Cp, hCp, hinv⟩ := KPZ.moments_partInverse p hp
  obtain ⟨C3, hC3, hcube⟩ := LimitProps.cube_lintegral_kernelFlow_le η
  set K₀ : ℝ≥0∞ := ((∫⁻ x, unitDisk x ^ 2) * ∫⁻ y, ballInd y ^ 2) ^ (3 / 2 : ℝ) with hK₀
  have hK₀ : K₀ ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top ?_ ?_)
    · refine ne_top_of_le_ne_top (b := ENNReal.ofReal (Real.pi⁻¹) * ∫⁻ x, unitDisk x)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_) ?_
      · rw [show (∫⁻ x, unitDisk x) = 1 from lintegral_uniformDisk one_pos]
        exact ENNReal.one_ne_top
      · rw [← lintegral_const_mul _ measurable_unitDisk]
        refine lintegral_mono fun x => ?_
        rw [sq]
        gcongr
        unfold unitDisk uniformDisk
        refine ENNReal.ofReal_le_ofReal ?_
        by_cases hx : x ∈ Metric.closedBall (0 : Plane) 1 <;> simp [hx, Real.pi_pos.le]
    · refine ne_top_of_le_ne_top (b := volume (Metric.closedBall (0 : Plane) 1))
        measure_closedBall_lt_top.ne ?_
      rw [← lintegral_indicator_one Metric.isClosed_closedBall.measurableSet]
      refine lintegral_mono fun y => ?_
      unfold ballInd
      by_cases hy : y ∈ Metric.closedBall (0 : Plane) 1 <;> simp [hy]
  set c := ballConst
  set K : ℝ≥0∞ := c ^ (-p) * (ENNReal.ofReal Cp *
    (1 + c⁻¹ ^ 3 * (ENNReal.ofReal (Real.exp (C3 * (1 / 2 - 0))) * K₀)) ^ Cp) with hKdef
  have hcp : c ^ (-p) ≠ ⊤ := ENNReal.rpow_ne_top_of_ne_zero ballConst_ne_zero ballConst_ne_top
  have hK : K ≠ ⊤ := by
    refine ENNReal.mul_ne_top hcp (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hCp.le (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ?_⟩)))
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 ballConst_ne_zero))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK₀)
  refine ⟨K.toReal + 1, by positivity, fun v hv hv1 Ω _ P _ ξ hξ => ?_⟩
  have hd : 0 < refCutoff v := Real.exp_pos _
  have hwn := hξ.toIsWhiteNoise
  have hμ : IsProbabilityMeasure ballLaw := ballLaw_isProb
  set M := mass η (refCutoff v) v ξ (Icc 0 (1 / 2)) 0 (1 / 2)
    (ProbabilityTheory.Kernel.const Ω ballLaw) with hM
  have hMpos : ∀ ω, 0 < M ω := (Foundations.massMeanOne η (refCutoff v) v ⊤ hd hv.le le_top
    Ω P ξ hwn (Icc 0 (1 / 2)) measurableSet_Icc 0 (1 / 2) (by norm_num) ballLaw hμ).1
  have hMm : Measurable M := ((Foundations.measurability η (refCutoff v) v ⊤ hd hv.le le_top
    Ω P ξ hwn 0 (1 / 2) (by norm_num)).2 (Icc 0 (1 / 2)) measurableSet_Icc).2.2 ballLaw hμ |>.1
  have hW : ∀ ω, Measurable fun X => weight η (refCutoff v) v ξ (Icc 0 (1 / 2) ∩ Icc 0 (1 / 2))
      X ω := fun ω =>
    Foundations.Measurability.measurable_weight_path η hd hv.le ENNReal.zero_lt_top
      hwn.measurable_uncurry (measurableSet_Icc.inter measurableSet_Icc)
      ((Metric.isBounded_Icc 0 (1 / 2)).subset inter_subset_left) ω
  have hlaw := PeriodicComparison.mass_const_eq_lawMass (η := η) (d := refCutoff v) (v := v)
    (ξ := ξ) (I := Icc 0 (1 / 2)) (s := 0) (t := 1 / 2) ballLaw hW
  -- inverse moment of `M`
  have hinvM : ∫⁻ ω, M ω ^ (-p) ∂P ≤ ENNReal.ofReal Cp * (∫⁻ ω, M ω ^ (2 : ℝ) ∂P) ^ Cp := by
    rw [hM, hlaw]
    exact hinv η (refCutoff v) v ⊤ hd hv le_top Ω P ξ hξ (Icc 0 (1 / 2)) 0 (1 / 2)
      (by norm_num) measurableSet_Icc _ inferInstance
  -- third moment of `M`
  have hball := fun ω => ballMass_eq η hwn hd hv.le ω
  have hcube' := hcube v hv hv1 Ω P ξ hξ 0 (1 / 2) (by norm_num) unitDisk ballInd
    measurable_unitDisk measurable_ballInd (by
      rw [sub_zero]
      exact ballConst_ne_top)
  have hM3 : ∫⁻ ω, M ω ^ 3 ∂P ≤
      c⁻¹ ^ 3 * (ENNReal.ofReal (Real.exp (C3 * (1 / 2 - 0))) * K₀) := by
    have e : ∀ ω, M ω ^ 3 = c⁻¹ ^ 3 * ballMass η (refCutoff v) v ξ ω ^ 3 := by
      intro ω
      rw [hball ω, mul_pow, ← mul_assoc, ← mul_pow,
        ENNReal.inv_mul_cancel ballConst_ne_zero ballConst_ne_top, one_pow, one_mul]
    simp_rw [e]
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 ballConst_ne_zero))]
    gcongr
    exact hcube'
  have hM2 : ∫⁻ ω, M ω ^ (2 : ℝ) ∂P ≤
      1 + c⁻¹ ^ 3 * (ENNReal.ofReal (Real.exp (C3 * (1 / 2 - 0))) * K₀) := by
    have hpt : ∀ ω, M ω ^ (2 : ℝ) ≤ 1 + M ω ^ 3 := by
      intro ω
      rw [ENNReal.rpow_two]
      rcases le_total (M ω) 1 with h | h
      · exact (pow_le_one₀ bot_le h).trans le_self_add
      · exact (pow_le_pow_right₀ h (by norm_num : 2 ≤ 3)).trans le_add_self
    calc ∫⁻ ω, M ω ^ (2 : ℝ) ∂P ≤ ∫⁻ ω, (1 + M ω ^ 3) ∂P := lintegral_mono hpt
      _ = 1 + ∫⁻ ω, M ω ^ 3 ∂P := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ _ := by gcongr
  -- conclusion
  have e2 : ∀ ω, ballMass η (refCutoff v) v ξ ω ^ (-p) = c ^ (-p) * M ω ^ (-p) := fun ω => by
    rw [hball ω, ENNReal.mul_rpow_of_ne_zero ballConst_ne_zero (hMpos ω).ne']
  simp_rw [e2]
  rw [lintegral_const_mul _ (hMm.pow_const _)]
  calc c ^ (-p) * ∫⁻ ω, M ω ^ (-p) ∂P ≤ K := by
        rw [hKdef]
        gcongr
        exact hinvM.trans (by gcongr)
    _ = ENNReal.ofReal K.toReal := (ENNReal.ofReal_toReal hK).symm
    _ ≤ ENNReal.ofReal (K.toReal + 1) := ENNReal.ofReal_le_ofReal (by linarith)

end Moments

end KPZ.SHF.DiskMassProof
