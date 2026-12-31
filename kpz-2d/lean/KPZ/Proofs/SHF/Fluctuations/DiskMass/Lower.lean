module

public import KPZ.Defs.SHF.FreeEnergy
public import KPZ.Statements.Foundations.Products
public import KPZ.Proofs.SHF.Fluctuations.DiskMass.Basic
public import KPZ.Proofs.SHF.Fluctuations.DiskMass.Sets
public import KPZ.Proofs.SHF.Fluctuations.DiskMass.Ball
import KPZ.Proofs.SHF.Fluctuations.DiskMass.Compose
import KPZ.Proofs.SHF.Fluctuations.DiskMass.HeatStart
import KPZ.Proofs.Common.GaussianKernels
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Step 4 of the proof of Lemma 6.2 of the SHF paper: the pathwise lower bound

Source: `paper-shf/sections/06-fluctuations.tex:132-137`: "For `x',y' ∈ B_1` we have
`G_{1/2,T}(x',y') ≥ γT - 2Σ'A` and `p_{T-1/2}(y'-x') ≥ (2πeT)⁻¹`. So
`Π ≥ (2eT)⁻¹ e^{γT - 2Σ'A}` on `B_1`, and by (e.ball.lower)
`D_T(1) ≥ log Ξ + log Ξ' + log ζ(B_1) - log(2eT) + γT - 2Σ'A`."

* `pi_lower`: if `G_{1/2,T} ≥ c` on `B_1 × B_1`, then `∫ Π^{[3/2,T-1]}_{1/2,T}(z,y) dy ≥ (2eT)⁻¹e^c`
  for `z ∈ B_1`.
* `ballMass_eq_iter`: `ζ(B_1) = ∫ 𝒰_1(x) ∫ Π^{[0,1/2]}_{0,1/2}(x,z) 1_{B_1}(z) dz dx`.
* `mass_remSet2_ge`: almost surely, if `Π ≥ L` on `B_1`, then `M^{remSet2 T}_{0,T+1} ≥ L ζ(B_1)`
  (the composition at time `1/2`, `mass_compose`, and `lintegral_remSet2`).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.SHF.DiskMassProof

variable (η : Mollifier) {d v : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}

/-- `p_{T-1/2}(y - z) ≥ (2πT)⁻¹ e⁻¹` for `|y - z| ≤ 2` and `T ≥ 3`. -/
theorem heatKernel_ge_of_near {T : ℝ} (hT : 3 ≤ T) {u : Plane} (hu : ‖u‖ ≤ 2) :
    (2 * Real.pi * T)⁻¹ * Real.exp (-1) ≤ heatKernel (T - 1 / 2) u := by
  unfold heatKernel
  have hπ : 0 < Real.pi := Real.pi_pos
  have ht : 0 < T - 1 / 2 := by linarith
  refine mul_le_mul (inv_anti₀ (by positivity) (by nlinarith)) ?_ (Real.exp_pos _).le
    (by positivity)
  refine Real.exp_le_exp.2 ?_
  rw [le_div_iff₀ (by positivity)]
  nlinarith [norm_nonneg u]

omit [IsProbabilityMeasure P] in
/-- **`Π ≥ (2eT)⁻¹ e^c` on `B_1`.** -/
theorem pi_lower {T : ℝ} (hT : 3 ≤ T) {G : Plane → Plane → ℝ} {c : ℝ} {ω : Ω}
    (hM : ∀ x y, twoEndedMass η d v ξ (1 / 2) T x y ω = ENNReal.ofReal (Real.exp (G x y)))
    (hG : ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → c ≤ G x y) {z : Plane} (hz : ‖z‖ ≤ 1) :
    ENNReal.ofReal ((2 * Real.exp 1 * T)⁻¹ * Real.exp c) ≤
      ∫⁻ y, transitionKernel η d v ξ (Icc (3 / 2) (T - 1)) (1 / 2) T z y ω := by
  set B := Metric.closedBall (0 : Plane) 1
  have hpos : ∀ y : Plane, 0 ≤ heatKernel (T - 1 / 2) (y - z) := fun y => by
    unfold heatKernel
    have : 0 < T - 1 / 2 := by linarith
    positivity
  have e : ∀ y, transitionKernel η d v ξ (Icc (3 / 2) (T - 1)) (1 / 2) T z y ω =
      ENNReal.ofReal (heatKernel (T - 1 / 2) (y - z) * Real.exp (G z y)) := by
    intro y
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, ← heat_mul_twoEndedMass, hM,
      ENNReal.ofReal_mul (hpos y)]
  simp_rw [e]
  have hpt : ∀ y ∈ B, ENNReal.ofReal ((2 * Real.pi * T)⁻¹ * Real.exp (-1) * Real.exp c) ≤
      ENNReal.ofReal (heatKernel (T - 1 / 2) (y - z) * Real.exp (G z y)) := by
    intro y hy
    have hy' : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.1 hy
    refine ENNReal.ofReal_le_ofReal (mul_le_mul ?_ ?_ (Real.exp_pos _).le
      (hpos y))
    · exact heatKernel_ge_of_near hT ((norm_sub_le _ _).trans (by linarith))
    · exact Real.exp_le_exp.2 (hG z y hz hy')
  calc ENNReal.ofReal ((2 * Real.exp 1 * T)⁻¹ * Real.exp c)
      = ∫⁻ _ in B, ENNReal.ofReal ((2 * Real.pi * T)⁻¹ * Real.exp (-1) * Real.exp c) := by
        rw [setLIntegral_const, EuclideanSpace.volume_closedBall_fin_two, ENNReal.ofReal_one,
          one_pow, one_mul, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Real.exp_neg]
        have hπ : Real.pi ≠ 0 := Real.pi_pos.ne'
        have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
        have hT0 : T ≠ 0 := by positivity
        field_simp
    _ ≤ ∫⁻ y in B, ENNReal.ofReal (heatKernel (T - 1 / 2) (y - z) * Real.exp (G z y)) :=
        setLIntegral_mono' Metric.isClosed_closedBall.measurableSet hpt
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- `ζ(B_1) = ∫ 𝒰_1(x) ∫ Π^{[0,1/2]}_{0,1/2}(x,z) 1_{B_1}(z) dz dx`. -/
theorem ballMass_eq_iter (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) (ω : Ω) :
    ballMass η d v ξ ω = ∫⁻ x, unitDisk x *
      ∫⁻ z, transitionKernel η d v ξ (Icc 0 (1 / 2)) 0 (1 / 2) x z ω * ballInd z := by
  have hg : Measurable fun w : Plane × Plane => unitDisk w.1 * ballInd w.2 :=
    (measurable_unitDisk.comp measurable_fst).mul (measurable_ballInd.comp measurable_snd)
  have hK := measurable_transitionKernel η hξ hd hv
    (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) (1 / 2))) (by norm_num : (0 : ℝ) < 1 / 2) ω
  have hgK : Measurable fun w : Plane × Plane => unitDisk w.1 * ballInd w.2 *
      transitionKernel η d v ξ (Icc 0 (1 / 2)) 0 (1 / 2) w.1 w.2 ω := hg.mul hK
  rw [ballMass, lintegral_kernelFlow η hξ hd hv (by norm_num) hg ω, Measure.volume_eq_prod,
    lintegral_prod _ hgK.aemeasurable]
  refine lintegral_congr fun x => ?_
  have hKx : Measurable fun z : Plane =>
      transitionKernel η d v ξ (Icc 0 (1 / 2)) 0 (1 / 2) x z ω * ballInd z :=
    (hK.comp (f := fun z : Plane => (x, z)) (measurable_const.prodMk measurable_id)).mul
      measurable_ballInd
  rw [← lintegral_const_mul _ hKx]
  refine lintegral_congr fun z => ?_
  change unitDisk x * ballInd z * _ = _
  ring

/-- **The lower bound by `ζ(B_1)`**: almost surely, if `∫ Π^{[3/2,T-1]}_{1/2,T}(z,y) dy ≥ L` for
`z ∈ B_1`, then `M^{remSet2 T}_{0,T+1}[𝒰_1 p_{T+1}] ≥ L ζ(B_1)`. -/
theorem mass_remSet2_ge (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) {T : ℝ}
    (hT : 3 ≤ T) :
    ∀ᵐ ω ∂P, ∀ L : ℝ≥0∞, (∀ z : Plane, ‖z‖ ≤ 1 →
        L ≤ ∫⁻ y, transitionKernel η d v ξ (Icc (3 / 2) (T - 1)) (1 / 2) T z y ω) →
      L * ballMass η d v ξ ω ≤ mass η d v ξ (remSet2 T) 0 (T + 1)
        (ProbabilityTheory.Kernel.const Ω (diskLaw 1 (T + 1))) ω := by
  have hc := mass_compose η hξ hd hv (measurableSet_remSet2 T) (by norm_num : (0 : ℝ) < 1 / 2)
    (by linarith : (1 / 2 : ℝ) < T + 1) (remSet2_inter_start hT) measurable_unitDisk
  filter_upwards [hc] with ω hω L hL
  have e : diskLaw 1 (T + 1) = (volume : Measure (Plane × Plane)).withDensity
      fun w => unitDisk w.1 * ENNReal.ofReal (heatKernel (T + 1 - 0) (w.2 - w.1)) := by
    rw [diskLaw, sub_zero]
    rfl
  rw [e, hω, ballMass_eq_iter η hξ hd hv ω]
  refine (lintegral_const_mul_le _ _).trans (lintegral_mono fun x => ?_)
  rw [← mul_assoc, mul_comm L, mul_assoc]
  gcongr
  refine (lintegral_const_mul_le _ _).trans (lintegral_mono fun z => ?_)
  rw [mul_comm L, mul_assoc]
  gcongr
  rw [lintegral_remSet2 η hξ hd hv hT z ω]
  unfold ballInd
  by_cases hz : z ∈ Metric.closedBall (0 : Plane) 1
  · rw [indicator_of_mem hz, Pi.one_apply, one_mul]
    exact hL z (mem_closedBall_zero_iff.1 hz)
  · rw [indicator_of_notMem hz, zero_mul]
    exact bot_le

end KPZ.SHF.DiskMassProof
