module

public import KPZ.Proofs.SHF.TheoremE.JointGaps
import KPZ.Proofs.SHF.KernelLimit.FunctionsForms
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Theorem E(a), Step 1: the kernel as a gap integral with one interval

Source: `paper-shf/sections/07-polymer.tex:23-28` (`N^0(1) = K^1_{0,T}(0,0)` in (e.N)) and
`07:51` (`N^*(1) = K^{θ_*,1}_{0,T}(0,0)`).

For a flow `Z` and `T > 2`, the smoothed kernel `K^{Z,1}_{0,T}(0,0) = ∬ p_1(x) p_1(y) Z_{1,T-1}(dx,dy)`
is the gap integral `Z^ς_{1,T-1}(p_1 ⊗ 1 ⊗ p_1)` for the one interval `[1, T-1]` (no junction,
so `ς` does not enter): `gapIntegralSigma_kernelIndex`. For the flow of the mollified equation it
is `p_T(0) e^{𝔉_{0,T}(0,0)}`, the kernel of `TheoremE.partLimit.Stmt` (`kernel_eq_flowKernel`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

namespace KPZ.SHF.TheoremEProof

/-- The two times `1 < T - 1`. -/
@[expose] public noncomputable def kernelTimes (T : ℝ) : Fin 2 → ℝ := ![1, T - 1]

public theorem kernelTimes_strictMono {T : ℝ} (hT : 2 < T) : StrictMono (kernelTimes T) :=
  Fin.strictMono_iff_lt_succ.2 fun i => by
    fin_cases i
    simp [kernelTimes]
    linarith

/-- The index of the kernel `K^1_{0,T}(0,0)` among the gap integrals: one interval `[1, T-1]`,
the test `ψ = 1` (and the irrelevant gap `(T-2)/2`). -/
@[expose] public noncomputable def kernelIndex {T : ℝ} (hT : 2 < T) : GapIndex :=
  ⟨0, ⟨kernelTimes T, kernelTimes_strictMono hT⟩,
    ⟨⟨(T - 2) / 2, by linarith, fun i => by
      fin_cases i
      simp [kernelTimes]
      linarith⟩, BoundedContinuousFunction.const _ 1⟩⟩

theorem heatKernel_neg' (b : ℝ) (x : Plane) : heatKernel b (-x) = heatKernel b x := by
  simp only [heatKernel, norm_neg]

theorem heatKernel_nonneg' {b : ℝ} (hb : 0 ≤ b) (x : Plane) : 0 ≤ heatKernel b x := by
  unfold heatKernel
  positivity

/-- The gap integral with one interval and `ψ = 1`: `∬ p_1(x) p_1(y) Z_{t_0,t_1}(dx,dy)`. -/
theorem gapIntegral_one_interval {Ω : Type*} (Z : Flow Ω) (t : Fin 2 → ℝ) (ς : ℝ) (ω : Ω) :
    gapIntegral Z 1 ς t (fun _ => 1) ω =
      ∫ x, heatKernel 1 x.1 * heatKernel 1 x.2 ∂(Z (t 0) (t 1) ω) := by
  have hpi : gapPieces Z ς t ω = Measure.pi fun _ : Fin 1 => Z (t 0) (t 1) ω := by
    unfold gapPieces
    congr 1
    funext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  have hmp := (measurePreserving_funUnique (Z (t 0) (t 1) ω) (Fin 1)).symm
  rw [gapIntegral, hpi]
  refine Eq.trans (b := ∫ y : Plane × Plane, (fun z : Fin 1 → Plane × Plane =>
      heatKernel 1 (gapPositions (m := 0) z 0) * 1 * heatKernel 1 (gapPositions (m := 0) z
        (Fin.last 1)) * ∏ i : Fin 0, heatKernel ς ((z i.succ).1 - (z i.castSucc).2))
      ((MeasurableEquiv.funUnique (Fin 1) (Plane × Plane)).symm y) ∂Z (t 0) (t 1) ω) ?_ ?_
  · exact (hmp.integral_comp' _).symm
  · congr 1
    funext x
    simp [gapPositions, MeasurableEquiv.funUnique]

/-- **The kernel is the gap integral with one interval**, at every sample point and for every
flow: `K^{Z,1}_{0,T}(0,0) = Z^ς_{1,T-1}(p_1 ⊗ 1 ⊗ p_1)`. -/
public theorem gapIntegralSigma_kernelIndex {Ω : Type*} (Z : Flow Ω) {T : ℝ} (hT : 2 < T)
    (ω : Ω) : gapIntegralSigma Z 1 (kernelIndex hT) ω = (flowKernel Z 1 0 T 0 0 ω).toReal := by
  have h1 : gapIntegralSigma Z 1 (kernelIndex hT) ω =
      gapIntegral Z 1 ((T - 2) / 2) (kernelTimes T) (fun _ => 1) ω := rfl
  have hcond : (0 : ℝ) + 2 * 1 < T := by linarith
  rw [h1, gapIntegral_one_interval, flowKernel, ite_eq_left hcond, zero_add]
  rw [integral_eq_lintegral_of_nonneg_ae]
  · congr 1
    refine lintegral_congr fun z => ?_
    simp [heatKernel_neg']
  · exact Eventually.of_forall fun z =>
      mul_nonneg (heatKernel_nonneg' zero_le_one _) (heatKernel_nonneg' zero_le_one _)
  · exact (by unfold heatKernel; fun_prop : Continuous fun x : Plane × Plane =>
      heatKernel 1 x.1 * heatKernel 1 x.2).aestronglyMeasurable

/-- **The kernel of the mollified equation** (`TheoremE.partLimit.Stmt`): `p_T(0) e^{𝔉_{0,T}(0,0)}`
is the smoothed kernel `K^{𝒵,1}_{0,T}(0,0)` of its flow, at every sample point. -/
public theorem kernel_eq_flowKernel (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P) {T : ℝ} (hT : 2 < T) (ω : Ω) :
    heatKernel T 0 * (twoEndedMass η d v ξ 0 T 0 0 ω).toReal =
      (flowKernel (kernelFlow η d v ξ) 1 0 T 0 0 ω).toReal := by
  rw [flowKernel_kernelFlow η hd hv le_top hξ one_pos (by linarith) 0 0 ω, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (heatKernel_nonneg' (by linarith) _), twoEndedMass, sub_zero, sub_zero,
    zero_add]

end KPZ.SHF.TheoremEProof
