module

public import KPZ.Proofs.SHF.TheoremE.KernelPiece
public import KPZ.Proofs.SHF.TheoremE.NZero
import KPZ.Proofs.SHF.Polymer.CM1.Limit
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Theorem E(a), Step 1: `N^{*,ς}(1) → K^{θ_*,1}_{0,T}(0,0)` at the limit point

Source: `paper-shf/sections/07-polymer.tex:13` ((CM1)), `07:17` ("By (CM3) and (CM2) the numerator of
the polymer has the total mass `∬ p_b(x) p_b(y) Z^θ_{b,T-b}(dx,dy) = K^{θ,b}_{0,T}(0,0)`") and `07:51`
("`N^*(1) = K^{θ_*,1}_{0,T}(0,0) > 0`").

Clark–Mian's (CM2), (CM3) are not available for limit points. We prove the identity
directly, along the sequence that defines the reference limit point `Z₀`: by Lemma 7.1 jointly for
the gap integral `N^ς(1)` at the times `t` and for the kernel (the gap integral with the one interval
`[1, T-1]`; `fddTendsto_gapIntegralSigma`), Fatou under convergence in law and (e.N.junction) for
`ψ = 1` (`lintegral_sq_polymer_sub_le`, with `N^0(1) = K^1_{0,T}(0,0)`):
`E[(N^{*,ς}(1) - K^{θ_*,1}_{0,T}(0,0))²] ≤ B(ς) → 0` (`lintegral_sq_gap_sub_kernel_le`), hence the
convergence in probability (`tendstoInMeasure_gap_kernel`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

namespace KPZ.SHF.TheoremEProof

open PolymerProof PolymerProof.CM1

/-- The gap index of `(t, ς, ψ)`. -/
@[expose] public noncomputable def gapIdx {m : ℕ} {t : Fin (m + 2) → ℝ} (hmono : StrictMono t)
    {ς : ℝ} (hς : 0 < ς) (hgap : ∀ i : Fin (m + 1), ς < t i.succ - t i.castSucc)
    (ψ : (Fin (m + 2) → Plane) →ᵇ ℝ) : GapIndex :=
  ⟨m, ⟨t, hmono⟩, ⟨⟨ς, hς, hgap⟩, ψ⟩⟩

/-- The constant test `1`. -/
@[expose] public noncomputable def oneTest (m : ℕ) : (Fin (m + 2) → Plane) →ᵇ ℝ :=
  BoundedContinuousFunction.const _ 1

/-- **`N^{*,ς}(1)` is close to the kernel of the limit point in `L²`**: along the sequence of a
reference limit point, `E[(N^{*,ς}(1) - K^{Z₀,1}_{0,T}(0,0))²] ≤ B(ς)`, for times
`1 = t_0 < … < t_{m+1} = T - 1` with `m ≥ 1` and gaps at least `Δ₀`, `0 < ς ≤ min(2Δ₀/3, 2)`. -/
public theorem lintegral_sq_gap_sub_kernel_le (η : Mollifier) : ∃ C : ℝ, 0 < C ∧
    ∀ (v : ℕ → ℝ), (∀ k, 0 < v k) → Tendsto v atTop (𝓝 0) →
    ∀ (N : NoiseSequence) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (Z₀ : Flow Ω), IsRefLimitPoint η P Z₀ →
      FlowTendsto N.P (fun k => kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) P Z₀ →
    ∀ (T : ℝ), 2 < T → ∀ (m : ℕ), 1 ≤ m →
    ∀ (t : Fin (m + 2) → ℝ), StrictMono t → t 0 = 1 → t (Fin.last (m + 1)) = T - 1 →
    ∀ (Δ₀ : ℝ), 0 < Δ₀ → (∀ i : Fin (m + 1), Δ₀ ≤ t i.succ - t i.castSucc) →
    ∀ ς : ℝ, 0 < ς → ς ≤ 2 * Δ₀ / 3 → ς ≤ 2 →
      ∫⁻ ω, ENNReal.ofReal ((gapIntegral Z₀ 1 ς t (oneTest m) ω -
          (flowKernel Z₀ 1 0 T 0 0 ω).toReal) ^ 2) ∂P ≤
        ENNReal.ofReal (junctionBound C 1 m (T - 2) ς ‖oneTest m‖) := by
  obtain ⟨C, hC, hJ⟩ := lintegral_sq_polymer_sub_le η
  refine ⟨C, hC, ?_⟩
  intro v hv hv0 N Ω _ P _ Z₀ hZ₀ hflow T hT m hm t hmono ht0 htl Δ₀ hΔ hgapΔ ς hς hς1 hς2
  have hh : (1 : ℝ) ≤ T - 1 := by linarith
  have hgap : ∀ i : Fin (m + 1), ς < t i.succ - t i.castSucc := fun i => by linarith [hgapΔ i]
  let j : Fin 2 → GapIndex := ![gapIdx hmono hς hgap (oneTest m), kernelIndex hT]
  have hlaw := fddTendsto_gapIntegralSigma (d := fun k => refCutoff (v k))
    (fun k => Real.exp_pos _) (fun k => (hv k).le) hflow hZ₀.1 one_pos 2 j
  have hf : Continuous fun y : Fin 2 → ℝ => (y 0 - y 1) ^ 2 := by fun_prop
  have hfat := lintegral_le_liminf_of_tendsto' hlaw hf (fun y => sq_nonneg _)
  have hl : ∀ ω, gapIntegralSigma Z₀ 1 (j 0) ω = gapIntegral Z₀ 1 ς t (oneTest m) ω :=
    fun ω => rfl
  have hk : ∀ ω, gapIntegralSigma Z₀ 1 (j 1) ω = (flowKernel Z₀ 1 0 T 0 0 ω).toReal :=
    fun ω => by rw [show j 1 = kernelIndex hT from rfl, gapIntegralSigma_kernelIndex Z₀ hT ω]
  simp only [hl, hk] at hfat
  refine hfat.trans (liminf_le_of_frequently_le' (Eventually.frequently ?_))
  filter_upwards [hv0.eventually (gt_mem_nhds zero_lt_one)] with k hk1
  have hbound := hJ (v k) (hv k) hk1.le (N.Ω k) (N.P k) (N.ξ k) (N.white k) T hT hh m hm t hmono
    ht0 htl Δ₀ hΔ hgapΔ ς hς hς1 hς2 (oneTest m) (fun x => by simp [oneTest])
  refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) hbound
  have h0 : gapIntegralSigma (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) 1 (j 0) ω =
      gapIntegral (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) 1 ς t (oneTest m) ω := rfl
  have h1 : gapIntegralSigma (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) 1 (j 1) ω =
      heatKernel T 0 * (twoEndedMass η (refCutoff (v k)) (v k) (N.ξ k) 0 T 0 0 ω).toReal := by
    rw [show j 1 = kernelIndex hT from rfl, gapIntegralSigma_kernelIndex]
    exact (kernel_eq_flowKernel η (d := refCutoff (v k)) (Real.exp_pos _) (hv k).le
      (N.white k).toIsWhiteNoise hT ω).symm
  simp only [h0, h1]
  have hone : ∫ X, (oneTest m) (fun i => evalPath hh X (t i))
      ∂(mollifiedPolymer η (v k) (N.ξ k) T ω : Measure (PathOn 1 (T - 1))) = 1 := by
    simp [oneTest]
  rw [hone, mul_one]
  congr 1
  ring

end KPZ.SHF.TheoremEProof
