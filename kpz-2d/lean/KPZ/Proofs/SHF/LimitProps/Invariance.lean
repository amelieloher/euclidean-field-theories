module

public import KPZ.Statements.SHF.Setting
import KPZ.Proofs.SHF.LimitProps.Law
import KPZ.Proofs.SHF.LimitProps.Pathwise
import KPZ.Proofs.SHF.Units.Law
import KPZ.Proofs.Foundations.Maps.SpaceTimeMaps
import KPZ.Proofs.Foundations.Maps.MapNoise
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.ContinuousMap.CocompactMap

/-!
# Invariance of the law of a limit point (SHF paper, (T3))

Proof of `KPZ.SHF.LimitInvariance.Stmt` (`paper-shf/sections/02-setting.tex:32`, `:69-73`).

For each flow `W`, the pairings of `translate τ e W` and of `reverse W` are pairings of `W` at
transformed tests (`flowPairings_translate`, `flowPairings_reverse`). So along the sequence of
kernels `𝒵^{(k)}` that converges to the limit point `Z`, the transformed kernels converge to the
transformed `Z`. At every `k` the transformed kernel is the kernel of the image noise
(`LimitProps.kernelFlow_translate`, `LimitProps.kernelFlow_reverse`), a white noise, so it has
the finite-dimensional laws of `𝒵^{(k)}` (`Units.sameFddLaw_kernelFlow`); the limits in law then
agree (`LimitProps.sameFddLaw_of_fddTendsto`).
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal CompactlySupported

namespace KPZ.SHF.LimitProps

/-- The test moved by a translation. -/
noncomputable def translateTest (τ : ℝ) (e : Plane) (q : FlowTest) : FlowTest :=
  ⟨(q.1.1 + τ, q.1.2.1 + τ,
    q.1.2.2.comp (Homeomorph.subRight ((e, e) : Plane × Plane)).toCocompactMap),
    by have := q.2; dsimp only; linarith⟩

/-- The test moved by the reversal of time. -/
noncomputable def reverseTest (q : FlowTest) : FlowTest :=
  ⟨(-q.1.2.1, -q.1.1,
    q.1.2.2.comp (Homeomorph.prodComm Plane Plane).toCocompactMap),
    by have := q.2; dsimp only; linarith⟩

/-- The pairings of a translated flow. -/
theorem flowPairings_translate {Ω : Type*} (W : Flow Ω) (τ : ℝ) (e : Plane) :
    flowPairings (translate τ e W) = fun q ω => flowPairings W (translateTest τ e q) ω := by
  funext q ω
  have hφ : Measurable fun z : Plane × Plane => (z.1 - e, z.2 - e) := by fun_prop
  rw [flowPairings, pairing, translate,
    integral_map hφ.aemeasurable (map_continuous q.1.2.2).aestronglyMeasurable]
  rfl

/-- The pairings of a reversed flow. -/
theorem flowPairings_reverse {Ω : Type*} (W : Flow Ω) :
    flowPairings (reverse W) = fun q ω => flowPairings W (reverseTest q) ω := by
  funext q ω
  rw [flowPairings, pairing, reverse,
    integral_map measurable_swap.aemeasurable (map_continuous q.1.2.2).aestronglyMeasurable]
  rfl

/-- The image noises of a white noise under measure-preserving maps of the plane. -/
theorem isWhiteNoise_map {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P) {S : ℝ × Plane → ℝ × Plane}
    (hS : Measurable S) (hmap : (spaceTimeMeasure ⊤).map S = spaceTimeMeasure ⊤) :
    IsWhiteNoise ⊤ (mapNoise (l' := ⊤) S 1 ξ) P := by
  refine (mapNoise_isWhiteNoise ⊤ ⊤ S 1 hS one_ne_zero ?_ Ω P ξ hξ).1
  rw [hmap, one_pow, inv_one, ENNReal.ofReal_one, one_smul]

/-- At every `k`, the translated kernels have the laws of the kernels. -/
theorem sameFddLaw_translate (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsWhiteNoise ⊤ ξ P) (τ : ℝ) (e : Plane) :
    SameFddLaw P (flowPairings (translate τ e (kernelFlow η d v ξ)))
      P (flowPairings (kernelFlow η d v ξ)) := by
  obtain ⟨hm, hmap⟩ := (spaceTimeMaps ⊤ (by simp)).1 (-τ) (fun _ => -e) measurable_const
  have hξ' := isWhiteNoise_map hξ hm hmap
  have e₁ : flowPairings (translate τ e (kernelFlow η d v ξ)) =
      flowPairings (kernelFlow η d v (shiftNoise' τ e ξ)) := by
    funext q ω
    simp only [flowPairings, pairing, kernelFlow_translate η hd hv]
  rw [e₁]
  exact Units.sameFddLaw_kernelFlow η hd hv hξ' hξ (fun q : FlowTest => q.1.1)
    (fun q => q.1.2.1) (fun q => q.1.2.2) (fun q => (map_continuous q.1.2.2).stronglyMeasurable)

/-- At every `k`, the reversed kernels have the laws of the kernels. -/
theorem sameFddLaw_reverse (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsWhiteNoise ⊤ ξ P) :
    SameFddLaw P (flowPairings (reverse (kernelFlow η d v ξ)))
      P (flowPairings (kernelFlow η d v ξ)) := by
  obtain ⟨hm, hmap⟩ := (spaceTimeMaps ⊤ (by simp)).2.1
  have hξ' := isWhiteNoise_map hξ hm hmap
  have e₁ : flowPairings (reverse (kernelFlow η d v ξ)) =
      flowPairings (kernelFlow η d v (reverseNoise ξ)) := by
    funext q ω
    simp only [flowPairings, pairing, kernelFlow_reverse η hd hv ξ q.2]
  rw [e₁]
  exact Units.sameFddLaw_kernelFlow η hd hv hξ' hξ (fun q : FlowTest => q.1.1)
    (fun q => q.1.2.1) (fun q => q.1.2.2) (fun q => (map_continuous q.1.2.2).stronglyMeasurable)

end KPZ.SHF.LimitProps

namespace KPZ.SHF

open LimitProps

/-- **Invariance of the law of a limit point** ((T3), `02-setting.tex:69-73`, and
`02-setting.tex:32`): under translations in time and space and under the reversal of time. -/
public theorem limitInvariance : LimitInvariance.Stmt := by
  intro η Ω _ P _ Z hZ
  obtain ⟨-, v, hv, -, N, hN⟩ := hZ
  have hd (k : ℕ) : 0 < refCutoff (v k) := Real.exp_pos _
  refine ⟨fun τ e => ?_, ?_⟩
  · refine sameFddLaw_of_fddTendsto (P := N.P)
      (X := fun k => flowPairings (translate τ e (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k))))
      (X' := fun k => flowPairings (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k))) ?_ hN
      fun k => sameFddLaw_translate η (hd k) (hv k).le (N.white k).toIsWhiteNoise τ e
    simp only [flowPairings_translate]
    exact fddTendsto_comp hN (translateTest τ e)
  · refine sameFddLaw_of_fddTendsto (P := N.P)
      (X := fun k => flowPairings (reverse (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k))))
      (X' := fun k => flowPairings (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k))) ?_ hN
      fun k => sameFddLaw_reverse η (hd k) (hv k).le (N.white k).toIsWhiteNoise
    simp only [flowPairings_reverse]
    exact fddTendsto_comp hN reverseTest

end KPZ.SHF
