module

public import KPZ.Defs.SHF.Kernels
public import KPZ.Defs.RandomMeasure.Carrier
import KPZ.Proofs.SHF.Modulus.Kernel
import KPZ.Proofs.SHF.Modulus.Smoothing
import KPZ.Proofs.Foundations.RandomMeasure.GeneralRandom
import KPZ.Proofs.Foundations.RandomMeasure.GeneralTests
import KPZ.Proofs.Foundations.RandomMeasure.GeneralBorel
import KPZ.Proofs.Foundations.RandomMeasure.VagueTopology

/-!
# The kernel flows of the mollified equation on a torus, as random measures

Facts used in Step 1 of the proof of Proposition 4.1 of the SHF paper
(`paper-shf/sections/04-stationary.tex:136`), for a white noise on `ℝ × 𝕋_l` of any side `l`
(the plane versions are in `KPZ.Proofs.SHF.LimitPoints.Coordinates`):
* `measurable_kernelFlow`: for `s < t` the flow `𝒵_{s,t}` is a measurable random measure;
* `lintegral_kernelFlow_apply`: `E 𝒵_{s,t}(A) = ∫_A p_{t-s}(y - x)`;
* `ae_locallyFinite`: `𝒵_{s,t}` is almost surely locally finite;
* `aemeasurable_integral`: the pairing of an almost surely locally finite random measure with a
  compactly supported continuous test is almost everywhere measurable (any locally compact
  second countable space).
-/

open MeasureTheory Set Filter
open scoped ENNReal CompactlySupported

namespace KPZ.SHF.StationaryProof

open KPZ.RandomMeasure KPZ.SHF.ModulusProof

/-- **Pairings of almost surely locally finite random measures are almost everywhere
measurable**, through the Radon-valued modification and the continuity of the vague pairing. -/
public theorem aemeasurable_integral {Ω X : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] {F : Ω → Measure X} (hF : Measurable F)
    (hlf : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (F ω)) (f : C_c(X, ℝ)) :
    AEMeasurable (fun ω => ∫ x, f x ∂(F ω)) P := by
  set K := vagueCompactExhaustion X
  have hM := measurable_radonValuedModification K F hF
  rw [← eval_eq_vague_borel] at hM
  refine ((continuous_vaguePairing f).measurable.comp hM).aemeasurable.congr ?_
  filter_upwards [ae_eq_radonValuedModification K P F hlf] with ω hω
  simp only [Function.comp_apply, vaguePairing, PositiveRadonMeasure.measure]
  rw [hω]

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
/-- The mass of a measurable set under `𝒵_{s,t}`. -/
public theorem kernelFlow_apply (s t : ℝ) {A : Set (Plane × Plane)} (hA : MeasurableSet A)
    (ω : Ω) : kernelFlow η d v ξ s t ω A =
      ∫⁻ z in A, transitionKernel η d v ξ (Icc s t) s t z.1 z.2 ω :=
  withDensity_apply _ hA

/-- For `s < t` the flow `𝒵_{s,t}` is a measurable random measure. -/
public theorem measurable_kernelFlow (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hξ : IsWhiteNoise l ξ P) {s t : ℝ} (hst : s < t) : Measurable (kernelFlow η d v ξ s t) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have h : (fun ω => kernelFlow η d v ξ s t ω A) =
      fun ω => ∫⁻ z in A, transitionKernel η d v ξ (Icc s t) s t z.1 z.2 ω :=
    funext fun ω => kernelFlow_apply s t hA ω
  rw [h]
  exact (measurable_swap_three (measurable_transitionKernel (η := η) (P := P) hd hv hdl hξ
    measurableSet_Icc hst)).lintegral_prod_right'

/-- `E 𝒵_{s,t}(A) = ∫_A p_{t-s}(y - x) dx dy`. -/
public theorem lintegral_kernelFlow_apply (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hξ : IsWhiteNoise l ξ P) {s t : ℝ} (hst : s < t)
    {A : Set (Plane × Plane)} (hA : MeasurableSet A) :
    ∫⁻ ω, kernelFlow η d v ξ s t ω A ∂P =
      ∫⁻ z in A, ENNReal.ofReal (heatKernel (t - s) (z.2 - z.1)) := by
  simp_rw [kernelFlow_apply s t hA]
  rw [lintegral_lintegral_swap]
  · refine setLIntegral_congr_fun hA fun z _ => ?_
    exact lintegral_transitionKernel hd hv hdl hξ measurableSet_Icc hst z.1 z.2
  · exact (measurable_swap_three (measurable_transitionKernel (η := η) (P := P) hd hv hdl hξ
      measurableSet_Icc hst)).aemeasurable

/-- The mean mass of a compact set is at most the volume of its first projection. -/
public theorem lintegral_kernelFlow_le (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hξ : IsWhiteNoise l ξ P) {s t : ℝ} (hst : s < t)
    {K : Set (Plane × Plane)} (hK : IsCompact K) :
    ∫⁻ ω, kernelFlow η d v ξ s t ω K ∂P ≤ volume (Prod.fst '' K) := by
  have hK₁ : MeasurableSet (Prod.fst '' K) := (hK.image continuous_fst).measurableSet
  rw [lintegral_kernelFlow_apply hd hv hdl hξ hst hK.measurableSet,
    ← lintegral_indicator hK.measurableSet]
  calc ∫⁻ z, K.indicator (fun z => ENNReal.ofReal (heatKernel (t - s) (z.2 - z.1))) z
      ≤ ∫⁻ z : Plane × Plane, (Prod.fst '' K).indicator (fun _ => (1 : ℝ≥0∞)) z.1 *
          ENNReal.ofReal (heatKernel (t - s) (z.2 - z.1)) := by
        refine lintegral_mono fun z => ?_
        by_cases hz : z ∈ K
        · rw [indicator_of_mem hz, indicator_of_mem (mem_image_of_mem _ hz), one_mul]
        · rw [indicator_of_notMem hz]
          exact bot_le
    _ = 1 * volume (Prod.fst '' K) := lintegral_indicator_fst hK₁ _ (sub_pos.2 hst)
    _ = volume (Prod.fst '' K) := one_mul _

/-- For `s < t` the flow `𝒵_{s,t}` is almost surely locally finite. -/
public theorem ae_locallyFinite (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hξ : IsWhiteNoise l ξ P) {s t : ℝ} (hst : s < t) :
    ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (kernelFlow η d v ξ s t ω) := by
  set K := vagueCompactExhaustion (Plane × Plane)
  have h : ∀ n : ℕ, ∀ᵐ ω ∂P, kernelFlow η d v ξ s t ω (K n) < ⊤ := by
    intro n
    have hK := K.isCompact n
    refine ae_lt_top ((Measure.measurable_coe hK.measurableSet).comp
      (measurable_kernelFlow hd hv hdl hξ hst)) (ne_top_of_le_ne_top ?_
        (lintegral_kernelFlow_le hd hv hdl hξ hst hK))
    exact ((hK.image continuous_fst).measure_lt_top).ne
  filter_upwards [ae_all_iff.2 h] with ω hω
  exact (locallyFinite_iff_finite_compactExhaustion K _).2 hω

/-- The pairings of the flow are almost everywhere measurable. -/
public theorem aemeasurable_pairing (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hξ : IsWhiteNoise l ξ P) {s t : ℝ} (hst : s < t) (f : C_c(Plane × Plane, ℝ)) :
    AEMeasurable (pairing (kernelFlow η d v ξ) s t f) P :=
  aemeasurable_integral (measurable_kernelFlow hd hv hdl hξ hst)
    (ae_locallyFinite hd hv hdl hξ hst) f

end KPZ.SHF.StationaryProof
