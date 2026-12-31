module

public import KPZ.Proofs.SHF.Modulus.Kernel
public import KPZ.Proofs.SHF.LimitPoints.Vague
public import KPZ.Proofs.Foundations.RandomMeasure.GeneralRandom
import KPZ.Proofs.SHF.Modulus.Pairing
import KPZ.Proofs.SHF.Modulus.Smoothing

/-!
# The kernel flows as random locally finite measures

For `s < t` the flow `𝒵_{s,t}` of the mollified equation is a measurable random measure
(`measurable_kernelFlow`) with mean `E 𝒵_{s,t}(A) = ∫∫_A p_{t-s}(y-x)`, so `E 𝒵_{s,t}(K) ≤ |K₁|`
for compact `K` with first projection `K₁` (`lintegral_kernelFlow_le`) and `𝒵_{s,t}` is almost
surely locally finite. Its locally finite modification `coord` (RM port) is a measurable random
element of `PlanePairRadonMeasure` with the same pairings almost surely
(`ae_vaguePairing_coord`).
-/

open MeasureTheory Set Filter
open scoped ENNReal CompactlySupported

namespace KPZ.SHF.LimitPointsProof

open KPZ.RandomMeasure KPZ.SHF.ModulusProof

variable {η : Mollifier} {d v : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}

/-- The mass of a set is a tested kernel. -/
public theorem kernelFlow_apply (hd : 0 < d) (hv : 0 ≤ v) (hξ : IsWhiteNoise ⊤ ξ P)
    {s t : ℝ} (hst : s < t) {A : Set (Plane × Plane)} (hA : MeasurableSet A) (ω : Ω) :
    kernelFlow η d v ξ s t ω A = testedKernel η d v ξ (Icc s t) s t (A.indicator 1) ω := by
  rw [← lintegral_indicator_one hA]
  exact lintegral_kernelFlow hd hv hξ hst (measurable_one.indicator hA) ω

/-- The flow is a measurable random measure. -/
public theorem measurable_kernelFlow (hd : 0 < d) (hv : 0 ≤ v) (hξ : IsWhiteNoise ⊤ ξ P)
    {s t : ℝ} (hst : s < t) : Measurable (kernelFlow η d v ξ s t) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have h : (fun ω => kernelFlow η d v ξ s t ω A) =
      testedKernel η d v ξ (Icc s t) s t (A.indicator 1) :=
    funext fun ω => kernelFlow_apply hd hv hξ hst hA ω
  rw [h]
  exact measurable_testedKernel hd hv le_top hξ measurableSet_Icc hst
    (measurable_one.indicator hA)

/-- **The mean mass of a compact set** is at most the volume of its first projection. -/
public theorem lintegral_kernelFlow_le (hd : 0 < d) (hv : 0 ≤ v) (hξ : IsWhiteNoise ⊤ ξ P)
    {s t : ℝ} (hst : s < t) {K : Set (Plane × Plane)} (hK : IsCompact K) :
    ∫⁻ ω, kernelFlow η d v ξ s t ω K ∂P ≤ volume (Prod.fst '' K) := by
  have hKm := hK.measurableSet
  have hK₁ : MeasurableSet (Prod.fst '' K) := (hK.image continuous_fst).measurableSet
  simp_rw [kernelFlow_apply hd hv hξ hst hKm]
  rw [lintegral_testedKernel hd hv le_top hξ measurableSet_Icc hst
    (measurable_one.indicator hKm)]
  calc ∫⁻ z : Plane × Plane, K.indicator 1 z * ENNReal.ofReal (heatKernel (t - s) (z.2 - z.1))
      ≤ ∫⁻ z : Plane × Plane, (Prod.fst '' K).indicator (fun _ => (1 : ℝ≥0∞)) z.1 *
          ENNReal.ofReal (heatKernel (t - s) (z.2 - z.1)) := by
        refine lintegral_mono fun z => mul_le_mul_left ?_ _
        by_cases hz : z ∈ K
        · rw [indicator_of_mem hz, indicator_of_mem (mem_image_of_mem _ hz)]
          rfl
        · rw [indicator_of_notMem hz]
          exact zero_le
    _ = 1 * volume (Prod.fst '' K) := lintegral_indicator_fst hK₁ _ (sub_pos.2 hst)
    _ = volume (Prod.fst '' K) := one_mul _

/-- The flow is almost surely locally finite. -/
public theorem ae_locallyFinite (hd : 0 < d) (hv : 0 ≤ v) (hξ : IsWhiteNoise ⊤ ξ P)
    {s t : ℝ} (hst : s < t) : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (kernelFlow η d v ξ s t ω) := by
  have h : ∀ n : ℕ, ∀ᵐ ω ∂P, kernelFlow η d v ξ s t ω (pairExhaustion n) < ⊤ := by
    intro n
    have hK := pairExhaustion.isCompact n
    refine ae_lt_top ((Measure.measurable_coe hK.measurableSet).comp
      (measurable_kernelFlow hd hv hξ hst)) (ne_top_of_le_ne_top ?_
        (lintegral_kernelFlow_le hd hv hξ hst hK))
    exact ((hK.image continuous_fst).measure_lt_top).ne
  filter_upwards [ae_all_iff.2 h] with ω hω
  exact (locallyFinite_iff_finite_compactExhaustion pairExhaustion _).2 hω

/-- The locally finite modification of the flow: the coordinates of the extraction. -/
@[expose] public noncomputable def coord (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace ⊤ → Ω → ℝ)
    (s t : ℝ) (ω : Ω) : PlanePairRadonMeasure :=
  radonValuedModification pairExhaustion (kernelFlow η d v ξ s t) ω

/-- The coordinates are measurable. -/
public theorem measurable_coord (hd : 0 < d) (hv : 0 ≤ v) (hξ : IsWhiteNoise ⊤ ξ P)
    {s t : ℝ} (hst : s < t) : Measurable (coord η d v ξ s t) := by
  have h := measurable_radonValuedModification pairExhaustion (kernelFlow η d v ξ s t)
    (measurable_kernelFlow hd hv hξ hst)
  rwa [← eval_eq_vague_borel] at h

/-- The coordinates are the flow, almost surely. -/
public theorem ae_coord_eq (hd : 0 < d) (hv : 0 ≤ v) (hξ : IsWhiteNoise ⊤ ξ P)
    {s t : ℝ} (hst : s < t) :
    ∀ᵐ ω ∂P, (coord η d v ξ s t ω).measure = kernelFlow η d v ξ s t ω :=
  ae_eq_radonValuedModification pairExhaustion P _ (ae_locallyFinite hd hv hξ hst)

/-- The pairings of the coordinates are those of the flow, almost surely. -/
public theorem ae_vaguePairing_coord (hd : 0 < d) (hv : 0 ≤ v) (hξ : IsWhiteNoise ⊤ ξ P)
    {s t : ℝ} (hst : s < t) (f : C_c(Plane × Plane, ℝ)) :
    ∀ᵐ ω ∂P, vaguePairing (coord η d v ξ s t ω) f = pairing (kernelFlow η d v ξ) s t f ω := by
  filter_upwards [ae_coord_eq hd hv hξ hst] with ω hω
  unfold vaguePairing pairing
  rw [hω]

end KPZ.SHF.LimitPointsProof
