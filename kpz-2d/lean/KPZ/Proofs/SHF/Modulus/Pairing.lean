module

public import KPZ.Proofs.SHF.Modulus.Kernel
import KPZ.Proofs.SHF.Modulus.Moves
import KPZ.Proofs.SHF.Modulus.Smoothing

/-!
# The pairing of the flow with a test, through tested kernels

For `f ∈ C_c(ℝ² × ℝ²)` and `s < t`, almost surely `f` is integrable against `𝒵_{s,t}` and
`𝒵_{s,t}(f) = ∫∫ f⁺ K^{[s,t]}_{s,t} - ∫∫ f⁻ K^{[s,t]}_{s,t}` (`ae_pairing_eq`), with both tested
kernels finite.
-/

open MeasureTheory Set Filter
open scoped ENNReal CompactlySupported

namespace KPZ.SHF.ModulusProof

variable {η : Mollifier} {d v : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}

/-- `max(x, 0) + max(-x, 0) = |x|`, in `[0, ∞]`. -/
theorem ofReal_abs_eq (x : ℝ) :
    ENNReal.ofReal |x| = ENNReal.ofReal x + ENNReal.ofReal (-x) := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, ENNReal.ofReal_of_nonpos (show -x ≤ 0 by linarith), add_zero]
  · rw [abs_of_nonpos h, ENNReal.ofReal_of_nonpos h, zero_add]

/-- Integration against the flow is a tested kernel. -/
public theorem lintegral_kernelFlow (hd : 0 < d) (hv : 0 ≤ v) (hξ : IsWhiteNoise ⊤ ξ P)
    {S T : ℝ} (hST : S < T) {G : Plane × Plane → ℝ≥0∞} (hG : Measurable G) (ω : Ω) :
    ∫⁻ z, G z ∂(kernelFlow η d v ξ S T ω) = testedKernel η d v ξ (Icc S T) S T G ω := by
  have hK := measurable_slice_three (F := transitionKernel η d v ξ (Icc S T) S T)
    (measurable_transitionKernel (η := η) (P := P) hd hv le_top hξ measurableSet_Icc hST) ω
  unfold kernelFlow testedKernel
  rw [lintegral_withDensity_eq_lintegral_mul _ hK hG]
  simp only [Pi.mul_apply, mul_comm]

/-- **The pairing through tested kernels**: almost surely
`𝒵_{s,t}(f) = ∫∫ f⁺ K^{[s,t]}_{s,t} - ∫∫ f⁻ K^{[s,t]}_{s,t}`, both finite. -/
public theorem ae_pairing_eq (hd : 0 < d) (hv : 0 ≤ v) (hξ : IsWhiteNoise ⊤ ξ P)
    (f : C_c(Plane × Plane, ℝ)) {S T : ℝ} (hST : S < T) :
    ∀ᵐ ω ∂P, pairing (kernelFlow η d v ξ) S T f ω =
      (testedKernel η d v ξ (Icc S T) S T (fun z => ENNReal.ofReal (f z)) ω).toReal -
        (testedKernel η d v ξ (Icc S T) S T (fun z => ENNReal.ofReal (-f z)) ω).toReal := by
  have hfc := f.continuous
  have hfs := f.hasCompactSupport
  obtain ⟨A₁, hA₁, h₁⟩ := exists_lintegral_heat_le hfc hfs
  obtain ⟨A₂, hA₂, h₂⟩ := exists_lintegral_heat_le (F := fun z => -f z) hfc.neg hfs.neg
  have hG₁ : Measurable fun z => ENNReal.ofReal (f z) :=
    ENNReal.measurable_ofReal.comp hfc.measurable
  have hG₂ : Measurable fun z => ENNReal.ofReal (-f z) :=
    ENNReal.measurable_ofReal.comp hfc.measurable.neg
  have n₁ := ae_tested_ne_top (η := η) (I := Icc S T) hd hv hξ measurableSet_Icc hST hG₁ hA₁
    (h₁ _ (by linarith))
  have n₂ := ae_tested_ne_top (η := η) (I := Icc S T) hd hv hξ measurableSet_Icc hST hG₂ hA₂
    (h₂ _ (by linarith))
  filter_upwards [n₁, n₂] with ω a₁ a₂
  have hint : Integrable (fun z => f z) (kernelFlow η d v ξ S T ω) := by
    refine ⟨hfc.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    calc ∫⁻ z, ‖f z‖ₑ ∂(kernelFlow η d v ξ S T ω)
        = ∫⁻ z, (ENNReal.ofReal (f z) + ENNReal.ofReal (-f z)) ∂(kernelFlow η d v ξ S T ω) :=
          lintegral_congr fun z => by rw [Real.enorm_eq_ofReal_abs, ofReal_abs_eq]
      _ = testedKernel η d v ξ (Icc S T) S T (fun z => ENNReal.ofReal (f z)) ω +
            testedKernel η d v ξ (Icc S T) S T (fun z => ENNReal.ofReal (-f z)) ω := by
          rw [lintegral_add_left hG₁, lintegral_kernelFlow hd hv hξ hST hG₁,
            lintegral_kernelFlow hd hv hξ hST hG₂]
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨a₁.lt_top, a₂.lt_top⟩
  unfold pairing
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint,
    lintegral_kernelFlow hd hv hξ hST hG₁, lintegral_kernelFlow hd hv hξ hST hG₂]

end KPZ.SHF.ModulusProof
