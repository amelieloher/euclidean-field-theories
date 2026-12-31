module

public import KPZ.Statements.PathMass
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Measurability.Weight

/-!
# Measurability of masses with a path factor

Section 8.2. The bridge integral of `G · 𝒲` is jointly measurable in the end points and
the sample point (Tonelli for the kernel `bridgeKernel`); integrating against a kernel of end
point laws keeps it measurable in the sample point.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Foundations.Measurability

variable (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]
  {ξ : NoiseSpace l → Ω → ℝ}

/-- The integrand `G(X) 𝒲_{I ∩ [s,t]}(X)` is jointly measurable in the path and the sample
point. -/
theorem measurable_factor (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : Measurable (Function.uncurry ξ)) {I : Set ℝ} (hI : MeasurableSet I) (s t : ℝ)
    {G : Path → ℝ≥0∞} (hG : Measurable G) :
    Measurable fun p : Path × Ω =>
      G p.1 * ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) p.1 p.2) :=
  (hG.comp measurable_fst).mul (ENNReal.measurable_ofReal.comp
    (measurable_weight η hd hv hl hξ (hI.inter measurableSet_Icc)
      (Metric.isBounded_Icc s t |>.subset Set.inter_subset_right)))

/-- The bridge integral of `G 𝒲_{I ∩ [s,t]}` is jointly measurable in the end points and the
sample point. -/
theorem measurable_inner (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : Measurable (Function.uncurry ξ)) {I : Set ℝ} (hI : MeasurableSet I) (s t : ℝ)
    {G : Path → ℝ≥0∞} (hG : Measurable G) :
    Measurable fun q : (Plane × Plane) × Ω =>
      ∫⁻ X, G X * ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) X q.2)
        ∂bridge s t q.1.1 q.1.2 :=
  measurable_lintegral_bridge s t (f := fun r => G r.2 *
      ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) r.2 r.1.2))
    ((measurable_factor η hd hv hl hξ hI s t hG).comp
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))

/-- The mass with a path factor is measurable in the sample point. -/
theorem measurable_pathMass (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : Measurable (Function.uncurry ξ)) {I : Set ℝ} (hI : MeasurableSet I) (s t : ℝ)
    (ν : Kernel Ω (Plane × Plane)) [IsSFiniteKernel ν] {G : Path → ℝ≥0∞} (hG : Measurable G) :
    Measurable (pathMass η d v ξ I s t ν G) := by
  have h := Measurable.lintegral_kernel_prod_right (κ := ν)
    (f := fun (ω : Ω) (z : Plane × Plane) => ∫⁻ X, G X *
      ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) X ω) ∂bridge s t z.1 z.2)
    ((measurable_inner η hd hv hl hξ hI s t hG).comp
      (measurable_snd.prodMk measurable_fst))
  exact h

/-- The mass with a path factor is the integral of `G 𝒲` against the mixture of bridges. -/
theorem pathMass_eq_lintegral_comp (ξ : NoiseSpace l → Ω → ℝ) (I : Set ℝ) (s t : ℝ)
    (ν : Kernel Ω (Plane × Plane)) [IsSFiniteKernel ν] {G : Path → ℝ≥0∞}
    (hf : ∀ ω, Measurable fun X => G X *
      ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) X ω)) (ω : Ω) :
    pathMass η d v ξ I s t ν G ω = ∫⁻ X, G X *
      ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) X ω) ∂(bridgeKernel s t ∘ₖ ν) ω := by
  rw [Kernel.lintegral_comp _ _ _ (hf ω)]
  unfold pathMass
  congr 1
  funext z
  rw [bridgeKernel_apply]

end KPZ.Foundations.Measurability
