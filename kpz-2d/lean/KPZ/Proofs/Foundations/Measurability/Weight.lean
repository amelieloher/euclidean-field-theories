module

public import KPZ.Defs.Products
import KPZ.Proofs.Foundations.Profile.Continuity
import KPZ.Proofs.Foundations.Measurability.Bridge

/-!
# Joint measurability of weights and of bridge integrals of weights

The profile `X ↦ f_X` is continuous (`Foundations.PathProfile`), so `(X, ω) ↦ ξ(f_X)(ω)` is
jointly measurable when `ξ` is. By the measurability of the bridge kernel, the integral of a
measurable function of `(x, y, ω, X)` over the bridge is measurable in `(x, y, ω)`
(`Measurable.lintegral_kernel_prod_right`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Foundations.Measurability

variable (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]
  {ξ : NoiseSpace l → Ω → ℝ}

/-- The weight is jointly measurable in the path and the sample point, for bounded measurable
active sets. -/
theorem measurable_weight (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : Measurable (Function.uncurry ξ)) {I : Set ℝ} (hI : MeasurableSet I)
    (hb : Bornology.IsBounded I) :
    Measurable fun p : Path × Ω => weight η d v ξ I p.1 p.2 := by
  have hc : Continuous (pathProfile η d v l I) :=
    Profile.continuous_profile η hd hv hl hI hb.measure_lt_top
  have h : Measurable fun p : Path × Ω => ξ (pathProfile η d v l I p.1) p.2 :=
    hξ.comp ((hc.measurable.comp measurable_fst).prodMk measurable_snd)
  exact (h.sub_const _).exp

/-- The weight of a path at a fixed sample point is measurable in the path. -/
theorem measurable_weight_path (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : Measurable (Function.uncurry ξ)) {I : Set ℝ} (hI : MeasurableSet I)
    (hb : Bornology.IsBounded I) (ω : Ω) :
    Measurable fun X : Path => weight η d v ξ I X ω :=
  Measurable.of_uncurry_right (f := fun (X : Path) (ω : Ω) => weight η d v ξ I X ω)
    (measurable_weight η hd hv hl hξ hI hb)

/-- The bridge integral of a measurable function of the path, the end points and the sample
point is measurable in the end points and the sample point. -/
theorem measurable_lintegral_bridge (s t : ℝ) {f : ((Plane × Plane) × Ω) × Path → ℝ≥0∞}
    (hf : Measurable f) :
    Measurable fun q : (Plane × Plane) × Ω =>
      ∫⁻ X, f (q, X) ∂bridge s t q.1.1 q.1.2 := by
  let κ : Kernel ((Plane × Plane) × Ω) Path :=
    (bridgeKernel s t).comap (fun q : (Plane × Plane) × Ω => q.1) measurable_fst
  have hq : (fun q : (Plane × Plane) × Ω => ∫⁻ X, f (q, X) ∂bridge s t q.1.1 q.1.2) =
      fun q => ∫⁻ X, f (q, X) ∂κ q := by
    funext q
    obtain ⟨⟨x, y⟩, ω⟩ := q
    simp only [κ, Kernel.comap_apply, bridgeKernel_apply]
  rw [hq]
  exact Measurable.lintegral_kernel_prod_right (κ := κ) (f := fun q X => f (q, X))
    (hf.comp (measurable_fst.prodMk measurable_snd))

end KPZ.Foundations.Measurability
