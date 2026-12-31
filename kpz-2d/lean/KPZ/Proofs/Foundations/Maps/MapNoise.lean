module

import KPZ.Proofs.Foundations.Weight.Isometry
public import KPZ.Statements.Transform
import KPZ.Proofs.Foundations.Maps.Isometry
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Images of white noise under measure-scaling maps of space-time

`MapNoise` (Section 8.3): if the measurable map `S` pushes `dr dx` on `ℝ × 𝕋_l` to `c⁻²` times
`dr dx` on `ℝ × 𝕋_{l'}`, then `h ↦ c · h ∘ S` is a linear isometry `H' → H`
(`‖c h ∘ S‖² = c² ∫ |h|² d(S_* μ_l) = ‖h‖²`), so `mapNoise S c ξ` is the composition of `ξ` with an
isometry and `Maps.isWhiteNoise_comp_isometry`, `Maps.isRegularWhiteNoise_comp_isometry` apply. The
inclusion of the σ-algebras uses `S_* μ_l ≪ μ_{l'}`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace KPZ.Maps

variable {l l' : ℝ≥0∞} {S : ℝ × Plane → ℝ × Plane} {c : ℝ}

/-- The linear isometry `h ↦ c · h ∘ S` from `H'` to `H`. -/
private noncomputable def pullbackIsometry (hS : Measurable S) (hc : c ≠ 0)
    (hmap : (spaceTimeMeasure l).map S = ENNReal.ofReal (c ^ 2)⁻¹ • spaceTimeMeasure l') :
    NoiseSpace l' →ₗᵢ[ℝ] NoiseSpace l where
  toFun := noisePullback l l' S c
  map_add' := KPZ.WeightAux.pullback_add hS hmap
  map_smul' := KPZ.WeightAux.pullback_smul hS hmap
  norm_map' h := by
    have := KPZ.WeightAux.inner_pullback hS hc hmap h
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

end KPZ.Maps

namespace KPZ

open Maps in
/-- **Images of white noise** (`MapNoise`). `KPZ.mapNoise` is the image
noise of `Statements/Transform.lean`. -/
public theorem mapNoise_isWhiteNoise : MapNoise.Stmt := by
  intro l l' S c hS hc hmap Ω _ P _ ξ hξ
  have hm : mapNoise (l' := l') S c ξ = fun h => ξ (pullbackIsometry hS hc hmap h) := rfl
  rw [hm]
  refine ⟨isWhiteNoise_comp_isometry hξ _, fun hr => isRegularWhiteNoise_comp_isometry hr _,
    fun A => ?_⟩
  refine iSup₂_le fun h hh => ?_
  refine le_iSup₂_of_le (f := fun (h : NoiseSpace l) (_ : ∀ᵐ p ∂spaceTimeMeasure l,
      p ∉ S ⁻¹' A → h p = 0) => MeasurableSpace.comap (ξ h) inferInstance)
    (noisePullback l l' S c h) ?_ le_rfl
  filter_upwards [KPZ.WeightAux.ae_comp_S hS hmap hh, KPZ.WeightAux.pullback_ae hS hmap h] with p h1
    h2 h3
  rw [h2, h1 h3, mul_zero]

end KPZ
