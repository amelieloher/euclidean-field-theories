module

public import KPZ.Statements.Transform
public import KPZ.Proofs.Foundations.Flow.Tools.IsoBridge
import KPZ.Proofs.Foundations.Flow.Tools.IsoLinear
import KPZ.Proofs.Foundations.Weight.Profile
import KPZ.Proofs.Foundations.Weight.Isometry
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Foundations.Maps.Torus
import KPZ.Proofs.Foundations.Profile.Covariance
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Common.Noise

/-!
# The kernels `Π^I_{s,t}` under an isometry of the torus

For an affine isometry `e` of the plane whose linear part preserves `lℤ²`,
`S(r, z) = (r, e z mod l)` preserves the measure of `ℝ × 𝕋_l`; the pull-back of the profile
`f_{e ∘ X}` by `S` is the profile `f_X` (the periodised radial kernel is invariant under `e`,
and the reduction modulo `l` moves a point by a lattice vector); hence the weight of `e ∘ X`
for the image noise is the weight of `X`, and with `bridge (e x) (e y) = (bridge x y).map (e ∘ ·)`
the kernel is transported.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace KPZ.Foundations.Tools

variable {l : ℝ≥0∞}

/-- The map `S(r, z) = (r, e z mod l)` of space-time. -/
@[expose] noncomputable def isoMap (l : ℝ≥0∞) (e : Plane ≃ᵃⁱ[ℝ] Plane) : ℝ × Plane → ℝ × Plane :=
  fun p => (p.1, torusRep l (e p.2))

theorem measurable_isoMap (e : Plane ≃ᵃⁱ[ℝ] Plane) : Measurable (isoMap l e) :=
  measurable_fst.prodMk ((KPZ.Maps.measurable_torusRep l).comp
    (e.continuous.measurable.comp measurable_snd))

theorem map_isoMap (e : Plane ≃ᵃⁱ[ℝ] Plane) (hl : 0 < l) (hlt : l < ⊤)
    (he : ∀ x y, x - y ∈ lattice l ↔ e x - e y ∈ lattice l) :
    (spaceTimeMeasure l).map (isoMap l e) = spaceTimeMeasure l := by
  have hm : Measurable fun z : Plane => torusRep l (e z) :=
    (KPZ.Maps.measurable_torusRep l).comp e.continuous.measurable
  have h : isoMap l e = Prod.map id (fun z : Plane => torusRep l (e z)) := rfl
  rw [KPZ.spaceTimeMeasure_eq, h, ← Measure.map_prod_map _ _ measurable_id hm, Measure.map_id,
    map_fiber e hl hlt he]

theorem sub_eq_linear (e : Plane ≃ᵃⁱ[ℝ] Plane) (a b : Plane) :
    e a - e b = e.linearIsometryEquiv (a - b) := by
  rw [map_sub, eq_linear_add e a, eq_linear_add e b]
  abel

theorem pathProfileFun_isoMap (η : Mollifier) (d v : ℝ) {I : Set ℝ} (e : Plane ≃ᵃⁱ[ℝ] Plane)
    (he : ∀ x y, x - y ∈ lattice l ↔ e x - e y ∈ lattice l) (X : Path) (p : ℝ × Plane) :
    pathProfileFun η d v l I (mapPath e X) (isoMap l e p) = pathProfileFun η d v l I X p := by
  obtain ⟨r, z⟩ := p
  simp only [pathProfileFun, isoMap, mapPath_apply]
  have key : e (X r) - torusRep l (e z) =
      e.linearIsometryEquiv (X r - z) + -(torusRep l (e z) - e z) := by
    rw [← sub_eq_linear]
    abel
  rw [key, WeightAux.periodize_add_lattice _ _ _
    (WeightAux.neg_mem_lattice (WeightAux.torusRep_sub_mem _ _)),
    periodize_linear η d e.linearIsometryEquiv (lattice_linear he)]

theorem pullback_profile (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hlt : l < ⊤) {I : Set ℝ} (hI : MeasurableSet I) (hb : Bornology.IsBounded I)
    (e : Plane ≃ᵃⁱ[ℝ] Plane) (he : ∀ x y, x - y ∈ lattice l ↔ e x - e y ∈ lattice l) (X : Path) :
    noisePullback l l (isoMap l e) 1 (pathProfile η d v l I (mapPath e X)) =
      pathProfile η d v l I X := by
  have hmap := map_isoMap e hl hlt he
  refine WeightAux.noisePullback_eq_of_ae (measurable_isoMap e) (k := 1) (by rw [hmap, one_smul]) _ _
    (pathProfileFun η d v l I (mapPath e X))
    (Foundations.Profile.ae_profile_eq η hd hv hl hI hb.measure_lt_top _) ?_
  refine Filter.EventuallyEq.trans (Filter.Eventually.of_forall fun p => ?_)
    (Foundations.Profile.ae_profile_eq η hd hv hl hI hb.measure_lt_top X).symm
  simp only [one_mul]
  exact pathProfileFun_isoMap η d v e he X p

theorem weight_isoMap (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hlt : l < ⊤) {I : Set ℝ} (hI : MeasurableSet I) (hb : Bornology.IsBounded I)
    (e : Plane ≃ᵃⁱ[ℝ] Plane) (he : ∀ x y, x - y ∈ lattice l ↔ e x - e y ∈ lattice l)
    {Ω : Type*} (ξ : NoiseSpace l → Ω → ℝ) (X : Path) (ω : Ω) :
    weight η d v (mapNoise (l' := l) (isoMap l e) 1 ξ) I (mapPath e X) ω = weight η d v ξ I X ω := by
  unfold weight mapNoise
  rw [pullback_profile η hd hv hl hlt hI hb e he]

theorem transitionKernel_isoMap (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hlt : l < ⊤) {I : Set ℝ} (hI : MeasurableSet I) (hb : Bornology.IsBounded I)
    (e : Plane ≃ᵃⁱ[ℝ] Plane) (he : ∀ x y, x - y ∈ lattice l ↔ e x - e y ∈ lattice l)
    {Ω : Type} [MeasurableSpace Ω] (ξ : NoiseSpace l → Ω → ℝ)
    (hξ : Measurable (Function.uncurry ξ)) (s t : ℝ) (x y : Plane) (ω : Ω) :
    transitionKernel η d v (mapNoise (l' := l) (isoMap l e) 1 ξ) I s t (e x) (e y) ω =
      transitionKernel η d v ξ I s t x y ω := by
  have hmap := map_isoMap e hl hlt he
  have hmap' : (spaceTimeMeasure l).map (isoMap l e) =
      ENNReal.ofReal ((1 : ℝ) ^ 2)⁻¹ • spaceTimeMeasure l := by
    rw [hmap]; simp
  have hξ' : Measurable (Function.uncurry (mapNoise (l' := l) (isoMap l e) 1 ξ)) :=
    WeightAux.measurable_mapNoise (measurable_isoMap e) one_ne_zero hmap' hξ
  have hI' : MeasurableSet (I ∩ Set.Icc s t) := hI.inter measurableSet_Icc
  have hb' : Bornology.IsBounded (I ∩ Set.Icc s t) := hb.subset Set.inter_subset_left
  have hnorm : ‖e y - e x‖ = ‖y - x‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, e.dist_map]
  unfold transitionKernel
  rw [← map_mapPath_bridge e s t x y, lintegral_map _ (measurable_mapPath e)]
  · simp only [weight_isoMap η hd hv hl hlt hI' hb' e he]
    unfold heatKernel
    rw [hnorm]
  · exact ENNReal.measurable_ofReal.comp
      (Foundations.Measurability.measurable_weight_path η hd hv hl hξ' hI' hb' ω)

end KPZ.Foundations.Tools
