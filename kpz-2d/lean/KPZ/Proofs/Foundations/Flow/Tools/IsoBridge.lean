module

public import KPZ.Defs.Bridge
import KPZ.Proofs.Foundations.Bridge.Coefficients
import KPZ.Proofs.Foundations.Bridge.Convergence
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Flow.Tools.IsoLinear
import Mathlib.Topology.ContinuousMap.Algebra
import KPZ.Proofs.Common.Bridge

/-!
# Isometries of the plane carry bridges to bridges

For an affine isometry `e = L + c` of the plane, the image of the bridge from `(s, x)` to `(t, y)`
under `X ↦ e ∘ X` is the bridge from `(s, e x)` to `(t, e y)`. Proof: the standard bridge is the
image of the i.i.d. standard Gaussian sequence under the Lévy–Ciesielski series, which commutes
with `b ↦ L ∘ b` (a continuous linear equivalence of `C([0,1], ℝ²)`, so it commutes with `tsum`),
and the standard Gaussian of the plane is invariant under `L`
(`ProbabilityTheory.stdGaussian_map`, `Measure.infinitePi_map_pi`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace KPZ.Foundations.Tools

/-- The path `e ∘ X`. -/
@[expose] noncomputable def mapPath (e : Plane ≃ᵃⁱ[ℝ] Plane) (X : Path) : Path :=
  ⟨fun r => e (X r), e.continuous.comp X.continuous⟩

theorem mapPath_apply (e : Plane ≃ᵃⁱ[ℝ] Plane) (X : Path) (r : ℝ) : mapPath e X r = e (X r) :=
  rfl

theorem measurable_mapPath (e : Plane ≃ᵃⁱ[ℝ] Plane) : Measurable (mapPath e) :=
  ContinuousMap.measurable_iff_eval.2 fun r =>
    e.continuous.measurable.comp (ContinuousMap.measurable_eval r)

/-- `b ↦ L ∘ b` on `C([0,1], ℝ²)`, as a continuous linear equivalence. -/
@[expose] noncomputable def stdMap (L : Plane ≃ₗᵢ[ℝ] Plane) : C(I, Plane) ≃L[ℝ] C(I, Plane) :=
  ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.compLeftContinuous ℝ I (L : Plane →L[ℝ] Plane))
    (ContinuousLinearMap.compLeftContinuous ℝ I (L.symm : Plane →L[ℝ] Plane))
    (fun b => ContinuousMap.ext fun t => L.symm_apply_apply (b t))
    (fun b => ContinuousMap.ext fun t => L.apply_symm_apply (b t))

theorem stdMap_apply (L : Plane ≃ₗᵢ[ℝ] Plane) (b : C(I, Plane)) (t : I) :
    stdMap L b t = L (b t) := rfl

theorem stdMap_levyCiesielski (L : Plane ≃ₗᵢ[ℝ] Plane) (g : ℕ → Plane) :
    stdMap L (levyCiesielski g) = levyCiesielski fun m => L (g m) := by
  unfold levyCiesielski
  rw [(stdMap L).map_tsum]
  refine tsum_congr fun m => ContinuousMap.ext fun t => ?_
  simp [stdMap_apply, schauderPath]

theorem map_stdMap_stdBridge (L : Plane ≃ₗᵢ[ℝ] Plane) :
    stdBridge.map (stdMap L) = stdBridge := by
  set Φ : (ℕ → Plane) → (ℕ → Plane) := fun g m => L (g m) with hΦ
  have hΦm : Measurable Φ := measurable_pi_iff.2 fun m =>
    L.continuous.measurable.comp (measurable_pi_apply m)
  have hmap : Foundations.Bridge.coefficientMeasure.map Φ =
      Foundations.Bridge.coefficientMeasure := by
    unfold Foundations.Bridge.coefficientMeasure
    rw [Measure.infinitePi_map_pi (μ := fun _ : ℕ => stdGaussian Plane)
      (f := fun _ => (L : Plane → Plane)) (fun _ => L.continuous.measurable)]
    simp only [stdGaussian_map]
  have hlev := Foundations.Bridge.aemeasurable_levyCiesielski
  have hmeas : Measurable (stdMap L) := (stdMap L).continuous.measurable
  have h1 : stdBridge = Foundations.Bridge.coefficientMeasure.map levyCiesielski := rfl
  calc stdBridge.map (stdMap L)
      = Foundations.Bridge.coefficientMeasure.map (stdMap L ∘ levyCiesielski) := by
        rw [h1]
        exact AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hlev
    _ = Foundations.Bridge.coefficientMeasure.map (levyCiesielski ∘ Φ) := by
        congr 1
        funext g
        exact stdMap_levyCiesielski L g
    _ = (Foundations.Bridge.coefficientMeasure.map Φ).map levyCiesielski := by
        refine (AEMeasurable.map_map_of_aemeasurable ?_ hΦm.aemeasurable).symm
        rwa [hmap]
    _ = stdBridge := by rw [hmap]; rfl

theorem bridgePath_comp (e : Plane ≃ᵃⁱ[ℝ] Plane) (s t : ℝ) (x y : Plane) (b : C(I, Plane)) :
    bridgePath s t (e x) (e y) (stdMap e.linearIsometryEquiv b) =
      mapPath e (bridgePath s t x y b) := by
  refine ContinuousMap.ext fun r => ?_
  set θ : ℝ := (Set.projIcc 0 1 zero_le_one ((r - s) / (t - s)) : ℝ)
  set θ' : I := Set.projIcc 0 1 zero_le_one ((r - s) / (t - s))
  change e x + θ • (e y - e x) + Real.sqrt (t - s) • e.linearIsometryEquiv (b θ') =
    e (x + θ • (y - x) + Real.sqrt (t - s) • b θ')
  rw [eq_linear_add e (x + θ • (y - x) + Real.sqrt (t - s) • b θ'), eq_linear_add e x,
    eq_linear_add e y]
  simp only [map_add, map_smul, map_sub]
  module

/-- The image of the measure `bridge s t x y` under `X ↦ e ∘ X` is `bridge s t (e x) (e y)`. For
`s < t` these are the laws of the bridges from `(s, x)` to `(t, y)` and from `(s, e x)` to
`(t, e y)`. For `t ≤ s` this is an equality of the measures defined in `KPZ/Defs/Bridge.lean`, which
are not laws of bridges. -/
theorem map_mapPath_bridge (e : Plane ≃ᵃⁱ[ℝ] Plane) (s t : ℝ) (x y : Plane) :
    (bridge s t x y).map (mapPath e) = bridge s t (e x) (e y) := by
  have hL := map_stdMap_stdBridge e.linearIsometryEquiv
  have hm : Measurable (stdMap e.linearIsometryEquiv) :=
    (stdMap e.linearIsometryEquiv).continuous.measurable
  unfold bridge
  rw [Measure.map_map (measurable_mapPath e) (KPZ.measurable_bridgePath_fixed s t x y)]
  conv_rhs => rw [← hL]
  rw [Measure.map_map (KPZ.measurable_bridgePath_fixed s t (e x) (e y)) hm]
  congr 1
  funext b
  exact (bridgePath_comp e s t x y b).symm

end KPZ.Foundations.Tools
