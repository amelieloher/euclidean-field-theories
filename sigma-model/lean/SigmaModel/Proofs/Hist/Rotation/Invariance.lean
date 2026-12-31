module

public import SigmaModel.Defs.Moves.Rules
public import SigmaModel.Defs.Compact.Energy
import SigmaModel.Proofs.Bg.Sphere.Group.Uniform

/-!
# Rotation invariance of area and area Jacobians (P2:L1769)

General lemmas for `HistoryRotation`: a common rotation of all spins is a measure preserving
equivalence of configurations and conjugates the area Jacobian; a measure preserving map
carries a density to the transported density.
-/

public section

open MeasureTheory SigmaModel.Compact
open scoped ENNReal

namespace SigmaModel.HistoryRotation

variable {Z : Type*} {n : ℕ}

theorem normalizedExtension_rot (a : Amb n ≃ₗᵢ[ℝ] Amb n) {F F' : Config Z n → Config Z n}
    (h : ∀ q, F' (rotConfig a q) = rotConfig a (F q)) (x : Z) (v : Z → Amb n) :
    normalizedExtension (fun q => (F' q x : Amb n)) (fun y => a (v y)) =
      a (normalizedExtension (fun q => (F q x : Amb n)) v) := by
  unfold normalizedExtension
  by_cases hv : ∀ y, v y ≠ 0
  · have hv' : ∀ y, a (v y) ≠ 0 := fun y => by simpa using hv y
    rw [dite_eq_left hv, dite_eq_left hv']
    have hu : (fun y => unitSpin (a (v y)) (hv' y)) =
        rotConfig a (fun y => unitSpin (v y) (hv y)) := by
      funext y
      apply Subtype.ext
      change hat (a (v y)) = a (hat (v y))
      unfold hat
      rw [a.norm_map, map_smul]
    dsimp only
    rw [hu, h]
    rfl
  · have hv' : ¬∀ y, a (v y) ≠ 0 := fun h' => hv fun y => by simpa using h' y
    rw [dite_eq_right hv, dite_eq_right hv', map_zero]

/-- The area Jacobian of a map conjugated by a common rotation. -/
theorem areaJac_rot [Fintype Z] (a : Amb n ≃ₗᵢ[ℝ] Amb n) {F F' : Config Z n → Config Z n}
    (h : ∀ q, F' (rotConfig a q) = rotConfig a (F q)) (q : Config Z n) :
    areaJac F' (rotConfig a q) = areaJac F q := by
  let L : (Z → Amb n) ≃L[ℝ] (Z → Amb n) :=
    ContinuousLinearEquiv.piCongrRight fun _ => a.toContinuousLinearEquiv
  have hcomp : radialMap F' ∘ L = L ∘ radialMap F := by
    funext v x
    change ‖a (v x)‖ • normalizedExtension (fun q => (F' q x : Amb n)) (fun y => a (v y)) =
      a (‖v x‖ • normalizedExtension (fun q => (F q x : Amb n)) v)
    rw [normalizedExtension_rot a h, a.norm_map, map_smul]
  set p : Z → Amb n := fun x => (q x : Amb n) with hp
  have hq : (fun x => (rotConfig a q x : Amb n)) = L p := (rfl)
  have hd : (fderiv ℝ (radialMap F') (L p)).comp (L : (Z → Amb n) →L[ℝ] (Z → Amb n)) =
      (L : (Z → Amb n) →L[ℝ] (Z → Amb n)).comp (fderiv ℝ (radialMap F) p) := by
    rw [← L.comp_right_fderiv, hcomp, L.comp_fderiv]
  have hc : (fderiv ℝ (radialMap F') (L p)).toLinearMap =
      (L.toLinearEquiv : (Z → Amb n) →ₗ[ℝ] (Z → Amb n)) ∘ₗ
        (fderiv ℝ (radialMap F) p).toLinearMap ∘ₗ
        (L.toLinearEquiv.symm : (Z → Amb n) →ₗ[ℝ] (Z → Amb n)) := by
    refine LinearMap.ext fun w => ?_
    have := DFunLike.congr_fun hd (L.symm w)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      L.apply_symm_apply] at this
    exact this
  unfold areaJac
  rw [hq, ← hp, hc, LinearMap.det_conj]

/-- Rotation of one spin as a measurable equivalence. -/
noncomputable def spinEquiv (a : Amb n ≃ₗᵢ[ℝ] Amb n) : Sph n ≃ᵐ Sph n where
  toFun := rotSpin a
  invFun := rotSpin a.symm
  left_inv _ := Subtype.ext (a.symm_apply_apply _)
  right_inv _ := Subtype.ext (a.apply_symm_apply _)
  measurable_toFun :=
    ((a.continuous.comp continuous_subtype_val).subtype_mk
      fun q => (rotSpin a q).property).measurable
  measurable_invFun :=
    ((a.symm.continuous.comp continuous_subtype_val).subtype_mk
      fun q => (rotSpin a.symm q).property).measurable

/-- Simultaneous rotation as a measurable equivalence. -/
noncomputable def configEquiv (ι : Type*) (a : Amb n ≃ₗᵢ[ℝ] Amb n) : Config ι n ≃ᵐ Config ι n :=
  MeasurableEquiv.piCongrRight fun _ => spinEquiv a

theorem coe_configEquiv (ι : Type*) (a : Amb n ≃ₗᵢ[ℝ] Amb n) :
    ⇑(configEquiv ι a) = rotConfig a := (rfl)

instance isFiniteMeasure_sphUnif : IsFiniteMeasure (sphUnif n) := by
  unfold sphUnif
  infer_instance

instance isFiniteMeasure_productUnif (ι : Type*) [Fintype ι] :
    IsFiniteMeasure (productUnif ι n) := by
  unfold productUnif
  infer_instance

theorem preserving_config (ι : Type*) [Fintype ι] (a : Amb n ≃ₗᵢ[ℝ] Amb n) :
    MeasurePreserving (configEquiv ι a) (productUnif ι n) (productUnif ι n) := by
  unfold productUnif
  exact measurePreserving_pi (fun _ : ι => sphUnif n) (fun _ : ι => sphUnif n)
    fun _ => Bg.SphereUniform.proof n a

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- A measure preserving equivalence carries a density to the transported density. No
measurability of the densities is needed. -/
theorem map_withDensity_equiv {P : Measure α} {P' : Measure β} (T : α ≃ᵐ β)
    (hT : MeasurePreserving T P P') (H : α → ℝ≥0∞) (G : β → ℝ≥0∞) (h : ∀ x, G (T x) = H x) :
    (P.withDensity H).map T = P'.withDensity G := by
  ext s hs
  rw [Measure.map_apply T.measurable hs, withDensity_apply _ (T.measurable hs),
    withDensity_apply _ hs, ← hT.setLIntegral_comp_preimage_emb T.measurableEmbedding G s]
  simp only [h]

end SigmaModel.HistoryRotation
