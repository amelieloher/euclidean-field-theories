module

public import SigmaModel.Proofs.Stiff.RegularJetEstimate.Shift
import SigmaModel.Proofs.Stiff.WallLimit.Change
import SigmaModel.Proofs.Bg.Sphere.Group.Uniform

/-!
# `RegularJetEstimate`: a localized regular integral in rotated tangent coordinates

P2:L2708–2712. The integral over the fine spins near the constant field is written in tangent
coordinates, after an arbitrary rotation at every site. The two charts of the Gaussian identity
are two choices of these rotations.
-/

public section

open MeasureTheory Set Metric SigmaModel.Compact SigmaModel.Stiff SigmaModel.Pred
open scoped Matrix

namespace SigmaModel.RegularJetEstimate

variable {g : Grid} {d : ℕ}

/-- The energy of a fine field at a given coarse field. -/
@[expose] noncomputable def sphEnergy (D : ConditionalData g d) (V : Config g.Y (d+1))
    (q : Config g.X (d+1)) : ℝ := D.incoming.U q + g.Wzero D.φ q V

/-- The weight cut to the fine fields close to the pole at every site. -/
@[expose] noncomputable def sphTest (D : ConditionalData g d) (F0 : ℝ) (V : Config g.Y (d+1))
    (r s : ℝ) (q : Config g.X (d+1)) : ℝ :=
  open Classical in
  if ∀ x, ‖(q x : Amb (d+1)) - pole d‖ < r then
    Real.exp (-((sphEnergy D V q - F0) / s^2)) else 0

/-- The fine field given by rotated tangent coordinates. -/
@[expose] noncomputable def rotField (R : g.X → Amb (d+1) ≃ₗᵢ[ℝ] Amb (d+1))
    (z : g.X × Fin d → ℝ) : Config g.X (d+1) :=
  fun x => rotSpin (R x) (unitSpin (driftChart (fieldEquiv g.X d z x)) (driftChart_ne_zero _))

theorem rotField_coe (R : g.X → Amb (d+1) ≃ₗᵢ[ℝ] Amb (d+1)) (z : g.X × Fin d → ℝ) (x : g.X)
    (h : ‖fieldEquiv g.X d z x‖ ≤ 1) :
    (rotField R z x : Amb (d+1)) = R x (driftChart (fieldEquiv g.X d z x)) := by
  change R x (hat (driftChart (fieldEquiv g.X d z x))) = _
  rw [hat, norm_driftChart h, inv_one, one_smul]

/-- The integrand in tangent coordinates, with the factors of the area. -/
@[expose] noncomputable def coordTest (D : ConditionalData g d) (F0 : ℝ) (V : Config g.Y (d+1))
    (r s : ℝ) (R : g.X → Amb (d+1) ≃ₗᵢ[ℝ] Amb (d+1)) (z : g.X × Fin d → ℝ) : ℝ :=
  open Classical in
  if (∀ x, ‖fieldEquiv g.X d z x‖ < 1) ∧
      ∀ x, ‖R x (driftChart (fieldEquiv g.X d z x)) - pole d‖ < r then
    Real.exp (-((sphEnergy D V (rotField R z) - F0) / s^2)) *
      ∏ x, (Real.sqrt (1 - ‖fieldEquiv g.X d z x‖^2))⁻¹
  else 0

/-- The total area of the sphere. -/
@[expose] noncomputable def sphArea (d : ℕ) : ℝ :=
  (((volume : Measure (Amb (d+1))).toSphere univ)).toReal

theorem sphArea_pos (d : ℕ) : 0 < sphArea d := by
  unfold sphArea
  exact ENNReal.toReal_pos (sphere_measure_ne_zero (Nat.succ_pos d)) (measure_ne_top _ _)

/-- A rotation of every site does not change an integral over the product of spheres. -/
theorem integral_rotate (R : g.X → Amb (d+1) ≃ₗᵢ[ℝ] Amb (d+1)) (f : Config g.X (d+1) → ℝ) :
    ∫ q, f (fun x => rotSpin (R x) (q x)) ∂productUnif g.X (d+1) =
      ∫ q, f q ∂productUnif g.X (d+1) := by
  have := isProbabilityMeasure_sphUnif (Nat.succ_pos d)
  have hmp : MeasurePreserving (fun (q : Config g.X (d+1)) x => rotSpin (R x) (q x))
      (productUnif g.X (d+1)) (productUnif g.X (d+1)) :=
    measurePreserving_pi _ _ fun x => Bg.SphereUniform.proof (d+1) (R x)
  let e : Config g.X (d+1) ≃ₜ Config g.X (d+1) := Homeomorph.piCongrRight fun x =>
    { toFun := rotSpin (R x)
      invFun := rotSpin (R x).symm
      left_inv := fun q => Subtype.ext ((R x).symm_apply_apply q.1)
      right_inv := fun q => Subtype.ext ((R x).apply_symm_apply q.1)
      continuous_toFun := ((R x).continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := ((R x).symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  exact hmp.integral_comp e.measurableEmbedding f

/-- The localized integral in rotated tangent coordinates. -/
theorem sphTest_integral (D : ConditionalData g d) (F0 : ℝ) (V : Config g.Y (d+1)) (r s : ℝ)
    (R : g.X → Amb (d+1) ≃ₗᵢ[ℝ] Amb (d+1)) (hr : r ≤ 1/4)
    (hR : ∀ x, ‖R x (pole d) - pole d‖ < 1/4) :
    ∫ z : g.X × Fin d → ℝ, coordTest D F0 V r s R z =
      sphArea d ^ Fintype.card g.X *
        ∫ q, sphTest D F0 V r s q ∂productUnif g.X (d+1) := by
  set Φ : Config g.X (d+1) → ℝ := fun q => sphTest D F0 V r s (fun x => rotSpin (R x) (q x))
    with hΦ
  have h1 : ∀ q, Φ q ≠ 0 → ∀ x, 0 < inner ℝ (pole d) (q x : Amb (d+1)) := by
    intro q hq x
    have h2 : ∀ x, ‖R x (q x : Amb (d+1)) - pole d‖ < r := by
      by_contra h
      exact hq (ite_eq_right_iff.mpr fun h' => absurd h' h)
    have h3 : ‖(q x : Amb (d+1)) - pole d‖ < 1/2 := by
      rw [← (R x).norm_map, map_sub]
      have h4 := norm_sub_le_norm_sub_add_norm_sub (R x (q x : Amb (d+1))) (pole d)
        (R x (pole d))
      rw [norm_sub_rev (pole d)] at h4
      linarith [h2 x, hR x]
    have h5 := norm_sub_sq_real (pole d) (q x : Amb (d+1))
    have h6 : ‖(q x : Amb (d+1))‖ = 1 := by simp
    rw [norm_pole, h6, norm_sub_rev] at h5
    nlinarith [norm_nonneg ((q x : Amb (d+1)) - pole d)]
  have h2 := ConditionalWallLimit.integral_tangent_coords (X := g.X) (d := d)
    (fun _ => pole d) (fun _ => poleEmbed d) (fun _ => norm_pole)
    (fun _ a => inner_pole_embed a) Φ h1
  have h3 : ∫ q, Φ q ∂productUnif g.X (d+1) =
      ∫ q, sphTest D F0 V r s q ∂productUnif g.X (d+1) :=
    integral_rotate R (sphTest D F0 V r s)
  rw [h3] at h2
  unfold sphArea
  rw [← h2]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have hz (x : g.X) : euclidSite z x = fieldEquiv g.X d z x := rfl
  have hmem : (fun x => euclidSite z x) ∈ (univ.pi fun _ : g.X => ball (0 : Amb d) 1) ↔
      ∀ x, ‖fieldEquiv g.X d z x‖ < 1 := by
    simp [hz]
  by_cases hb : ∀ x, ‖fieldEquiv g.X d z x‖ < 1
  · dsimp only
    rw [indicator_of_mem (hmem.mpr hb)]
    set q0 : Config g.X (d+1) := fun x =>
      unitSpin (driftChart (fieldEquiv g.X d z x)) (driftChart_ne_zero _) with hq0
    have h4 : (fun x => spinAt (pole d) (poleEmbed d) (euclidSite z x)) =
        fun x => (q0 x : Amb (d+1)) := by
      funext x
      have h5 : spinAt (pole d) (poleEmbed d) (euclidSite z x) =
          driftChart (fieldEquiv g.X d z x) := (driftChart_eq_pole _).symm
      rw [h5]
      change _ = hat (driftChart (fieldEquiv g.X d z x))
      rw [hat, norm_driftChart (hb x).le, inv_one, one_smul]
    have h6 : (∀ x, ‖(rotSpin (R x) (q0 x) : Amb (d+1)) - pole d‖ < r) ↔
        ∀ x, ‖R x (driftChart (fieldEquiv g.X d z x)) - pole d‖ < r := by
      refine forall_congr' fun x => ?_
      have h7 : (rotSpin (R x) (q0 x) : Amb (d+1)) =
          R x (driftChart (fieldEquiv g.X d z x)) := rotField_coe R z x (hb x).le
      rw [h7]
    rw [h4, normalizedExtension_spin]
    have h8 : Φ q0 = sphTest D F0 V r s (rotField R z) := rfl
    have h9 : (fun x => rotSpin (R x) (q0 x)) = rotField R z := rfl
    rw [h8]
    unfold coordTest sphTest
    rw [← h9]
    by_cases hc : ∀ x, ‖R x (driftChart (fieldEquiv g.X d z x)) - pole d‖ < r
    · rw [ite_eq_left ⟨hb, hc⟩, ite_eq_left (h6.mpr hc)]
      rfl
    · rw [ite_eq_right fun h => hc h.2, ite_eq_right fun h => hc (h6.mp h), zero_mul]
  · dsimp only
    rw [indicator_of_notMem fun h => hb (hmem.mp h)]
    unfold coordTest
    exact ite_eq_right fun h => hb h.1

end SigmaModel.RegularJetEstimate
