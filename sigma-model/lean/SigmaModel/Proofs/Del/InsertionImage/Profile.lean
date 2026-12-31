module

public import SigmaModel.Defs.Del.Insertion
public import SigmaModel.Proofs.Bg.Sphere.Shortest.Rotation
public import SigmaModel.Proofs.Geom.Profile.Regular

/-!
# The inserted profile and its rotation field for DelInsertionImage (P2:L3898–3910)

The profile in an oriented tangent frame is an isometric image of the plane profile. The
insertion rotates each spin by the rotation which takes the base spin to the profile, so
it preserves the distance to the base spin.
-/

public section

open scoped Matrix

namespace SigmaModel.DelInsertionImage

open Compact Del

private theorem inner_eq_dot (x y : Amb 3) :
    inner ℝ x y = WithLp.ofLp x ⬝ᵥ WithLp.ofLp y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private theorem sphere_dot (b : Sph 3) :
    WithLp.ofLp (b : Amb 3) ⬝ᵥ WithLp.ofLp (b : Amb 3) = 1 := by
  rw [← inner_eq_dot, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]

/-- The second tangent direction of the profile. -/
def secondVector (frame : Sph 3 → Sph 3) (b : Sph 3) (v : Sph 2) : Amb 3 :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp (b : Amb 3))
    (WithLp.ofLp (frameVector frame b v)))

private theorem frame_gram {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame) (b : Sph 3)
    (v : Sph 2) :
    inner ℝ (frameVector frame b v) (frameVector frame b v) = (1 : ℝ) ∧
    inner ℝ (frameVector frame b v) (b : Amb 3) = (0 : ℝ) ∧
    inner ℝ (secondVector frame b v) (secondVector frame b v) = (1 : ℝ) ∧
    inner ℝ (frameVector frame b v) (secondVector frame b v) = (0 : ℝ) ∧
    inner ℝ (secondVector frame b v) (b : Amb 3) = (0 : ℝ) := by
  have hv : v.val 0 ^ 2 + v.val 1 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq (v : Amb 2)
    rw [norm_eq_of_mem_sphere, one_pow, Fin.sum_univ_two] at h
    exact h.symm
  have hfb : WithLp.ofLp (frame b : Amb 3) ⬝ᵥ WithLp.ofLp (b : Amb 3) = 0 := by
    rw [← inner_eq_dot]
    exact hf.2 b
  have hbf : WithLp.ofLp (b : Amb 3) ⬝ᵥ WithLp.ofLp (frame b : Amb 3) = 0 := by
    rw [dotProduct_comm, hfb]
  have hff := sphere_dot (frame b)
  have hbb := sphere_dot b
  set β := WithLp.ofLp (b : Amb 3) with hβ
  set u := WithLp.ofLp (frame b : Amb 3) with hu
  have ha : WithLp.ofLp (frameVector frame b v) =
      v.val 0 • u + v.val 1 • crossProduct β u := by
    simp [frameVector, ← hβ, ← hu]
  have haa : WithLp.ofLp (frameVector frame b v) ⬝ᵥ
      WithLp.ofLp (frameVector frame b v) = 1 := by
    have h1 : u ⬝ᵥ crossProduct β u = 0 := dot_cross_self _ _
    have h2 : crossProduct β u ⬝ᵥ u = 0 := by rw [dotProduct_comm, h1]
    have h3 : crossProduct β u ⬝ᵥ crossProduct β u = 1 := by
      rw [cross_dot_cross, hbb, hff, hbf, hfb]; ring
    rw [ha]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, h1, h2, h3, hff]
    linear_combination hv
  have hab : WithLp.ofLp (frameVector frame b v) ⬝ᵥ β = 0 := by
    have h1 : crossProduct β u ⬝ᵥ β = 0 := by rw [dotProduct_comm, dot_self_cross]
    rw [ha]
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, h1, hfb, mul_zero, add_zero]
  have hba : β ⬝ᵥ WithLp.ofLp (frameVector frame b v) = 0 := by rw [dotProduct_comm, hab]
  simp only [inner_eq_dot, secondVector, ← hβ]
  refine ⟨haa, hab, ?_, dot_cross_self _ _, ?_⟩
  · rw [cross_dot_cross, hbb, haa, hba, hab]; ring
  · rw [dotProduct_comm, dot_self_cross]

/-- The profile read in the frame at `b`. -/
private theorem frame_combination {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame) (b : Sph 3)
    (v : Sph 2) {σ : ℝ} (hσ : σ ^ 2 = 1) (w : Amb 3) :
    let y := w 0 • frameVector frame b v + (σ * w 1) • secondVector frame b v +
      w 2 • (b : Amb 3)
    ‖y‖ = ‖w‖ ∧ inner ℝ (b : Amb 3) y = w 2 := by
  intro y
  obtain ⟨haa, hab, hcc, hac, hcb⟩ := frame_gram hf b v
  have hbb : inner ℝ (b : Amb 3) (b : Amb 3) = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
  have hba := (real_inner_comm _ _).trans hab
  have hca := (real_inner_comm _ _).trans hac
  have hbc := (real_inner_comm _ _).trans hcb
  refine ⟨?_, ?_⟩
  · have h : ‖y‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq w, Fin.sum_univ_three]
      simp only [y, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, haa, hab, hcc, hac, hcb, hbb, hba, hca, hbc]
      linear_combination (w 1) ^ 2 * hσ
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h
  · simp only [y, inner_add_right, real_inner_smul_right, hba, hbc, hbb, mul_zero,
      zero_add, mul_one]

private theorem sign_sq (sign : Fin 2) : (if sign = 0 then (1 : ℝ) else -1) ^ 2 = 1 := by
  split_ifs <;> norm_num

private theorem profileAt_eq (ψ : ℝ → ℝ) (radius t : ℝ) (frame : Sph 3 → Sph 3)
    (b : Sph 3) (v : Sph 2) (sign : Fin 2) (z : E2) :
    profileAt ψ radius t frame b v sign z =
      let w := insertionProfile ψ radius t (ContinuousLinearEquiv.refl ℝ E2) z
      w 0 • frameVector frame b v +
        ((if sign = 0 then (1 : ℝ) else -1) * w 1) • secondVector frame b v +
        w 2 • (b : Amb 3) := rfl

theorem profileAt_norm {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame) (ψ : ℝ → ℝ)
    (radius t : ℝ) (b : Sph 3) (v : Sph 2) (sign : Fin 2) (z : E2) :
    ‖profileAt ψ radius t frame b v sign z‖ =
      ‖insertionProfile ψ radius t (ContinuousLinearEquiv.refl ℝ E2) z‖ := by
  rw [profileAt_eq]
  exact (frame_combination hf b v (sign_sq sign) _).1

theorem profileAt_sub_norm {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame) (ψ : ℝ → ℝ)
    (radius t : ℝ) (b : Sph 3) (v : Sph 2) (sign : Fin 2) (z z' : E2) :
    ‖profileAt ψ radius t frame b v sign z - profileAt ψ radius t frame b v sign z'‖ =
      ‖insertionProfile ψ radius t (ContinuousLinearEquiv.refl ℝ E2) z -
        insertionProfile ψ radius t (ContinuousLinearEquiv.refl ℝ E2) z'‖ := by
  set w := insertionProfile ψ radius t (ContinuousLinearEquiv.refl ℝ E2) z with hw
  set w' := insertionProfile ψ radius t (ContinuousLinearEquiv.refl ℝ E2) z' with hw'
  rw [← (frame_combination hf b v (sign_sq sign) (w - w')).1]
  congr 1
  simp only [profileAt_eq, ← hw, ← hw', PiLp.sub_apply]
  module

/-- Away from the face centre the profile is not opposite to the base spin. -/
theorem neg_one_lt_inner_profileAt {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame)
    (ψ : ℝ → ℝ) (radius t : ℝ) (b : Sph 3) (v : Sph 2) (sign : Fin 2) {z : E2}
    (hz : z ≠ 0) :
    -1 < inner ℝ (b : Amb 3) (profileAt ψ radius t frame b v sign z) := by
  rw [profileAt_eq]
  refine lt_of_lt_of_eq ?_ (frame_combination hf b v (sign_sq sign) _).2.symm
  have hu : 0 < ‖z‖ ^ 2 := by have := norm_pos_iff.mpr hz; positivity
  have hd : 0 < ‖z‖ ^ 2 + (t * ψ (‖z‖ / radius)) ^ 2 := by positivity
  simp only [insertionProfile, ContinuousLinearEquiv.refl_apply, PiLp.toLp_apply,
    Matrix.cons_val]
  rw [lt_div_iff₀ hd]
  linarith

theorem profileAt_eq_base (ψ : ℝ → ℝ) (radius t : ℝ) (frame : Sph 3 → Sph 3)
    (b : Sph 3) (v : Sph 2) (sign : Fin 2) (z : E2)
    (h : insertionProfile ψ radius t (ContinuousLinearEquiv.refl ℝ E2) z =
      EuclideanSpace.single 2 1) :
    profileAt ψ radius t frame b v sign z = (b : Amb 3) := by
  simp [profileAt_eq, h]

/-- Uniform bounds of the round plane profile at a fixed ratio of radius to scale. -/
theorem round_profile_bounds {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ) {ratio : ℝ}
    (hratio : 1 ≤ ratio) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t →
      let q := insertionProfile ψ (ratio * t) t (ContinuousLinearEquiv.refl ℝ E2)
      (∀ z, ‖q z‖ = 1) ∧
      (∀ z, 2 * ratio * t ≤ ‖z‖ → q z = EuclideanSpace.single 2 1) ∧
      ∀ z z', ‖q z - q z'‖ ≤ C / t * ‖z - z'‖ := by
  obtain ⟨C, hC, h⟩ := InsertionProfileRegular.proof ψ hψ 1 le_rfl ratio hratio
  refine ⟨C, hC, fun t ht => ?_⟩
  intro q
  have hid : ‖(ContinuousLinearEquiv.refl ℝ E2).toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.norm_id_le
  obtain ⟨hsm, hq⟩ := h (ContinuousLinearEquiv.refl ℝ E2) hid hid
  obtain ⟨h1, h2, h3, -⟩ := hq t ht
  refine ⟨h1, h2, fun z z' => ?_⟩
  have hopen : IsOpen {p : ℝ × E2 | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have hd : ∀ x, DifferentiableAt ℝ q x := fun x => by
    have hp := (hsm.contDiffAt (hopen.mem_nhds (x := (t, x)) ht)).differentiableAt (by simp)
    exact hp.comp x ((differentiableAt_const t).prodMk differentiableAt_id)
  have hb : ∀ x, ‖fderiv ℝ q x‖ ≤ C / t := fun x => by
    have := h3 1 le_rfl (by norm_num) x
    rwa [norm_iteratedFDeriv_one, pow_one] at this
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hd x) (fun x _ => hb x)
    (Set.mem_univ z') (Set.mem_univ z)

variable {R : ℕ}

/-- A rotated spin keeps its distance to the base spin, now measured from the profile. -/
theorem insertionMap_dist_profile {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame) (ψ : ℝ → ℝ)
    (radius t : ℝ) (p base : Site R R) (v : Sph 2) (sign : Fin 2) (q : Spins R 3)
    (x : Site R R) (hz : faceOffset p x ≠ 0)
    (hw : ‖profileAt ψ radius t frame (q base) v sign (faceOffset p x)‖ = 1) :
    ‖(insertionMap ψ radius t frame p base v sign q x : Amb 3) -
        profileAt ψ radius t frame (q base) v sign (faceOffset p x)‖ =
      ‖(q x : Amb 3) - (q base : Amb 3)‖ := by
  set w := profileAt ψ radius t frame (q base) v sign (faceOffset p x) with hwdef
  have hinner : -1 < inner ℝ (q base : Amb 3) w :=
    neg_one_lt_inner_profileAt hf ψ radius t (q base) v sign hz
  obtain ⟨hiso, himage, -, -, -⟩ := Bg.ShortestRotation.proof 3 (q base)
    ⟨w, mem_sphere_zero_iff_norm.mpr hw⟩ hinner
  have ha : ‖Bg.shortestRotation (q base : Amb 3) w (q x : Amb 3)‖ = 1 := by
    rw [hiso, norm_eq_of_mem_sphere]
  have hne : Bg.shortestRotation (q base : Amb 3) w (q x : Amb 3) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at ha; exact zero_ne_one ha
  have hval : (insertionMap ψ radius t frame p base v sign q x : Amb 3) =
      Bg.shortestRotation (q base : Amb 3) w (q x : Amb 3) := by
    simp only [insertionMap, ← hwdef]
    rw [dite_eq_left hne]
    change hat _ = _
    rw [hat, ha, inv_one, one_smul]
  have himage' : Bg.shortestRotation (q base : Amb 3) w (q base : Amb 3) = w := himage
  calc
    _ = ‖Bg.shortestRotation (q base : Amb 3) w (q x : Amb 3) -
        Bg.shortestRotation (q base : Amb 3) w (q base : Amb 3)‖ := by rw [hval, himage']
    _ = _ := by rw [← map_sub]; exact hiso _

end SigmaModel.DelInsertionImage
