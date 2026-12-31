module

public import SigmaModel.Proofs.Del.MicroscopicInsertion.Profile
public import SigmaModel.Proofs.Del.MicroscopicInsertion.Box
import SigmaModel.Proofs.Del.MicroscopicInsertion.Rotation
import SigmaModel.Proofs.Bg.Sphere.Shortest.Smooth
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform speed at fixed radius for DelMicroscopicInsertion, P2:L3960 and L3997. -/

public section

namespace SigmaModel.DelMicroscopicInsertion

open Del Compact Bg DelInsertionImage DelMicroscopicProfileEnergy

noncomputable section

private def pole : Amb 3 := EuclideanSpace.single 2 1

private def planeRotation (ψ : ℝ → ℝ) (r s : ℝ) (z : E2) (u : ℝ) :
    Amb 3 →L[ℝ] Amb 3 :=
  shortestRotation pole (insertionProfile ψ r (u * s) (ContinuousLinearEquiv.refl ℝ E2) z)

private theorem planeRotation_smooth (ψ : ℝ → ℝ) (r s : ℝ) {z : E2} (hz : z ≠ 0) :
    ContDiff ℝ (⊤ : ℕ∞) (planeRotation ψ r s z) := by
  apply contDiffOn_univ.mp
  apply Shortest.rotation_contDiffOn contDiffOn_const (plane_scale_smooth ψ r s hz).contDiffOn
  intro u _
  have hd : 0 < ‖z‖ ^ 2 + (u * s * ψ (‖z‖ / r)) ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz)) (sq_nonneg _)
  rw [pole, EuclideanSpace.inner_single_left]
  simp only [map_one, one_mul]
  change -1 < (‖z‖ ^ 2 - (u * s * ψ (‖z‖ / r)) ^ 2) /
    (‖z‖ ^ 2 + (u * s * ψ (‖z‖ / r)) ^ 2)
  rw [lt_div_iff₀ hd]
  linarith [sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz)]

private theorem planeRotation_speed (ψ : ℝ → ℝ) (r s : ℝ) (z : E2) :
    ∃ M : ℝ, 0 ≤ M ∧ (z ≠ 0 → ∀ u v : ℝ, u ∈ Set.Icc 0 1 → v ∈ Set.Icc 0 1 →
      ‖planeRotation ψ r s z u - planeRotation ψ r s z v‖ ≤ M * |u - v|) := by
  by_cases hz : z = 0
  · exact ⟨0, le_rfl, fun h => (h hz).elim⟩
  have hs := planeRotation_smooth ψ r s hz
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hs.continuous_deriv (by simp)).continuousOn
  refine ⟨max 0 M, le_max_left _ _, fun _ u v hu hv => ?_⟩
  have hd (w : ℝ) (_ : w ∈ Set.Icc (0 : ℝ) 1) :
      DifferentiableAt ℝ (planeRotation ψ r s z) w := hs.differentiable (by simp) w
  have hb (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) :
      ‖deriv (planeRotation ψ r s z) w‖ ≤ max 0 M := (hM w hw).trans (le_max_right _ _)
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le hd hb hv hu

private theorem coord_conjugate {R : ℕ} {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ)
    {r : ℝ} (hr : 0 < r) {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame)
    (s : ℝ) (p base x : Site R R) (v : Sph 2) (sign : Fin 2) (q : Spins R 3) :
    let A := (profileIsometry (q base) (hf.2 (q base)) v sign).toLinearIsometryEquiv rfl
    ∀ u : ℝ, (insertionMap ψ r (u * s) frame p base v sign q x : Amb 3) =
      A (planeRotation ψ r s (faceOffset p x) u (A.symm (q x : Amb 3))) := by
  intro A u
  rw [insertion_coord hψ hr hf, planeRotation]
  let w := insertionProfile ψ r (u * s) (ContinuousLinearEquiv.refl ℝ E2) (faceOffset p x)
  have he : shortestRotation (A pole) (A w) (A (A.symm (q x : Amb 3))) =
      A (shortestRotation pole w (A.symm (q x : Amb 3))) :=
    shortestRotation_intertwine A.toLinearIsometry pole w (A.symm (q x : Amb 3))
  rw [A.apply_symm_apply,
    show A pole = (q base : Amb 3) from profileIsometry_pole _ _ _ _,
    show A w = profileAt ψ r (u * s) frame (q base) v sign (faceOffset p x) from
      profileIsometry_apply _ _ _ _ _ _ _ _] at he
  exact he

theorem coord_smooth {R : ℕ} {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ)
    {r : ℝ} (hr : 0 < r) {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame)
    (s : ℝ) (p base x : Site R R) (v : Sph 2) (sign : Fin 2) (q : Spins R 3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ =>
      (insertionMap ψ r (u * s) frame p base v sign q x : Amb 3)) := by
  rw [funext (coord_conjugate hψ hr hf s p base x v sign q)]
  let A := (profileIsometry (q base) (hf.2 (q base)) v sign).toLinearIsometryEquiv rfl
  exact A.toContinuousLinearEquiv.contDiff.comp
    ((planeRotation_smooth ψ r s (faceOffset_ne_zero p x)).clm_apply contDiff_const)

theorem exists_speed {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ) (D s : ℝ) (hr : 0 < D * s)
    {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame) :
    ∃ M : ℝ, 0 < M ∧
      ∀ {R : ℕ} [NeZero R] (_ : Box R D s) (p base : Site R R) (v : Sph 2) (sign : Fin 2)
        (q : Spins R 3) (u w : ℝ), u ∈ Set.Icc 0 1 → w ∈ Set.Icc 0 1 → ∀ x,
        ‖(insertionMap ψ (D * s) (u * s) frame p base v sign q x : Amb 3) -
          (insertionMap ψ (D * s) (w * s) frame p base v sign q x : Amb 3)‖ ≤ M * |u - w| := by
  classical
  let N := boxWidth D s
  let K := Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N
  choose M hM hspeed using fun z : ℤ × ℤ => planeRotation_speed ψ (D * s) s (faceSite z)
  let M₀ := 1 + ∑ z ∈ K, M z
  have hM₀ : 0 < M₀ := by
    have hsum : 0 ≤ ∑ z ∈ K, M z := Finset.sum_nonneg (fun z _ => hM z)
    dsimp [M₀]
    linarith
  refine ⟨M₀, hM₀, fun {R} _ hbox p base v sign q u w hu hw x => ?_⟩
  by_cases hx : 2 * (D * s) ≤ ‖faceOffset p x‖
  · rw [insertion_fixed hψ hr hf _ _ _ _ _ _ _ (Or.inr hx),
      insertion_fixed hψ hr hf _ _ _ _ _ _ _ (Or.inr hx), sub_self, norm_zero]
    positivity
  have hn : 2 * (D * s) + 1/2 ≤ (N : ℝ) := by
    dsimp [N]
    linarith [hbox.wide, hbox.radius_one]
  obtain ⟨i, j, hi, hj, hxy⟩ := inBox_of_norm_le (le_of_not_ge hx) hn
  have hxy' : faceOffset p x = faceSite (i, j) := by
    rw [hxy]
    exact faceOffset_box p hi hj hbox.long
  have hij : (i, j) ∈ K := by
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr (abs_le.mp hi), Finset.mem_Icc.mpr (abs_le.mp hj)⟩
  have hle : M (i, j) ≤ M₀ := by
    exact (Finset.single_le_sum (fun z _ => hM z) hij).trans (by dsimp [M₀]; linarith)
  rw [coord_conjugate hψ hr hf s p base x v sign q u,
    coord_conjugate hψ hr hf s p base x v sign q w, ← map_sub, LinearIsometryEquiv.norm_map, hxy']
  let A := (profileIsometry (q base) (hf.2 (q base)) v sign).toLinearIsometryEquiv rfl
  rw [← sub_apply]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [show ‖A.symm (q x : Amb 3)‖ = 1 by simp]
  rw [mul_one]
  exact (hspeed (i, j) (hxy' ▸ faceOffset_ne_zero p x) u w hu hw).trans
    (mul_le_mul_of_nonneg_right hle (abs_nonneg _))

end

end SigmaModel.DelMicroscopicInsertion
