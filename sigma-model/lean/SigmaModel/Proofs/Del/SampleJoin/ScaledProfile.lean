module

public import SigmaModel.Defs.JoinCont.Path
public import SigmaModel.Proofs.Geom.Profile.Regular
public import SigmaModel.Proofs.Del.SampleJoin.Modulus

/-!
# Uniform jets of the unit-scale profile for DelSampleJoin

The shrinking lattice profile is sampled at spacing 1/t from this family,
P2:L4509–4514.
-/

public section

namespace SigmaModel.DelSampleJoin

open Set Filter
open scoped Topology

noncomputable section

@[expose] def unitProfile (ψ : ℝ → ℝ) (D : ℝ) (A : E2 ≃ₗᵢ[ℝ] E2)
    (O : Amb 3 ≃ₗᵢ[ℝ] Amb 3) (b : E2) : JoinContField :=
  fun x => O (insertionProfile ψ D 1 A.toContinuousLinearEquiv (x + b))

private theorem isometry_comp_norm_le (L : E2 →L[ℝ] Amb 3) (A : E2 ≃ₗᵢ[ℝ] E2)
    (O : Amb 3 ≃ₗᵢ[ℝ] Amb 3) :
    ‖(O : Amb 3 →L[ℝ] Amb 3).comp (L.comp (A.toContinuousLinearEquiv : E2 →L[ℝ] E2))‖ ≤ ‖L‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe,
    ContinuousLinearEquiv.coe_coe,
    O.norm_map, ← A.norm_map x]
  exact L.le_opNorm (A x)

/-- Uniform bounds and a common modulus for rotations and bounded shifts of the
unit-scale profile on a prescribed disk. -/
theorem unitProfile_bounds {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ) {D : ℝ} (hD : 1 ≤ D) (rad : ℝ) :
    ∃ B ≥ (1 : ℝ), ∃ ω : ℝ → ℝ, (∀ a, 0 ≤ ω a) ∧
      Tendsto ω (𝓝[>] 0) (𝓝 0) ∧
      ∀ (A : E2 ≃ₗᵢ[ℝ] E2) (O : Amb 3 ≃ₗᵢ[ℝ] Amb 3) (b : E2), ‖b‖ ≤ 1 →
        let p := unitProfile ψ D A O b
        JoinContRegular rad p ∧
        EqOn p (fun _ => O (EuclideanSpace.single 2 1)) (joinContDisk (2 * D + 2))ᶜ ∧
        (∀ x ∈ joinContRegion rad, ‖fderiv ℝ p x‖ ≤ B) ∧
        ∀ x ∈ joinContRegion rad, ∀ y ∈ joinContRegion rad,
          ‖fderiv ℝ p x - fderiv ℝ p y‖ ≤ ω ‖x - y‖ := by
  let e := ContinuousLinearEquiv.refl ℝ E2
  let u := insertionProfile ψ D 1 e
  obtain ⟨_, _, hreg⟩ := InsertionProfileRegular.proof ψ hψ 1 le_rfl D hD
  have hnorm : ‖e.toContinuousLinearMap‖ ≤ 1 := by
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simp [e])
  have hnorm' : ‖e.symm.toContinuousLinearMap‖ ≤ 1 := by simp [e]
  obtain ⟨hs, hbnds⟩ := hreg e hnorm hnorm'
  obtain ⟨hunit, hfar, _, _⟩ := hbnds 1 zero_lt_one
  simp only [mul_one] at hunit hfar
  have hu : ContDiff ℝ 2 u := by
    rw [contDiff_iff_contDiffAt]
    intro x
    have hAt := (hs (1, x) (by norm_num)).contDiffAt
      ((isOpen_lt continuous_const continuous_fst).mem_nhds (by norm_num : 0 < (1 : ℝ)))
    simpa only [u, mul_one, Function.comp_def, Prod.fst, Prod.snd] using
      (hAt.of_le (by
        change ((2 : ENat) : WithTop ENat) ≤ ↑(⊤ : ENat)
        exact WithTop.coe_le_coe.mpr le_top : (2 : WithTop ENat) ≤ ↑(⊤ : ENat))).comp x
        (contDiffAt_const.prodMk contDiffAt_id)
  let S := joinContDisk (rad + 3)
  have hS : IsCompact S := isCompact_closedBall _ _
  have hcont : Continuous (fun p : Unit × E2 => fderiv ℝ u p.2) :=
    (hu.continuous_fderiv (by norm_num)).comp continuous_snd
  obtain ⟨B, hB, ω, hω, hωlim, hBnd, hMod⟩ := exists_spatial_modulus
    (isCompact_univ (X := Unit)) hS hcont.continuousOn
  refine ⟨B, hB, ω, hω, hωlim, fun A O b hb => ?_⟩
  let p := unitProfile ψ D A O b
  have heq : p = fun x => O (u (A (x + b))) := by
    funext x
    change O (insertionProfile ψ D 1 A.toContinuousLinearEquiv (x + b)) =
      O (insertionProfile ψ D 1 e (A (x + b)))
    congr 1
    simp only [insertionProfile, e, ContinuousLinearEquiv.refl_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, A.norm_map]
  have huA : JoinContRegular rad p := by
    rw [heq]
    refine ⟨?_, fun x _ => (O.norm_map _).trans (hunit _)⟩
    exact (O.contDiff.comp (hu.comp (A.contDiff.comp (contDiff_id.add contDiff_const)))).contDiffOn
  have hfar' : EqOn p (fun _ => O (EuclideanSpace.single 2 1)) (joinContDisk (2 * D + 2))ᶜ := by
    intro x hx
    have hnx : 2 * D + 2 < ‖x‖ := by
      simpa only [mem_compl_iff, joinContDisk, Metric.mem_closedBall,
        dist_zero_right, not_le] using hx
    have hnorm_add := norm_sub_norm_le x (-(b : E2))
    rw [norm_neg, sub_neg_eq_add] at hnorm_add
    rw [heq]
    exact congrArg O (hfar (A (x + b)) (by rw [A.norm_map]; linarith))
  have hder (x : E2) :
      fderiv ℝ p x =
      (O : Amb 3 →L[ℝ] Amb 3).comp
        ((fderiv ℝ u (A (x + b))).comp (A.toContinuousLinearEquiv : E2 →L[ℝ] E2)) := by
    rw [heq]
    change fderiv ℝ (O ∘ fun y => u (A (y + b))) x = _
    rw [O.comp_fderiv]
    congr 1
    have ha : fderiv ℝ (fun y => u (A y)) (x + b) =
        (fderiv ℝ u (A (x + b))).comp (A.toContinuousLinearEquiv : E2 →L[ℝ] E2) :=
      by
        change fderiv ℝ (u ∘ A.toContinuousLinearEquiv) (x + b) = _
        exact A.toContinuousLinearEquiv.comp_right_fderiv (f := u) (x := x + b)
    have ht := fderiv_comp_sub (𝕜 := ℝ) (f := fun y => u (A y)) (x := x) (-b)
    simp only [sub_neg_eq_add] at ht
    exact ht.trans ha
  have hmem (x : E2) (hx : x ∈ joinContRegion rad) : A (x + b) ∈ S := by
    rw [joinContRegion, Metric.mem_ball, dist_zero_right] at hx
    rw [show S = joinContDisk (rad + 3) from rfl, joinContDisk, Metric.mem_closedBall,
      dist_zero_right, A.norm_map]
    linarith [norm_add_le x b]
  refine ⟨huA, hfar', fun x hx => ?_, fun x hx y hy => ?_⟩
  · rw [hder]
    exact (isometry_comp_norm_le _ A O).trans (hBnd () (mem_univ _) _ (hmem x hx))
  · have he : fderiv ℝ p x - fderiv ℝ p y =
        (O : Amb 3 →L[ℝ] Amb 3).comp
          ((fderiv ℝ u (A (x + b)) - fderiv ℝ u (A (y + b))).comp
            (A.toContinuousLinearEquiv : E2 →L[ℝ] E2)) := by
      rw [hder, hder]
      ext i
      simp
    rw [he]
    refine (isometry_comp_norm_le _ A O).trans ?_
    have hm := hMod () (mem_univ _) () (mem_univ _) _ (hmem x hx) _ (hmem y hy)
    have hdist : dist (A (x + b)) (A (y + b)) = ‖x - y‖ := by
      rw [A.dist_map, dist_add_right, dist_eq_norm]
    rw [hdist] at hm
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans hm

end
end SigmaModel.DelSampleJoin
