module

public import SigmaModel.Proofs.Del.SampleJoin.FlatPatch
public import SigmaModel.Proofs.Del.SampleJoin.ShrinkSample
public import SigmaModel.Proofs.Geom.Profile.Regular

/-!
# Reading the moved continuum profile as a lattice profile

DelSampleJoin uses the same profile on both sides of the change to the lattice
scale parameter in P2:L4509–4511.
-/

public section

namespace SigmaModel.DelSampleJoin

open Compact Del Set

theorem scaledProfile_eq_physical {ψ : ℝ → ℝ} {D s h : ℝ} (hs : 0 < s) (hh : 0 < h)
    (A : E2 ≃L[ℝ] E2) (x : E2) :
    insertionProfile ψ (D * (s / h)) (s / h) A x =
      insertionProfile ψ (D * s) s A (h • x) := by
  rw [insertionProfile_rescale ψ (div_pos hs hh), insertionProfile_rescale ψ hs, smul_smul]
  congr 2
  field_simp

theorem profileSample_physical {R : ℕ} [NeZero R] {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ)
    {D s h : ℝ} (hD : 1 ≤ D) (hs : 0 < s) (hh : 0 < h)
    (A : E2 ≃ₗᵢ[ℝ] E2) (O : Amb 3 ≃ₗᵢ[ℝ] Amb 3) (q : Spins R 3)
    {o p x : Site R R} (hside : 2 * (siteDist x o + siteDist p o) < R)
    (hflat : (q x : Amb 3) = O (EuclideanSpace.single 2 1)) :
    (profileSample ψ D (s / h) p A O q x : Amb 3) =
      O (insertionProfile ψ (D * s) s A.toContinuousLinearEquiv
        (nodePoint h o x - facePoint h o p)) := by
  obtain ⟨_, _, hr⟩ := InsertionProfileRegular.proof ψ hψ 1 le_rfl D hD
  have hf := (hr A.toContinuousLinearEquiv A.toLinearIsometry.norm_toContinuousLinearMap_le
    A.symm.toLinearIsometry.norm_toContinuousLinearMap_le).2 (s / h) (div_pos hs hh)
  rw [profileSample_apply_flat hflat (hf.1 _)
    (fun h => hf.2.1 _ (by linarith only [h])),
    nodePoint_sub_facePoint h hside, scaledProfile_eq_physical hs hh]

/-- The round side of a continuum jump is exactly the profile patched into the
flat side. The equality holds at the edge of the disk as well. -/
theorem joinContInsertion_eq_flatPatch {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ)
    {D s : ℝ} (hD : 1 ≤ D) (hs : 0 < s) {z : E2}
    (A : E2 ≃ₗᵢ[ℝ] E2) (O : Amb 3 ≃ₗᵢ[ℝ] Amb 3)
    {flat round : JoinContField}
    (hform : ∀ x ∈ Metric.closedBall z (3 * D * s),
      flat x = O (EuclideanSpace.single 2 1) ∧
        round x = O (insertionProfile ψ (D * s) s A.toContinuousLinearEquiv (x - z)))
    (hoff : EqOn flat round (Metric.closedBall z (3 * D * s))ᶜ) :
    round = flatPatch flat
      (fun x => O (insertionProfile ψ (D * s) s A.toContinuousLinearEquiv (x - z)))
      (O (EuclideanSpace.single 2 1)) := by
  funext x
  by_cases hx : x ∈ Metric.closedBall z (3 * D * s)
  · simp [flatPatch, (hform x hx).1, (hform x hx).2]
  · have hx' : (3 * D * s) < ‖x - z‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    obtain ⟨_, _, hreg⟩ := InsertionProfileRegular.proof ψ hψ 1 le_rfl D hD
    have hn := (hreg A.toContinuousLinearEquiv A.toLinearIsometry.norm_toContinuousLinearMap_le
      A.symm.toLinearIsometry.norm_toContinuousLinearMap_le).2 s hs
    simp only [flatPatch]
    rw [hn.2.1 _ (by nlinarith only [hx', mul_nonneg (zero_le_one.trans hD) hs.le]),
      sub_self, add_zero]
    exact (hoff hx).symm

end SigmaModel.DelSampleJoin
