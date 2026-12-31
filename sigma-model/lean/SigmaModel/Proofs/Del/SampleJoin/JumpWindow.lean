module

public import SigmaModel.Proofs.Del.SampleJoin.FlatWindow
public import SigmaModel.Proofs.Del.SampleJoin.PatchWindow
public import SigmaModel.Proofs.Del.SampleJoin.PhysicalProfile

/-!
# Identifying the rounded endpoint in DelSampleJoin

The rounded profile reads exactly as the initial configuration of the
logarithmic lattice shrink, on the flat window and on its exterior,
P2:L4509–4515.
-/

public section

namespace SigmaModel.DelSampleJoin

open Del Compact Set

variable {R : ℕ} [NeZero R]

theorem rounded_profile_eq_sample {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ)
    {D D' s h r δ : ℝ} (hD : 1 ≤ D) (hDD : 10000 * (D + 1) ≤ D')
    {t : Tests} {o p : Site R R} (W : PatchWindow t o r h δ) (hs : h ≤ s)
    {z : E2} (hz : ‖facePoint h o p - z‖ ≤ h)
    (hdisc : Metric.closedBall z (3 * D' * s) ⊆ Metric.ball 0 r)
    (A : E2 ≃ₗᵢ[ℝ] E2) (O : Amb 3 ≃ₗᵢ[ℝ] Amb 3)
    {v : JoinContField} (hv : JoinContRegular (bufferRadius r) v)
    (he : EqOn v W.anchor (Metric.ball (0 : E2) r)ᶜ)
    (hflat : EqOn v (fun _ => O (EuclideanSpace.single 2 1)) (Metric.closedBall z (3 * D' * s))) :
    let w := flatPatch v (fun x => O (insertionProfile ψ (D * s) s A.toContinuousLinearEquiv
      (x - facePoint h o p))) (O (EuclideanSpace.single 2 1))
    JoinContRegular (bufferRadius r) w → EqOn w W.anchor (Metric.ball (0 : E2) r)ᶜ →
    W.sample w = profileSample ψ D (s / h) p A O (W.sample v) := by
  intro w hw hew
  let F := ball p (Nat.ceil (100 * (2 * D + 12) * (s / h)))
  let P := sampleSupport o r h
  have hside := W.side_for_increment
  have hF (x : Site R R) (hx : x ∈ F) := flat_window_nodes hD hDD W.hg hs W.hsmall W.radius
    hside hz hdisc x hx
  have hsub (x : Site R R) (hx : x ∈ F) : x ∈ P := by
    apply mem_ball_of_norm_nodePoint_le W.hg
    exact (by simpa only [Metric.mem_ball, dist_zero_right] using hdisc (hF x hx).1 : ‖_‖ < r).le
  have hs₀ := W.hg.trans_le hs
  obtain ⟨_, _, hreg⟩ := InsertionProfileRegular.proof ψ hψ 1 le_rfl D hD
  have hA := A.toLinearIsometry.norm_toContinuousLinearMap_le
  have hA' := A.symm.toLinearIsometry.norm_toContinuousLinearMap_le
  have hfar := ((hreg A.toContinuousLinearEquiv hA hA').2 s hs₀).2.1
  funext x
  by_cases hx : x ∈ F
  · have hread := W.support_subset_window (hsub x hx)
    have hvx := W.sample_reads hv he x hread
    rw [hflat ((hF x hx).1)] at hvx
    apply Subtype.ext
    rw [W.sample_reads hw hew x hread, profileSample_physical hψ hD hs₀ W.hg A O
      (W.sample v) (hF x hx).2 hvx]
    change v (nodePoint h o x) + (_ - O (EuclideanSpace.single 2 1)) = _
    rw [hflat ((hF x hx).1), add_sub_cancel]
  · have hout : 2 * (D * (s / h)) ≤ ‖faceOffset p x‖ := by
      by_contra! h
      exact hx (flat_window_of_faceOffset hD W.hg hs (by linarith))
    rw [profileSample_apply_off hout]
    by_cases hxP : x ∈ P
    · have hp : p ∈ F := by
        rw [JoinCutoff.mem_ball_iff, JoinCutoff.radius_eq_maxDist]
        simp [siteMaxDist]
      have hside' : 2 * (siteDist x o + siteDist p o) < R := by
        have hxp := siteDist_le_of_mem_ball hxP
        have hpp := siteDist_le_of_mem_ball (hsub p hp)
        have hceil := (Nat.ceil_lt_add_one (div_nonneg (by linarith [W.radius] : 0 ≤ r)
          W.hg.le)).le
        have hprod := mul_le_mul_of_nonneg_right hceil W.hg.le
        rw [add_mul, div_mul_cancel₀ _ W.hg.ne', one_mul] at hprod
        have hb : 2 * (siteDist x o + siteDist p o) ≤ 8 * Nat.ceil (r / h) := by omega
        have hc : (2 : ℝ) * ((siteDist x o : ℝ) + siteDist p o) ≤ 8 * (Nat.ceil (r / h) : ℝ) :=
          by exact_mod_cast hb
        have hbig := (div_lt_iff₀ W.hg).mp hside
        have hr' : (2 : ℝ) * ((siteDist x o : ℝ) + siteDist p o) < R := by
          apply (mul_lt_mul_iff_left₀ W.hg).mp
          nlinarith only [mul_le_mul_of_nonneg_right hc W.hg.le, hbig, hprod, W.radius, W.hsmall]
        exact_mod_cast hr'
      have hsep : 2 * D * s ≤ ‖nodePoint h o x - facePoint h o p‖ := by
        rw [nodePoint_sub_facePoint h hside', norm_smul, Real.norm_of_nonneg W.hg.le]
        have hn := mul_le_mul_of_nonneg_left hout W.hg.le
        have he : h * (2 * (D * (s / h))) = 2 * D * s := by field_simp [W.hg.ne']
        rwa [he] at hn
      apply Subtype.ext
      have hread := W.support_subset_window hxP
      rw [W.sample_reads hw hew x hread, W.sample_reads hv he x hread]
      change v (nodePoint h o x) + (_ - O (EuclideanSpace.single 2 1)) = _
      simp only [hfar _ hsep, sub_self, add_zero]
    · exact (W.sample_off w x hxP).symm.trans (W.sample_off v x hxP)

end SigmaModel.DelSampleJoin
