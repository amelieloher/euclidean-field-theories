module

public import SigmaModel.Proofs.Mob.TrialProjected.Inputs

/-! Restoring the original rotation profile, L5549–L5551. -/

public section

open MeasureTheory Real
open scoped ENNReal

namespace SigmaModel.MobTrialProjectedProof

open MobTrialDifference MobTrialGradientProof

theorem fixed_finish {n R Sside sfine : ℕ} [NeZero R]
    (hn : 3 ≤ n) (hs : 0 < Sside) (hfit : 2*Sside ≤ R)
    (β t b p : ℝ) (hp : 2 ≤ p) (hb : 1 < b) (a : Site R R) (bprof : Site R R → ℂ)
    {C Cf Cd : ℝ} (hC : 0 ≤ C) (hCf : 0 ≤ Cf) (hCd : 0 ≤ Cd)
    (hprofile : ∀ x ∈ square a Sside, (Sside : ℝ)*‖bprof x‖ ≤ C)
    (hfine : MobExteriorBound (n := n) β (square a Sside) p (Cf*mobEpsilon b) fun η E =>
      let e := mobRightDir a Sside η
      ‖mobTrialProjected β t (square a Sside) η (mobTrialRotation e)
        (fun x => ((costCellOf a sfine x).card : ℂ)⁻¹ * ∑ y ∈ costCellOf a sfine x, bprof y)‖^2 ≤
        ‖Matrix.toEuclideanLin (mobTrialRotation e) e‖^2 *
          ∑ x ∈ square a Sside, ‖bprof x‖^2 + E)
    (hdiff : MobExteriorBound (n := n) β (square a Sside) (2*p) (Cd*b^(-2 : ℝ)) fun η E =>
      let A := mobTrialRotation (mobRightDir a Sside η)
      ‖mobTrialProjected β t (square a Sside) η A bprof -
        mobTrialProjected β t (square a Sside) η A
          (fun x => ((costCellOf a sfine x).card : ℂ)⁻¹ *
            ∑ y ∈ costCellOf a sfine x, bprof y)‖ ≤ E) :
    MobExteriorBound (n := n) β (square a Sside) p ((4*C^2+2*Cf+2*Cd^2)*mobEpsilon b)
      fun η E =>
        let e := mobRightDir a Sside η
        ‖mobTrialProjected β t (square a Sside) η (mobTrialRotation e) bprof‖^2 ≤
          ‖Matrix.toEuclideanLin (mobTrialRotation e) e‖^2 *
            ∑ x ∈ square a Sside, ‖bprof x‖^2 + E := by
  let Q := square a Sside
  have hε := epsilon_bounds hb.le
  let V (η : Config (Site R R) n) := mobTrialProjected β (t) Q η
    (mobTrialRotation (mobRightDir a (Sside) η)) bprof
  let W (η : Config (Site R R) n) := mobTrialProjected β (t) Q η
    (mobTrialRotation (mobRightDir a (Sside) η))
    (fun x => ((costCellOf a (sfine) x).card : ℂ)⁻¹ * ∑ y ∈ costCellOf a (sfine) x, bprof y)
  let S (η : Config (Site R R) n) :=
    ‖Matrix.toEuclideanLin (mobTrialRotation (mobRightDir a (Sside) η))
      (mobRightDir a (Sside) η)‖^2 * ∑ x ∈ Q, ‖bprof x‖^2
  have hS (η : Config (Site R R) n) : S η ≤ 4*C^2 := by
    have hN := trial_rotation_norm (by omega : 0 < n) (mobRightDir a (Sside) η)
      (meanDir_norm_le _ _)
    have h := MobResidualProof.rotation_sq_le (mobTrialRotation (mobRightDir a (Sside) η))
      (mobRightDir a (Sside) η)
    have he := meanDir_norm_le η (square (a + (((Sside : ℕ) : ZMod R), 0)) (Sside))
    change ‖mobRightDir a (Sside) η‖ ≤ 1 at he
    have hq : ‖mobRightDir a Sside η‖^2 ≤ 1 := by
      nlinarith [norm_nonneg (mobRightDir a Sside η)]
    have hc : ‖Matrix.toEuclideanLin (mobTrialRotation (mobRightDir a (Sside) η))
        (mobRightDir a (Sside) η)‖^2 ≤ 4 := by
      nlinarith [mul_le_mul_of_nonneg_right hN (sq_nonneg ‖mobRightDir a (Sside) η‖)]
    have hsum := profile_sum_le a hs (by omega : Sside ≤ R)
      bprof hC (by simpa only [Nat.cast_pow] using hprofile)
    exact mul_le_mul hc hsum (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  have hDiff' : MobExteriorBound (n := n) β Q (2*p) (Cd*mobEpsilon b)
      fun η E => ‖V η‖ ≤ ‖W η‖ + E := by
    obtain ⟨G,hm,he,hnorm,ha⟩ := hdiff
    refine ⟨G,hm,he,hnorm.trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
    · gcongr
      exact rpow_le_rpow_of_exponent_le hb.le (by norm_num)
    · filter_upwards [ha] with η he
      refine ⟨he.1, ?_⟩
      have htriangle := norm_sub_norm_le (V η) (W η)
      have hh : ‖V η-W η‖ ≤ G η := he.2
      linarith
  exact restore_envelope (by omega : 0 < n) β Q (by linarith : 1 ≤ p) hε.1 hε.2.1
    hCf hCd (by positivity : 0 ≤ 4*C^2)
    (fun η => ‖V η‖) (fun η => ‖W η‖) S hS (fun _ => norm_nonneg _)
    hfine hDiff'


end SigmaModel.MobTrialProjectedProof
