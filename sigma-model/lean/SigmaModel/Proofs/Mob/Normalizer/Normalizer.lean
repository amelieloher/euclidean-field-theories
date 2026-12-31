module

public import SigmaModel.Statements.Mob.Direction
public import SigmaModel.Proofs.Mob.Normalizer.Mollifier
public import SigmaModel.Proofs.Mob.Normalizer.Radial

/-! Proof of `MobNormalizer.Stmt` from the radial smoothing at L5297–L5303. -/

public section

namespace SigmaModel

open Filter

theorem MobNormalizer.proof : MobNormalizer.Stmt := by
  refine ⟨MobNormalizer.exists_mollifier, ?_⟩
  intro n ρ hρ c b hc hb hsmall
  have ha : 0 < c * mobEpsilon b := by
    exact mul_pos hc (Real.rpow_pos_of_pos (by linarith) _)
  have hδ : 0 < 1 - 3 * c * mobEpsilon b := by linarith
  have hu : 0 < 1 - 4 * c * mobEpsilon b := by linarith
  have hpos (r : ℝ) : 0 < mobDenom ρ c b r :=
    hδ.trans_le (MobNormalizer.denom_lower hρ c b r)
  refine ⟨?_, ?_⟩
  · exact MobNormalizer.radial_contDiff (MobNormalizer.denom_smooth hρ ha.ne')
      (fun r _ => (hpos r).ne') hu
      (fun r _ hr => MobNormalizer.denom_const hρ ha.le hr.le)
  · intro z
    refine ⟨?_, ?_, ?_⟩
    · rw [mobNormalize, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hpos _).le)]
      rw [mul_comm, ← div_eq_mul_inv]
      exact (div_le_one (hpos _)).mpr (MobNormalizer.denom_ge_radius hρ c b _)
    · apply norm_fderiv_le_of_lip' ℝ (inv_nonneg.mpr hδ.le)
      exact Eventually.of_forall fun x => MobNormalizer.radial_norm_sub_le hδ
        (fun r _ => MobNormalizer.denom_lower hρ c b r)
        (fun r _ => MobNormalizer.denom_ge_radius hρ c b r)
        (fun _ _ _ hrs => MobNormalizer.denom_increment hρ c b hrs) x z
    · intro hz
      rw [mobNormalize, MobNormalizer.denom_exact hρ ha.le hz]

end SigmaModel
