module

public import SigmaModel.Statements.Count.Intrinsic
import SigmaModel.Proofs.Spin.Rough.Kinetic
import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry

/-!
# CountRootCosine

L334–L337, L2664 and L6944. The folded Gram identity gives the cosine energy
for a single supplied root, using the restored energy of Spin/Rough/Kinetic.lean.
-/

public section

namespace SigmaModel

theorem CountRootCosine.proof : CountRootCosine.Stmt := by
  intro n w _ hw Cl κ ε hCl hκ hε e v h θ
  let F : FormClass := { Cl.F with
    rate := min Cl.F.rate Cl.c
    rate_pos := lt_min Cl.F.rate_pos hCl.c_pos }
  have hf : IsForm F κ := by
    refine ⟨?_, hκ.turn, hκ.elliptic, hκ.expand⟩
    intro A
    refine (Finset.sum_le_sum fun z _ => ?_).trans (hκ.decay A)
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (ObsTorus.euclNorm_nonneg z)
  have hr : ε.IsRoot κ Cl.c₀ F.rate Cl.B := by
    refine ⟨hε.symm, hε.form, hε.nonneg, ?_, hε.turn⟩
    intro A
    refine (Finset.sum_le_sum fun z _ => ?_).trans (hε.bound A)
    apply mul_le_mul_of_nonneg_right
    · apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) (ObsTorus.euclNorm_nonneg z)
    · positivity
  have hc₀ : 0 ≤ Cl.c₀ := by linarith [hCl.d_pos, hCl.d_lt]
  let S := StepGeometry.ofRoots Cl.c₀ Cl.d Cl.R fun _ => ε
  let T := Periods.square w w
  have hroot : EdgeCoef.IsRoot (fun z μ ν => S.edge 0 (toPlane z) μ ν)
      κ S.c₀ F.rate Cl.B := by
    simpa only [S, StepGeometry.ofRoots, LocSiteSums.toLattice_toPlane] using hr
  change SpinRough.restoredKinetic T S 0 (fun x => tilt h (θ x)) = _
  rw [SpinRough.restored_energy_eq T hf hc₀ hroot]
  have he : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, h.norm_e, one_pow]
  have hv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, h.norm_v, one_pow]
  have hve : inner ℝ v e = 0 := (real_inner_comm _ _).trans h.orth
  congr 1
  refine Finset.sum_congr rfl fun x _ => tsum_congr fun z => ?_
  congr 1
  simp only [tilt, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, he, hv, h.orth, hve, mul_one, mul_zero, add_zero, zero_add]
  rw [Real.cos_sub]
  ac_rfl

end SigmaModel
