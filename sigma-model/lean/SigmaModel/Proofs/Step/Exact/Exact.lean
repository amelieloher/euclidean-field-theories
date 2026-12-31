module

public import SigmaModel.Statements.Step.Formal
import SigmaModel.Proofs.Step.Exact.Adapted
import SigmaModel.Proofs.Step.Exact.Identities
import SigmaModel.Proofs.Obs.Energy.PrecisionKernel

/-! FormalExact, the exact residual, cross and defect identities (L1899–L1903). -/

public section

namespace SigmaModel

open ObsFold ObsEnergy PolynomialSums ExactKernel

theorem FormalExact.proof : FormalExact.Stmt := by
  intro 𝒞 g O sym κ C ε ε' h n a G G' _ _ T T' hT
  let I := formalInput n 𝒞.c₀ sym g O a T T'
  obtain ⟨hex, b, hb⟩ := exact_folded_small h T T' hT
  have hSmall : I.ops.SmallOn I.grid I.fine I.coarse 0 b := hb
  obtain ⟨hrows, hrows', hM, _, _⟩ := input_kernel_bounds I le_rfl hSmall
  have hpred : AbsBound I.ops.pred :=
    AbsBound.of_weighted le_rfl (fun _ _ => dist_nonneg T _ _) hb.pred
  have havg : AbsBound I.ops.avg :=
    AbsBound.of_weighted le_rfl (fun _ _ => dist_nonneg T _ _) hb.avg
  have hN : AbsBound I.ops.isoN :=
    AbsBound.of_weighted le_rfl (fun _ _ => dist_nonneg T' _ _) hb.isoN
  have hfine := uniform_fineSpin I le_rfl hSmall
  have hD : ExactData I := ⟨hex, hrows, hrows', hpred, havg, hM, hN, hfine⟩
  refine ⟨folded_average_mass h T T', ?_, cross_eq hD, defect_eq hD, normal_eq hD⟩
  intro q hq d r Y
  apply physical_eq hD _ d r Y
  rcases hq with rfl | rfl
  · exact uniform_vec_reindex uniform_outSpin I.parent
  · exact hfine

end SigmaModel
