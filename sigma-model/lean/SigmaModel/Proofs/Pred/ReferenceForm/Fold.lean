module

public import SigmaModel.Proofs.Pred.ReferenceForm.FoldEnergy

/-! CutReferenceFold, P2:L2384, L2400–2404. -/

public section

open scoped Matrix
open SigmaModel.Compact SigmaModel.Pred

namespace SigmaModel

open PredReference

theorem CutReferenceFold.proof : CutReferenceFold.Stmt := by
  intro rate hr
  obtain ⟨C, hC, hentry⟩ := fold_entry_decay hr
  refine ⟨C, hC, ?_⟩
  intro c B hc hB κ hk R _ _
  have hκ := planeForm_abs hr hB.le hk
  have he (z : Lattice) : κ (-z) = κ z := by
    simpa only [convKer, sub_zero, zero_sub] using hk.1 z 0
  have hzero : (∑' z, κ z) = 0 := by
    simpa [convKer] using (hk.2.1 0).tsum_eq
  have hlap : Summable (fun z => |laplaceForm z|) := by
    simpa using DriftSchur.laplace_scaled_summable 1 (fun _ => 1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x y
    exact LiftChartBounds.fold_conv_symmetric (Periods.square R R) he y x
  · intro x
    have h := Tools.fold_conv_row_hasSum (Periods.square R R) hκ x
    simpa only [planeFold, tsum_fintype, hzero] using h.tsum_eq
  · exact hentry hB.le (fun z => by simpa [convKer, stepNorm] using hk.2.2.1 0 z)
  · intro f
    have hlo := fold_compare (R := R) hκ hlap (a := c)
      (fun u hu => by rw [planeLaplace_energy u hu]; exact (hk.2.2.2 u hu).1) f
    have hup := fold_compare (R := R) hlap hκ (a := B⁻¹)
      (fun u hu => by
        rw [planeLaplace_energy u hu, ← div_eq_inv_mul, div_le_iff₀ hB]
        rw [mul_comm]
        exact (hk.2.2.2 u hu).2) f
    rw [torusLaplace_energy] at hlo hup
    rw [← div_eq_inv_mul, div_le_iff₀ hB, mul_comm _ B] at hup
    exact ⟨hlo, hup⟩

end SigmaModel
