module

public import SigmaModel.Statements.Entropy.Analytic
public import SigmaModel.Proofs.Entropy.Cumulant.PartitionAlgebra

/-!
# Cumulants of two independent groups
P2:L5251, using the moment–cumulant inversion of L6542–6554.
-/

public section

open Finset MeasureTheory
open SigmaModel.Bg.Cumulants

namespace SigmaModel
theorem EntropyCumulantIndependent.proof : EntropyCumulantIndependent.Stmt := by
  classical
  intro Ω _ μ _ p Y A hA hAu _ _ h
  let M (S : Finset (Fin p)) := ∫ x, ∏ i ∈ S, Y i x ∂μ
  change subsetCumulant M univ = 0
  apply EntropyCumulant.subsetCumulant_split M A univ (by simp [M]) (fun B _ => h B)
  · simpa [univ_subset_iff] using hAu
  · intro hd
    obtain ⟨i, hi⟩ := hA
    exact (disjoint_left.mp hd) (mem_univ i) hi

end SigmaModel
