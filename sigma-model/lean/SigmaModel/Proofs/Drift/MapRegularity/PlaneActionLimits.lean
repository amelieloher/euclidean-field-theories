module

public import SigmaModel.Proofs.Drift.MapRegularity.ActionDiagrams
public import SigmaModel.Proofs.Drift.MapRegularity.WickFactorLimits
public import SigmaModel.Proofs.Drift.MapRegularity.BlockLimits

/-!
# Pointwise limits for the action shape factors, L2302 and L2343.

The single-vertex coefficient limit follows from tensor folding;
the joined coefficient is the product of two single-vertex coefficients.
-/

public section

open Filter Finset
open scoped Topology Matrix

namespace SigmaModel.DriftMapRegularity

theorem action_vertex_coeff_limit {φ : ℝ → ℝ} {L : ℕ} [NeZero L]
    {Ag : ℕ → ℝ} (hg : (ordinaryGrid φ L).IsRegular Ag)
    {d m k : ℕ} {h : ℝ} (hh : 0 < h) {T : DriftTensor d Lattice (m+1)}
    (hT : IsDriftTensor h T) (p q : ℝ)
    (s : ActionChoice (ordinaryGrid φ L).block d (m+1) k)
    (z : Fin (actionVertex s).sites → Lattice) :
    ∃ R, Tendsto (fun j : ℕ =>
      let g := ordinaryGrid φ L
      let P := Periods.square (L*(j+3)) (L*(j+3))
      let Q := Periods.square (j+3) (j+3)
      actionVertexCoeff (fun k : g.block => g.weight k.val)
        (ObsEnergy.blockSiteEquiv hg.lawful (ObsFold.square_coarse φ L (j+3)))
        (driftFoldTensor P T) p q s (Q.proj ∘ z)) atTop (𝓝 R) := by
  rcases s with b | b | b
  · exact ⟨_, Tendsto.const_mul p (square_tensor_block_limit hg hh hT z (fun i => (b i).1)
      (fun i => EuclideanSpace.single (b i).2 1))⟩
  · exact ⟨_, tendsto_const_nhds⟩
  · exact ⟨_, tendsto_const_nhds⟩

end SigmaModel.DriftMapRegularity
