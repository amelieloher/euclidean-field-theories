module

public import SigmaModel.Proofs.FieldLimit.Coupling.UniformRange

/-! # FieldCoupling (L8170–L8237). -/

public section

open MeasureTheory
open scoped NNReal

namespace SigmaModel

/-- The finite-dimensional joint coupling of the field and its retained
direction, from the physical and mesh inputs. -/
theorem FieldCoupling.proof_of (scale : FieldScale.Stmt)
    (value : FieldValueApprox.Stmt) (anchor : FieldValueAnchor.Stmt)
    (gamma : FieldValueGamma.Stmt) (drift : FieldDrift.Stmt)
    (direction : FieldCouplingDirection.Stmt) (terminal : FieldMeshTerminal.Stmt)
    (covariance : FieldMeshCovariance.Stmt) : FieldCoupling.Stmt := by
  intro n hn
  obtain ⟨L, hL, hdy, H⟩ := FieldCouplingProof.choose_field_range_bounds
    scale value anchor gamma drift direction n hn
  let _ : NeZero L := ⟨by omega⟩
  refine ⟨L, hL, hdy, ?_⟩
  intro a ha
  obtain ⟨β₀, hβ₀, H⟩ := H a ha
  refine ⟨β₀, hβ₀, ?_⟩
  intro h hh T A hT hA
  obtain ⟨C, M, c, ρ, ζ, hC, hM, _, _, hζ, H⟩ := H h hh T A hT hA
  obtain ⟨C', hC', H'⟩ := FieldCouplingProof.uniform_range_coupling n hn h hh T A C
    hT hA hC terminal covariance
  refine ⟨C', M, hC', hM, ?_⟩
  intro β R _ r B hrange
  obtain ⟨S, hm, hsmooth, hbounds⟩ := H β R r B hrange
  exact H' L R β r B c ρ ζ S (hβ₀.trans_le hrange.1)
    (lt_of_lt_of_le zero_lt_one (hM.trans hrange.2.2.2.1)) hrange.2.1
    hζ hm hsmooth hbounds

end SigmaModel
