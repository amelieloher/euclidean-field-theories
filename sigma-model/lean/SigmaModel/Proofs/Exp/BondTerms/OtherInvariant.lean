module

public import SigmaModel.Proofs.Exp.BondTerms.DefectTransport
public import SigmaModel.Proofs.Exp.BondTerms.FineGeometry

/-!
# Period covariance of the remaining cut kernels (L1407)
For BondTermsSmall.
-/

public section

namespace SigmaModel.BondTerms

open ObsTorus ObsTorus.PeriodQuotient
open scoped Matrix

private theorem edge_shift (z : Lattice) (e : EdgeOf Lattice) :
    edgePlace (z + e.1, e.2) = 2 • z + edgePlace e := by
  rw [edgePlace_eq, edgePlace_eq]
  change 2 • (z + e.1) + unitStep e.2 = 2 • z + (2 • e.1 + unitStep e.2)
  rw [smul_add]
  abel

private theorem block_shift (g : StepGrid) (z Y : Lattice) :
    g.blockPlace (z + Y) = g.mat *ᵥ (2 • z) + g.blockPlace Y := by
  rw [blockPlace_form, blockPlace_form, Matrix.mulVec_add, Matrix.mulVec_smul, smul_add]
  abel

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  (T : Periods G) (T' : Periods G') {g : StepGrid} (hg : g.IsLawful)
  (hc : T.IsCoarse g T')

theorem fine_root_cut_inv {O : StepOps Lattice Lattice} {s : ℝ}
    {ε : EdgeCoef} (hR : O.root = edgeKer ε) :
    (fineSites T T' hg hc).edges.Invariant (fineSites T T' hg hc).edges (O.cut g s).root := by
  intro γ e f
  change (O.cut g s).root (g.mat *ᵥ γ.val + e.1, e.2) (g.mat *ᵥ γ.val + f.1, f.2) = _
  simp [StepOps.cut, edge_shift, placeDist, hR, edgeKer]

theorem m_cut_inv {O : StepOps Lattice Lattice} {s c₀ : ℝ} {ε : EdgeCoef}
    (hR : O.root' = edgeKer ε) (hex : O.IsExact unitStep unitStep c₀)
    (hO : O.IsCovariant g) :
    ((fineSites T T' hg hc).rows.sum (coarseSites T')).Invariant (coarseSites T').rows
      (O.cut g s).isoM := by
  let Q := coarseSites T'
  have hroot : Q.edges.Invariant Q.edges O.root' := by
    intro γ e f
    change O.root' (γ.val + e.1, e.2) (γ.val + f.1, f.2) = _
    simp [hR, edgeKer]
  have hgrad := grad_invariant Q T'.proj.ker.subtype (fun _ _ => rfl)
  have hrow := row_invariant (c₀ := c₀) Q hroot hgrad
  have hcoarse : Q.Invariant Q.rows (fun Y r => O.isoM (Sum.inr Y) r) := by
    intro γ Y r
    change O.isoM (Sum.inr (Q.shift γ Y)) (Q.rows.shift γ r) = O.isoM (Sum.inr Y) r
    rw [hex.isoM_coarse, hex.isoM_coarse]
    exact hrow γ r Y
  intro γ h r
  cases h with
  | inl e =>
    change (O.cut g s).isoM (Sum.inl (e.1, (g.mat *ᵥ γ.val + e.2.1, e.2.2)))
      (r.1, (γ.val + r.2.1, r.2.2)) = _
    simp only [StepOps.cut, Sum.elim_inl, edge_shift, coarse_shift,
      Matrix.mulVec_smul, placeDist, add_sub_add_left_eq_sub]
    rw [add_comm (g.mat *ᵥ γ.val) e.2.1, add_comm γ.val r.2.1, hO.isoM_shift]
    rfl
  | inr Y =>
    change (O.cut g s).isoM (Sum.inr (γ.val + Y)) (r.1, (γ.val + r.2.1, r.2.2)) = _
    simp only [StepOps.cut, Sum.elim_inr, block_shift, coarse_shift,
      placeDist, add_sub_add_left_eq_sub]
    rw [show O.isoM (Sum.inr (γ.val + Y)) (r.1, (γ.val + r.2.1, r.2.2)) =
      O.isoM (Sum.inr Y) r from hcoarse γ Y r]
    rfl

end SigmaModel.BondTerms
