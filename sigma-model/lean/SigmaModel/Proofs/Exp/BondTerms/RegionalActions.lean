module

public import SigmaModel.Proofs.Exp.BondTerms.OtherInvariant
public import SigmaModel.Proofs.Exp.BondTerms.LocalFold
public import SigmaModel.Proofs.Exp.BondTerms.RowSets
public import SigmaModel.Proofs.Exp.BondTerms.Support

/-!
# Local actions of the remaining folded kernels (L1407)
For BondTermsSmall.
-/

public section

namespace SigmaModel.BondTerms

open ObsTorus ObsTorus.PeriodQuotient
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G') (B : Finset G')
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem coarse_action_plane {Γ I I' : Type} [AddGroup Γ]
    (P : PeriodQuotient Γ I I')
    (Q : PeriodQuotient Γ (RowOf Lattice) (RowOf G'))
    (hQproj : ∀ r, Q.proj r = (r.1, projEdge X r.2))
    {A : I → RowOf Lattice → ℝ} {b d : ℝ} (hA : RowLe A b) (hi : P.Invariant Q A)
    {ε : EdgeCoef} (hR : X.O.root' = edgeKer ε) (hroot : RowLe X.cutO.root' b)
    (hd : 0 ≤ d) (v : G' → E) (hv : ∀ x, ‖v x‖ ≤ d) (i : I)
    (hs : ∀ r, A i r ≠ 0 → projEdge X r.2 ∈ X.T'.bondsIn B ∧
      ∀ e, X.cutO.root' r.2 e ≠ 0 → projEdge X e ∈ X.T'.bondsIn B) :
    (∑ r : CoarseRow X B, P.fold Q A (P.proj i) (rowVal X B r) • coarseD X B v r) =
      action A (planeD X.S.c₀ X.cutO.root' (v ∘ X.T'.proj)) i := by
  classical
  let S := rowSet (X.T'.bondsIn B)
  let e := rowSetEquiv (X.T'.bondsIn B)
  let U (r : S) := coarseD X B v (e.symm r)
  have hS (r : RowOf Lattice) (hr : A i r ≠ 0) : Q.proj r ∈ S := by
    rw [hQproj]
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, (hs r hr).1⟩
  have hU (r : RowOf Lattice) (hr : A i r ≠ 0) :
      U ⟨Q.proj r, hS r hr⟩ = planeD X.S.c₀ X.cutO.root' (v ∘ X.T'.proj) r := by
    have he : rowVal X B (e.symm ⟨Q.proj r, hS r hr⟩) = Q.proj r := by
      exact (rowSetEquiv_val (X.T'.bondsIn B) (e.symm ⟨Q.proj r, hS r hr⟩)).symm.trans
        (congrArg Subtype.val (e.apply_symm_apply _))
    have her : e.symm ⟨Q.proj r, hS r hr⟩ = (r.1, ⟨projEdge X r.2, (hs r hr).1⟩) := by
      have he' := he.trans (hQproj r)
      apply Prod.ext
      · have hf := congrArg Prod.fst he'
        exact hf
      · have hs := congrArg Prod.snd he'
        exact Subtype.ext hs
    rw [show U ⟨Q.proj r, hS r hr⟩ = coarseD X B v (e.symm ⟨Q.proj r, hS r hr⟩) by rfl,
      her]
    exact coarseD_plane X B hR hroot hd v hv r.2 r.1 (hs r hr).1 (hs r hr).2
  rw [← local_fold_action P Q hA hi i S U _ hS hU]
  apply Fintype.sum_equiv e
  intro r
  rw [show U (e r) = coarseD X B v r by simp [U]]
  rw [rowSetEquiv_val]
  rfl

theorem fineD_plane_eq {b d : ℝ} {ε : EdgeCoef} (hg : X.g.IsLawful)
    (hc : X.T.IsCoarse X.g X.T') (hR : X.O.root = edgeKer ε)
    (hroot : RowLe X.cutO.root b) (hd : 0 ≤ d)
    (v : G → E) (hv : ∀ x, ‖v x‖ ≤ d) (e : EdgeOf Lattice) (i : Fin 2)
    (he : (X.T.proj e.1, e.2) ∈ X.edges B)
    (hs : ∀ f, X.cutO.root e f ≠ 0 → (X.T.proj f.1, f.2) ∈ X.edges B) :
    fineD X B v (i, ⟨(X.T.proj e.1, e.2), he⟩) =
      planeD X.S.c₀ X.cutO.root (v ∘ X.T.proj) (i, e) := by
  unfold fineD planeD
  split_ifs
  · simp [planeDiff, Periods.tip, Periods.step]
  · let P := fineSites X.T X.T' hg hc
    let F (f : EdgeOf G) := v (X.T.tip f) - v f.1
    have hF (f : EdgeOf G) : ‖F f‖ ≤ 2 * d :=
      (norm_sub_le _ _).trans (by linarith [hv (X.T.tip f), hv f.1])
    have h := fold_restricted_action P.edges P.edges hroot
      (fine_root_cut_inv X.T X.T' hg hc hR) F (by positivity) hF e (X.edges B) hs
    change ∑ f : X.edges B, P.edges.fold P.edges X.cutO.root
      (P.edges.proj e) f.val • F f.val = _
    rw [h]
    unfold action
    apply tsum_congr
    intro f
    change _ • F (X.T.proj f.1, f.2) = _
    simp [F, planeDiff, Periods.tip, Periods.step]

theorem mTranspose_plane {b : ℝ} {ε : EdgeCoef} (hg : X.g.IsLawful)
    (hc : X.T.IsCoarse X.g X.T') (hR : X.O.root' = edgeKer ε)
    (hex : X.O.IsExact unitStep unitStep X.S.c₀) (hO : X.O.IsCovariant X.g)
    (hMt : RowLe (kerT X.cutO.isoM) b)
    (r : RowOf Lattice) (r' : CoarseRow X B) (hr : (r.1, projEdge X r.2) = rowVal X B r')
    (u : MRow X B → E) (v : RowOf Lattice ⊕ Lattice → E)
    (hs : ∀ h, X.cutO.isoM h r ≠ 0 →
      ((fineSites X.T X.T' hg hc).rows.sum (coarseSites X.T')).proj h ∈
        (rowSet (X.edges B)).disjSum B)
    (he : ∀ h (j : MRow X B), X.cutO.isoM h r ≠ 0 →
      mRowVal X B j = ((fineSites X.T X.T' hg hc).rows.sum (coarseSites X.T')).proj h →
        u j = v h) :
    (∑ j : MRow X B, X.ker.isoM (mRowVal X B j) (rowVal X B r') • u j) =
      action (kerT X.cutO.isoM) v r := by
  classical
  let P := (fineSites X.T X.T' hg hc).rows.sum (coarseSites X.T')
  let Q := (coarseSites X.T').rows
  let S := (rowSet (X.edges B)).disjSum B
  let e := sumRowEquiv (X.edges B) B
  let U (j : S) := u (e.symm j)
  have hi : P.Invariant Q X.cutO.isoM :=
    m_cut_inv X.T X.T' hg hc hR hex hO (s := cutRange X.M)
  have hsum := local_fold_action Q P hMt hi.transpose r S U v hs (fun h hh => by
    have hh' : X.cutO.isoM h r ≠ 0 := hh
    apply he h _ hh'
    exact (sumRowEquiv_val (X.edges B) B (e.symm ⟨P.proj h, hs h hh'⟩)).symm.trans
      (congrArg Subtype.val (e.apply_symm_apply _)))
  rw [fold_transpose P Q hi] at hsum
  change (∑ j : S, X.ker.isoM j.val (r.1, projEdge X r.2) • U j) = _ at hsum
  rw [hr] at hsum
  rw [← hsum]
  apply Fintype.sum_equiv e
  intro j
  rw [show U (e j) = u j by simp [U], sumRowEquiv_val]
  rfl

theorem nTranspose_plane {b : ℝ} (hO : X.O.IsCovariant X.g)
    (hNt : RowLe (kerT X.cutO.isoN) b)
    (r : RowOf Lattice) (r' : CoarseRow X B) (hr : (r.1, projEdge X r.2) = rowVal X B r')
    (u : DefectRow X B → E) (v : RowOf Lattice ⊕ Lattice → E)
    (hs : ∀ h, X.cutO.isoN h r ≠ 0 → ((coarseSites X.T').rows.sum (coarseSites X.T')).proj h ∈
      (rowSet (X.T'.bondsIn B)).disjSum (X.T'.plaquettesIn B))
    (he : ∀ h (j : DefectRow X B), X.cutO.isoN h r ≠ 0 →
      defectVal X B j = ((coarseSites X.T').rows.sum (coarseSites X.T')).proj h →
        u j = v h) :
    (∑ j : DefectRow X B, X.ker.isoN (defectVal X B j) (rowVal X B r') • u j) =
      action (kerT X.cutO.isoN) v r := by
  classical
  let P := (coarseSites X.T').rows.sum (coarseSites X.T')
  let Q := (coarseSites X.T').rows
  let S := (rowSet (X.T'.bondsIn B)).disjSum (X.T'.plaquettesIn B)
  let e := sumRowEquiv (X.T'.bondsIn B) (X.T'.plaquettesIn B)
  let U (j : S) := u (e.symm j)
  have hi : P.Invariant Q X.cutO.isoN := defect_cut_inv X.T' hO (s := cutRange X.M)
  have hsum := local_fold_action Q P hNt hi.transpose r S U v hs (fun h hh => by
    have hh' : X.cutO.isoN h r ≠ 0 := hh
    apply he h _ hh'
    exact (sumRowEquiv_val (X.T'.bondsIn B) (X.T'.plaquettesIn B)
      (e.symm ⟨P.proj h, hs h hh'⟩)).symm.trans (congrArg Subtype.val (e.apply_symm_apply _)))
  rw [fold_transpose P Q hi] at hsum
  change (∑ j : S, X.ker.isoN j.val (r.1, projEdge X r.2) • U j) = _ at hsum
  rw [hr] at hsum
  rw [← hsum]
  apply Fintype.sum_equiv e
  intro j
  rw [show U (e j) = u j by simp [U], sumRowEquiv_val]
  rfl

end SigmaModel.BondTerms
