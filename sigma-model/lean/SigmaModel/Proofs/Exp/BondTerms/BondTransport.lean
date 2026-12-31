module

public import SigmaModel.Proofs.Exp.BondTerms.RegionalActions
public import SigmaModel.Proofs.Exp.BondTerms.PlaneU

/-!
# Plane evaluation of the regional U and Z residuals (L1407–L1411)
For BondTermsSmall.
-/

public section

namespace SigmaModel.BondTerms

open ObsTorus ObsTorus.PeriodQuotient
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G') (B : Finset G')

variable (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 1000 * (X.g.side : ℝ) ≤ X.M) {a : Lattice} {o : G'}
    (ha : X.T'.proj a = o) (hB : wide X.g X.T' X.M 1 {o} ⊆ B)

include hg hc hM ha hB in
theorem m_region (h : RowOf Lattice ⊕ Lattice) {k : ℕ}
    (hn : NearBase X a k (mBase X.g h)) (hk : k ≤ 3) :
    ((fineSites X.T X.T' hg hc).rows.sum (coarseSites X.T')).proj h ∈
      (rowSet (X.edges B)).disjSum B := by
  cases h with
  | inl r =>
    change Sum.inl (r.1, (X.T.proj r.2.1, r.2.2)) ∈ _
    simp only [Finset.inl_mem_disjSum, rowSet, Finset.mem_product, Finset.mem_univ, true_and]
    exact near_fine_edge X B hg hc hM ha hB r.2 hn hk
  | inr Y =>
    change Sum.inr (X.T'.proj Y) ∈ _
    simp only [Finset.inr_mem_disjSum]
    exact near_block X B hg hM ha hB Y hn hk

include hg hM ha hB in
theorem n_region (h : RowOf Lattice ⊕ Lattice) {k : ℕ}
    (hn : NearBase X a k (nBase X.g h)) (hk : k ≤ 3) :
    ((coarseSites X.T').rows.sum (coarseSites X.T')).proj h ∈
      (rowSet (X.T'.bondsIn B)).disjSum (X.T'.plaquettesIn B) := by
  cases h with
  | inl r =>
    change Sum.inl (r.1, projEdge X r.2) ∈ _
    simp only [Finset.inl_mem_disjSum, rowSet, Finset.mem_product, Finset.mem_univ, true_and]
    exact near_coarse_edge X B hg hM ha hB r.2 hn hk
  | inr Y =>
    change Sum.inr (X.T'.proj Y) ∈ _
    simp only [Finset.inr_mem_disjSum]
    exact near_plaquette X B hg hM ha hB Y hn hk

include hg hM ha hB in
theorem near_root_support (r : RowOf Lattice) {k : ℕ}
    (hn : NearBase X a k (cBase X.g r)) (hk : k ≤ 2) :
    projEdge X r.2 ∈ X.T'.bondsIn B ∧
      ∀ e, X.cutO.root' r.2 e ≠ 0 → projEdge X e ∈ X.T'.bondsIn B :=
  ⟨near_coarse_edge X B hg hM ha hB r.2 hn (by omega),
    fun e he => near_coarse_edge X B hg hM ha hB e (root'_near X hg r.2 e hn he) (by omega)⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

include hg hM ha hB in
theorem coarse_near_plane {d b : ℝ} {ε : EdgeCoef} (hRoot : X.O.root' = edgeKer ε)
    (hroot : RowLe X.cutO.root' b) (hd : 0 ≤ d) (v : G' → E) (hv : ∀ x, ‖v x‖ ≤ d)
    (r : RowOf Lattice) (r' : CoarseRow X B) (hr : (r.1, projEdge X r.2) = rowVal X B r')
    {k : ℕ} (hn : NearBase X a k (cBase X.g r)) (hk : k ≤ 2) :
    coarseD X B v r' = planeD X.S.c₀ X.cutO.root' (v ∘ X.T'.proj) r := by
  obtain ⟨hm, hs⟩ := near_root_support X B hg hM ha hB r hn hk
  have hr' : r' = (r.1, ⟨projEdge X r.2, hm⟩) := by
    apply Prod.ext
    · have hh := congrArg Prod.fst hr.symm
      exact hh
    · have hh := congrArg Prod.snd hr.symm
      exact Subtype.ext hh
  rw [hr']
  exact coarseD_plane X B hRoot hroot hd v hv r.2 r.1 hm hs

include hg hc hM ha hB in
theorem carry_near_plane {d b : ℝ} {ε : EdgeCoef} (hRoot : X.O.root' = edgeKer ε)
    (hex : X.O.IsExact unitStep unitStep X.S.c₀) (hO : X.O.IsCovariant X.g)
    (hroot : RowLe X.cutO.root' b) (hm : RowLe X.cutO.isoM b)
    (hd : 0 ≤ d) (v : G' → E) (hv : ∀ x, ‖v x‖ ≤ d)
    (h : RowOf Lattice ⊕ Lattice) (h' : MRow X B)
    (hh : mRowVal X B h' = ((fineSites X.T X.T' hg hc).rows.sum (coarseSites X.T')).proj h)
    {k : ℕ} (hn : NearBase X a k (mBase X.g h)) (hk : k ≤ 1) :
    carry X B v h' = action X.cutO.isoM (planeD X.S.c₀ X.cutO.root' (v ∘ X.T'.proj)) h := by
  let P := (fineSites X.T X.T' hg hc).rows.sum (coarseSites X.T')
  let Q := (coarseSites X.T').rows
  have hi := m_cut_inv X.T X.T' hg hc hRoot hex hO (s := cutRange X.M)
  unfold carry
  rw [hh]
  change ∑ r : CoarseRow X B, P.fold Q X.cutO.isoM (P.proj h) (rowVal X B r) •
    coarseD X B v r = _
  apply coarse_action_plane X B P Q (fun _ => rfl) hm hi hRoot hroot hd v hv h
  intro r hr
  have hdist := m_distance X hg h r hr
  rw [← neg_sub, euclNorm_neg] at hdist
  have hnear := hn.step X hdist
  -- Both the column of M and the columns of the root have at most three hops.
  exact near_root_support X B hg hM ha hB r hnear (by omega)

include hg hM ha hB in
theorem defect_near_plane {d b : ℝ} {ε : EdgeCoef} (hRoot : X.O.root' = edgeKer ε)
    (hO : X.O.IsCovariant X.g) (hroot : RowLe X.cutO.root' b) (hN : RowLe X.cutO.isoN b)
    (hd : 0 ≤ d) (v : G' → E) (hv : ∀ x, ‖v x‖ ≤ d)
    (h : RowOf Lattice ⊕ Lattice) (h' : DefectRow X B)
    (hh : defectVal X B h' = ((coarseSites X.T').rows.sum (coarseSites X.T')).proj h)
    {k : ℕ} (hn : NearBase X a k (nBase X.g h)) (hk : k ≤ 1) :
    defect X B v h' = action X.cutO.isoN (planeD X.S.c₀ X.cutO.root' (v ∘ X.T'.proj)) h := by
  apply defect_plane X B hRoot hO hroot hN hd v hv h' h hh.symm
  intro r hr
  have hdist := n_distance X hg h r hr
  rw [← neg_sub, euclNorm_neg] at hdist
  exact near_root_support X B hg hM ha hB r (hn.step X hdist) (by omega)

include hg hc hM ha hB in
theorem zResidual_plane {d b t : ℝ} {ε : EdgeCoef} (hRoot : X.O.root' = edgeKer ε)
    (hex : X.O.IsExact unitStep unitStep X.S.c₀) (hO : X.O.IsCovariant X.g)
    (hcut : OtherCutBounds X.O X.cutO b t) (hd : 0 ≤ d) (v : G' → E) (hv : ∀ x, ‖v x‖ ≤ d)
    (r : RowOf Lattice) (r' : CoarseRow X B) (hr : (r.1, projEdge X r.2) = rowVal X B r')
    (hn : NearBase X a 0 (cBase X.g r)) :
    zResidual X B v r' = planeZ X.cutO X.S.c₀ (v ∘ X.T'.proj) r := by
  let F := planeD X.S.c₀ X.cutO.root' (v ∘ X.T'.proj)
  have hMnear (h : RowOf Lattice ⊕ Lattice) (hh : X.cutO.isoM h r ≠ 0) :
      NearBase X a 1 (mBase X.g h) := hn.step X (m_distance X hg h r hh)
  have hNnear (h : RowOf Lattice ⊕ Lattice) (hh : X.cutO.isoN h r ≠ 0) :
      NearBase X a 1 (nBase X.g h) := hn.step X (n_distance X hg h r hh)
  have hMsum := mTranspose_plane X B hg hc hRoot hex hO hcut.Mt.cut r r' hr
    (carry X B v) (action X.cutO.isoM F)
    (fun h hh => m_region X B hg hc hM ha hB h (hMnear h hh) (by omega))
    (fun h j hh hj => carry_near_plane X B hg hc hM ha hB hRoot hex hO
      hcut.root'.cut hcut.M.cut hd v hv h j hj (hMnear h hh) le_rfl)
  have hNsum := nTranspose_plane X B hO hcut.Nt.cut r r' hr
    (defect X B v) (action X.cutO.isoN F)
    (fun h hh => n_region X B hg hM ha hB h (hNnear h hh) (by omega))
    (fun h j hh hj => defect_near_plane X B hg hM ha hB hRoot hO
      hcut.root'.cut hcut.N.cut hd v hv h j hj (hNnear h hh) le_rfl)
  unfold zResidual planeZ
  rw [hMsum, hNsum, coarse_near_plane X B hg hM ha hB hRoot hcut.root'.cut hd v hv r r' hr hn
    (by omega)]

include hg hc in
omit [CompleteSpace E] in
theorem mean_plane (q : G → E) (Y : Lattice) :
    mean X q (X.T'.proj Y) = action X.g.avg (q ∘ X.T.proj) Y := by
  rw [action_avg hg]
  unfold mean
  apply Finset.sum_congr rfl
  intro k _
  rw [site_project X.T X.T' hc]
  rfl

include hg hc hM ha hB in
theorem uResidual_plane {d b t : ℝ} {ε ε' : EdgeCoef} (hR : X.O.root = edgeKer ε)
    (hRoot : X.O.root' = edgeKer ε')
    (hex : X.O.IsExact unitStep unitStep X.S.c₀) (hO : X.O.IsCovariant X.g)
    (havg : X.O.avg = X.g.avg) (hcut : OtherCutBounds X.O X.cutO b t)
    (hd : 0 ≤ d) (q : G → E) (v : G' → E) (hq : ∀ x, ‖q x‖ ≤ d) (hv : ∀ x, ‖v x‖ ≤ d)
    (r : RowOf Lattice) (r' : CoarseRow X B) (hr : (r.1, projEdge X r.2) = rowVal X B r')
    (hn : NearBase X a 0 (cBase X.g r)) :
    uResidual X B q v r' = planeU X.cutO X.S.c₀ (q ∘ X.T.proj) (v ∘ X.T'.proj) r := by
  let u : MRow X B → E := Sum.elim (fineD X B q) (fun Y => v Y.val - mean X q Y.val)
  let F : RowOf Lattice ⊕ Lattice → E := Sum.elim (planeD X.S.c₀ X.cutO.root (q ∘ X.T.proj))
    (fun Y => v (X.T'.proj Y) - action X.cutO.avg (q ∘ X.T.proj) Y)
  have hMnear (h : RowOf Lattice ⊕ Lattice) (hh : X.cutO.isoM h r ≠ 0) :
      NearBase X a 1 (mBase X.g h) := hn.step X (m_distance X hg h r hh)
  have he (h : RowOf Lattice ⊕ Lattice) (j : MRow X B) (hh : X.cutO.isoM h r ≠ 0)
      (hj : mRowVal X B j = ((fineSites X.T X.T' hg hc).rows.sum (coarseSites X.T')).proj h) :
      u j = F h := by
    have hnear := hMnear h hh
    cases h with
    | inl e =>
      cases j with
      | inr Y => contradiction
      | inl f =>
        have hf : fineRowVal X B f = (e.1, (X.T.proj e.2.1, e.2.2)) := Sum.inl.inj hj
        have hm := near_fine_edge X B hg hc hM ha hB e.2 hnear (by omega)
        have hf' : f = (e.1, ⟨(X.T.proj e.2.1, e.2.2), hm⟩) := by
          apply Prod.ext
          · have hh := congrArg Prod.fst hf
            exact hh
          · have hh := congrArg Prod.snd hf
            exact Subtype.ext hh
        change fineD X B q f = _
        rw [hf']
        exact fineD_plane_eq X B hg hc hR hcut.root.cut hd q hq e.2 e.1 hm (fun t ht =>
          near_fine_edge X B hg hc hM ha hB t (root_near X hg e.2 t hnear ht) (by omega))
    | inr Y =>
      cases j with
      | inl f => contradiction
      | inr Z =>
        have hZ : Z.val = X.T'.proj Y := Sum.inr.inj hj
        change v Z.val - mean X q Z.val = _
        rw [hZ, mean_plane X hg hc q Y]
        change _ = v (X.T'.proj Y) - action X.O.avg (q ∘ X.T.proj) Y
        rw [havg]
  have hMsum := mTranspose_plane X B hg hc hRoot hex hO hcut.Mt.cut r r' hr u F
    (fun h hh => m_region X B hg hc hM ha hB h (hMnear h hh) (by omega)) he
  rw [Fintype.sum_sum_type] at hMsum
  unfold uResidual planeU
  change _ = action (kerT X.cutO.isoM) F r - _
  rw [← hMsum]
  congr 1
  exact (coarse_near_plane X B hg hM ha hB hRoot hcut.root'.cut hd v hv r r' hr hn (by omega))

end SigmaModel.BondTerms
