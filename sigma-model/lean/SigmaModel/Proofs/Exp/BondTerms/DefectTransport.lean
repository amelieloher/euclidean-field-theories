module

public import SigmaModel.Proofs.Exp.BondTerms.Linear
public import SigmaModel.Proofs.Exp.BondTerms.Fold
public import SigmaModel.Proofs.Exp.BondTerms.PlaneDefect

/-!
# Transfer of the finite defect rows to the plane (L1407)
For BondTermsSmall and TermsSmall.
-/

public section

namespace SigmaModel.BondTerms

open ObsTorus ObsTorus.PeriodQuotient
open scoped Matrix

variable {G' : Type} [AddCommGroup G'] (T' : Periods G')

theorem coarse_shift (g : StepGrid) (z : Lattice) (e : EdgeOf Lattice) :
    g.coarsePlace (z + e.1, e.2) = g.mat *ᵥ (2 • z) + g.coarsePlace e := by
  unfold StepGrid.coarsePlace
  rw [edgePlace_eq, edgePlace_eq, smul_add]
  rw [show 2 • z + 2 • e.1 + unitStep e.2 = 2 • z + (2 • e.1 + unitStep e.2) by abel,
    Matrix.mulVec_add]
  ext μ
  simp only [Pi.add_apply]
  ring

private theorem plaquette_shift (g : StepGrid) (z Y : Lattice) :
    g.plaquettePlace (z + Y) = g.mat *ᵥ (2 • z) + g.plaquettePlace Y := by
  have h : (fun ν => 2 * (z + Y) ν + 1) = 2 • z + (fun ν => 2 * Y ν + 1) := by
    ext ν
    simp
    ring
  change g.twiceCentre + g.mat *ᵥ (fun ν => 2 * (z + Y) ν + 1) =
    g.mat *ᵥ (2 • z) + (g.twiceCentre + g.mat *ᵥ (fun ν => 2 * Y ν + 1))
  rw [h, Matrix.mulVec_add]
  abel

theorem root_cut_inv {O : StepOps Lattice Lattice} {g : StepGrid} {s : ℝ}
    {ε : EdgeCoef} (hR : O.root' = edgeKer ε) :
    (coarseSites T').edges.Invariant (coarseSites T').edges ((O.cut g s).root') := by
  intro γ e f
  change (O.cut g s).root' (γ.val + e.1, e.2) (γ.val + f.1, f.2) = _
  simp [StepOps.cut, coarse_shift, placeDist, hR, edgeKer]

theorem defect_cut_inv {O : StepOps Lattice Lattice} {g : StepGrid} {s : ℝ}
    (hO : O.IsCovariant g) :
    ((coarseSites T').rows.sum (coarseSites T')).Invariant (coarseSites T').rows
      (O.cut g s).isoN := by
  intro γ h r
  cases h with
  | inl e =>
    change (O.cut g s).isoN (Sum.inl (e.1, (γ.val + e.2.1, e.2.2)))
      (r.1, (γ.val + r.2.1, r.2.2)) = _
    simp only [StepOps.cut, Sum.elim_inl, coarse_shift, placeDist, add_sub_add_left_eq_sub]
    rw [add_comm γ.val e.2.1, add_comm γ.val r.2.1, hO.isoN_shift]
    rfl
  | inr Y =>
    change (O.cut g s).isoN (Sum.inr (γ.val + Y)) (r.1, (γ.val + r.2.1, r.2.2)) = _
    simp only [StepOps.cut, Sum.elim_inr, coarse_shift, plaquette_shift, placeDist,
      add_sub_add_left_eq_sub]
    rw [add_comm γ.val Y, add_comm γ.val r.2.1, hO.isoN_shift']
    rfl

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G : Type} [AddCommGroup G]
  (X : StepOn 𝕜 n G G') (B : Finset G')
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

@[expose] def projEdge (e : EdgeOf Lattice) : EdgeOf G' := (X.T'.proj e.1, e.2)

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem grad_proj (v : G' → E) (e : EdgeOf Lattice) :
    v (X.T'.tip (projEdge X e)) - v (projEdge X e).1 = planeDiff (v ∘ X.T'.proj) e := by
  simp [planeDiff, projEdge, Periods.tip, Periods.step]

theorem coarseD_plane {b d : ℝ} {ε : EdgeCoef} (hR : X.O.root' = edgeKer ε)
    (hcut : RowLe X.cutO.root' b) (hd : 0 ≤ d) (v : G' → E) (hv : ∀ x, ‖v x‖ ≤ d)
    (e : EdgeOf Lattice) (i : Fin 2) (he : projEdge X e ∈ X.T'.bondsIn B)
    (hs : ∀ f, X.cutO.root' e f ≠ 0 → projEdge X f ∈ X.T'.bondsIn B) :
    coarseD X B v (i, ⟨projEdge X e, he⟩) =
      planeD X.S.c₀ X.cutO.root' (v ∘ X.T'.proj) (i, e) := by
  unfold coarseD planeD
  split_ifs with hi
  · rw [grad_proj]
  · let Q := coarseSites X.T'
    let F (f : EdgeOf G') := v (X.T'.tip f) - v f.1
    have hF (f : EdgeOf G') : ‖F f‖ ≤ 2 * d :=
      (norm_sub_le _ _).trans (by linarith [hv (X.T'.tip f), hv f.1])
    have h := fold_restricted_action Q.edges Q.edges hcut
      (root_cut_inv X.T' hR) F (by positivity) hF e (X.T'.bondsIn B) hs
    change ∑ f : X.T'.bondsIn B, Q.edges.fold Q.edges X.cutO.root'
      (Q.edges.proj e) f.val • F f.val = _
    rw [h]
    unfold action
    exact tsum_congr fun f => by rw [show (F ∘ Q.edges.proj) f =
      planeDiff (v ∘ X.T'.proj) f from grad_proj X v f]

private def rowEquiv : CoarseRow X B ≃
    ↥((Finset.univ : Finset (Fin 2)) ×ˢ X.T'.bondsIn B) where
  toFun r := ⟨rowVal X B r, Finset.mem_product.mpr ⟨Finset.mem_univ _, r.2.property⟩⟩
  invFun r := (r.val.1, ⟨r.val.2, (Finset.mem_product.mp r.property).2⟩)
  left_inv r := by cases r; rfl
  right_inv r := by cases r; rfl

theorem defect_plane {b d : ℝ} {ε : EdgeCoef} (hR : X.O.root' = edgeKer ε)
    (hO : X.O.IsCovariant X.g) (hroot : RowLe X.cutO.root' b) (hN : RowLe X.cutO.isoN b)
    (hd : 0 ≤ d) (v : G' → E) (hv : ∀ x, ‖v x‖ ≤ d)
    (h : DefectRow X B) (a : RowOf Lattice ⊕ Lattice)
    (ha : ((coarseSites X.T').rows.sum (coarseSites X.T')).proj a = defectVal X B h)
    (hs : ∀ r, X.cutO.isoN a r ≠ 0 →
      projEdge X r.2 ∈ X.T'.bondsIn B ∧
        ∀ f, X.cutO.root' r.2 f ≠ 0 → projEdge X f ∈ X.T'.bondsIn B) :
    defect X B v h =
      action X.cutO.isoN (planeD X.S.c₀ X.cutO.root' (v ∘ X.T'.proj)) a := by
  classical
  let Q := coarseSites X.T'
  let S := (Finset.univ : Finset (Fin 2)) ×ˢ X.T'.bondsIn B
  let F (r : RowOf G') := if hr : r.2 ∈ X.T'.bondsIn B then
    coarseD X B v (r.1, ⟨r.2, hr⟩) else 0
  let D := ∑ r : CoarseRow X B, ‖coarseD X B v r‖
  have hD : 0 ≤ D := Finset.sum_nonneg fun r _ => norm_nonneg _
  have hF (r : RowOf G') : ‖F r‖ ≤ D := by
    by_cases hr : r.2 ∈ X.T'.bondsIn B
    · simp only [F, dite_eq_left hr]
      exact Finset.single_le_sum (fun j _ => norm_nonneg (coarseD X B v j))
        (Finset.mem_univ ((r.1, ⟨r.2, hr⟩) : CoarseRow X B))
    · simpa [F, hr] using hD
  have hsum := fold_restricted_action (Q.rows.sum Q) Q.rows hN
    (defect_cut_inv X.T' hO) F hD hF a S (fun r hr =>
      Finset.mem_product.mpr ⟨Finset.mem_univ _, (hs r hr).1⟩)
  calc
    _ = ∑ r : S, (Q.rows.sum Q).fold Q.rows X.cutO.isoN (defectVal X B h) r.val • F r.val := by
      unfold defect
      apply Fintype.sum_equiv (rowEquiv X B)
      intro r
      have hr : (rowVal X B r).2 ∈ X.T'.bondsIn B := r.2.property
      change _ = X.ker.isoN (defectVal X B h) (rowVal X B r) • F (rowVal X B r)
      simp [F, rowVal, r.2.property]
    _ = action X.cutO.isoN (F ∘ Q.rows.proj) a := by rw [← ha]; exact hsum
    _ = _ := by
      unfold action
      apply tsum_congr
      intro r
      by_cases hr : X.cutO.isoN a r = 0
      · simp [hr]
      · have hmem := (hs r hr).1
        have heq := coarseD_plane X B hR hroot hd v hv r.2 r.1 hmem (hs r hr).2
        change X.cutO.isoN a r • F (Q.rows.proj r) = _
        have he : (Q.rows.proj r).2 ∈ X.T'.bondsIn B := hmem
        simp only [F, dite_eq_left he]
        exact congrArg (fun w : E => X.cutO.isoN a r • w) heq

end SigmaModel.BondTerms
