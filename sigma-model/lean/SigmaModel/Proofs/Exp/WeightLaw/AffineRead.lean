module

public import SigmaModel.Defs.Exp.Step

/-! # Common readout of the affine field at fixed spins (L1324, L7073–L7085). -/

public section

namespace SigmaModel.WeightLaw

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']

/-- Every selected row has its regional label. -/
theorem selected_row_read (X : StepOn 𝕜 n G G') (B : Finset G')
    (m : Finset (Mark G G')) (h : X.rows B m) :
    ∃ ρ : (Fin 2 × X.edges B) ⊕ B,
      Sum.map (Prod.map id Subtype.val) Subtype.val ρ = h.1 := by
  classical
  have hh := (Finset.mem_filter.mp h.property).1
  rcases h with ⟨h,hprop⟩
  cases h with
  | inl r =>
    have hr : r.2 ∈ X.edges B := by simpa only [Finset.inl_mem_disjSum,
      Finset.mem_product,Finset.mem_univ,true_and] using hh
    exact ⟨Sum.inl (r.1,⟨r.2,hr⟩),rfl⟩
  | inr Y =>
    have hY : Y ∈ B := by simpa only [Finset.inr_mem_disjSum] using hh
    exact ⟨Sum.inr ⟨Y,hY⟩,rfl⟩

/-- In the affine field, fixed-spin coordinates and their cutoffs are common physical
arguments. Only the row coefficient and the parent-field physical vector change with data. -/
theorem affine_fixed_read (X : StepOn 𝕜 n G G') (B : Finset G')
    (m : Finset (Mark G G')) (V : Config G' n) (η : Config (X.fixed B m) n)
    (h : RowOf G ⊕ G') :
    X.affine ⟨B,m,V,X.withFixed B m V η⟩ h =
      X.phys B (X.parent V) V h + ∑ x : X.fixed B m,
        X.rowK h x • (X.cutA (‖(η x : Amb n)-X.parent V x‖^2) •
          tang (X.parent V x : Amb n) (η x)) := by
  classical
  unfold StepOn.affine
  congr 1
  rw [← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro x _
  simp only [StepOn.turnSq,StepOn.coord,StepOn.withFixed,x.property,dite_true,
    mul_smul]

end SigmaModel.WeightLaw
