module

public import SigmaModel.Proofs.Exp.BondTerms.Algebra
public import SigmaModel.Proofs.Exp.BondTerms.Jets

/-!
# Linear regional fields on the quadratic branch (L1407–L1411)
For BondTermsSmall and TermsSmall.
-/

public section

namespace SigmaModel.BondTerms

open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G') (B : Finset G')

abbrev CoarseRow := Fin 2 × X.T'.bondsIn B

abbrev DefectRow := CoarseRow X B ⊕ X.T'.plaquettesIn B

@[expose] def rowVal (r : CoarseRow X B) : RowOf G' := (r.1, r.2.val)

@[expose] def defectVal : DefectRow X B → RowOf G' ⊕ G' :=
  Sum.map (rowVal X B) Subtype.val

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

@[expose] noncomputable def coarseD (v : G' → E) (r : CoarseRow X B) : E :=
  if r.1 = 0 then √X.S.c₀ • (v (X.T'.tip r.2.val) - v r.2.val.1)
  else ∑ f : X.T'.bondsIn B, X.ker.root' r.2.val f.val • (v (X.T'.tip f.val) - v f.val.1)

@[expose] noncomputable def defect (v : G' → E) (h : DefectRow X B) : E :=
  ∑ r : CoarseRow X B, X.ker.isoN (defectVal X B h) (rowVal X B r) • coarseD X B v r

theorem defect_eq (q : Config G n) (V : Config G' n) (h : DefectRow X B) :
    defect X B (fun Y => (V Y : Amb n)) h = (X.quad B q V).Nζ h := by
  unfold defect EnergyData.Nζ
  apply Finset.sum_congr rfl
  intro r _
  rw [quad_zeta]
  change _ = X.ker.isoN (defectVal X B h) (rowVal X B r) • _
  congr 1

theorem coarseD_smooth {v : G' → F → E} (hv : ∀ Y, ContDiffAt ℝ (⊤ : ℕ∞) (v Y) 0)
    (r : CoarseRow X B) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z => coarseD X B (fun Y => v Y z) r) 0 := by
  unfold coarseD
  split_ifs
  · exact ((hv _).sub (hv _)).const_smul _
  · exact ContDiffAt.sum fun f _ => ((hv _).sub (hv _)).const_smul _

theorem coarseD_deriv {v : G' → F → E} (j : ℕ)
    (hv : ∀ Y, ContDiffAt ℝ (⊤ : ℕ∞) (v Y) 0) (r : CoarseRow X B) :
    iteratedFDeriv ℝ j (fun z => coarseD X B (fun Y => v Y z) r) 0 =
      coarseD X B (fun Y => iteratedFDeriv ℝ j (v Y) 0) r := by
  unfold coarseD
  split_ifs
  · rw [iteratedFDeriv_const_smul_apply' (((hv _).sub (hv _)).of_le (by simp))]
    congr 1
    exact iteratedFDeriv_sub_apply ((hv _).of_le (by simp)) ((hv _).of_le (by simp))
  · rw [iteratedFDeriv_fun_sum_apply]
    · apply Finset.sum_congr rfl
      intro f _
      rw [iteratedFDeriv_const_smul_apply' (((hv _).sub (hv _)).of_le (by simp))]
      congr 1
      exact iteratedFDeriv_sub_apply ((hv _).of_le (by simp)) ((hv _).of_le (by simp))
    · intro f _
      exact (((hv _).sub (hv _)).const_smul _).of_le (by simp)

theorem defect_smooth {v : G' → F → E} (hv : ∀ Y, ContDiffAt ℝ (⊤ : ℕ∞) (v Y) 0)
    (h : DefectRow X B) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z => defect X B (fun Y => v Y z) h) 0 := by
  unfold defect
  exact ContDiffAt.sum fun r _ => (coarseD_smooth X B hv r).const_smul _

theorem defect_deriv {v : G' → F → E} (j : ℕ)
    (hv : ∀ Y, ContDiffAt ℝ (⊤ : ℕ∞) (v Y) 0) (h : DefectRow X B) :
    iteratedFDeriv ℝ j (fun z => defect X B (fun Y => v Y z) h) 0 =
      defect X B (fun Y => iteratedFDeriv ℝ j (v Y) 0) h := by
  unfold defect
  rw [iteratedFDeriv_fun_sum_apply]
  · apply Finset.sum_congr rfl
    intro r _
    rw [iteratedFDeriv_const_smul_apply' ((coarseD_smooth X B hv r).of_le (by simp)),
      coarseD_deriv X B j hv r]
  · intro r _
    exact ((coarseD_smooth X B hv r).const_smul _).of_le (by simp)

end SigmaModel.BondTerms
