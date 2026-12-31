module

public import SigmaModel.Proofs.Exp.BondTerms.Linear

/-!
# Regional linear fields for the unassigned U and Z terms (L1407–L1411)
For BondTermsSmall.
-/

public section

namespace SigmaModel.BondTerms

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G') (B : Finset G')

abbrev FineRow := Fin 2 × X.edges B

abbrev MRow := FineRow X B ⊕ B

@[expose] def fineRowVal (r : FineRow X B) : RowOf G := (r.1, r.2.val)

@[expose] def mRowVal : MRow X B → RowOf G ⊕ G' :=
  Sum.map (fineRowVal X B) Subtype.val

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

@[expose] noncomputable def fineD (q : G → E) (r : FineRow X B) : E :=
  if r.1 = 0 then √X.S.c₀ • (q (X.T.tip r.2.val) - q r.2.val.1)
  else ∑ f : X.edges B, X.ker.root r.2.val f.val • (q (X.T.tip f.val) - q f.val.1)

@[expose] noncomputable def mean (q : G → E) (Y : G') : E :=
  ∑ x ∈ X.g.block, X.g.weight x • q (X.T.siteOf X.g X.T' Y x)

@[expose] noncomputable def carry (v : G' → E) (h : MRow X B) : E :=
  ∑ r : CoarseRow X B, X.ker.isoM (mRowVal X B h) (rowVal X B r) • coarseD X B v r

@[expose] noncomputable def zResidual (v : G' → E) (r : CoarseRow X B) : E :=
  coarseD X B v r - ∑ h : MRow X B,
    X.ker.isoM (mRowVal X B h) (rowVal X B r) • carry X B v h -
    ∑ h : DefectRow X B, X.ker.isoN (defectVal X B h) (rowVal X B r) • defect X B v h

@[expose] noncomputable def uResidual (q : G → E) (v : G' → E) (r : CoarseRow X B) : E :=
  (∑ h : FineRow X B,
    X.ker.isoM (Sum.inl (fineRowVal X B h)) (rowVal X B r) • fineD X B q h) +
    (∑ Y : B, X.ker.isoM (Sum.inr Y.val) (rowVal X B r) • (v Y.val - mean X q Y.val)) -
    coarseD X B v r

theorem coarseD_eq (q : Config G n) (V : Config G' n) (r : CoarseRow X B) :
    coarseD X B (fun Y => (V Y : Amb n)) r = (X.quad B q V).ζ r := by
  rw [quad_zeta]
  rfl

theorem carry_eq (q : Config G n) (V : Config G' n) (h : MRow X B) :
    carry X B (fun Y => (V Y : Amb n)) h = (X.quad B q V).zw h := by
  unfold carry EnergyData.zw
  apply Finset.sum_congr rfl
  intro r _
  rw [coarseD_eq X B q V r]
  rfl

theorem z_eq (q : Config G n) (V : Config G' n) (f : X.T'.bondsIn B) :
    (X.quad B q V).Z f =
      (∑ i, inner ℝ (coarseD X B (fun Y => (V Y : Amb n)) (i, f))
        (zResidual X B (fun Y => (V Y : Amb n)) (i, f))) / 2 := by
  unfold EnergyData.Z zResidual
  simp only [coarseD_eq X B q V, carry_eq X B q V, defect_eq X B q V]
  rfl

theorem u_eq (q : Config G n) (V : Config G' n) (f : X.T'.bondsIn B) :
    (X.quad B q V).U f =
      ∑ i, inner ℝ (coarseD X B (fun Y => (V Y : Amb n)) (i, f))
        (uResidual X B (fun x => (q x : Amb n)) (fun Y => (V Y : Amb n)) (i, f) +
          ∑ Y : B, X.ker.isoM (Sum.inr Y.val) (rowVal X B (i, f)) •
            (mean X (fun x => (q x : Amb n)) Y.val - X.chosen (fun _ => none) q Y.val)) := by
  unfold EnergyData.U
  apply Finset.sum_congr rfl
  intro i _
  rw [coarseD_eq X B q V]
  congr 1
  unfold uResidual
  change (∑ h : FineRow X B,
      X.ker.isoM (Sum.inl (fineRowVal X B h)) (rowVal X B (i, f)) •
        fineD X B (fun x => (q x : Amb n)) h) +
    (∑ Y : B, X.ker.isoM (Sum.inr Y.val) (rowVal X B (i, f)) •
      ((V Y.val : Amb n) - X.chosen (fun _ => none) q Y.val)) -
    coarseD X B (fun Y => (V Y : Amb n)) (i, f) = _
  have he : (∑ Y : B, X.ker.isoM (Sum.inr Y.val) (rowVal X B (i, f)) •
      ((V Y.val : Amb n) - X.chosen (fun _ => none) q Y.val)) =
    (∑ Y : B, X.ker.isoM (Sum.inr Y.val) (rowVal X B (i, f)) •
      ((V Y.val : Amb n) - mean X (fun x => (q x : Amb n)) Y.val)) +
    (∑ Y : B, X.ker.isoM (Sum.inr Y.val) (rowVal X B (i, f)) •
      (mean X (fun x => (q x : Amb n)) Y.val - X.chosen (fun _ => none) q Y.val)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro Y _
    rw [← smul_add]
    congr 1
    abel
  rw [he]
  abel

theorem carry_smooth {v : G' → F → E} (hv : ∀ Y, ContDiffAt ℝ (⊤ : ℕ∞) (v Y) 0)
    (h : MRow X B) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z => carry X B (fun Y => v Y z) h) 0 := by
  unfold carry
  exact ContDiffAt.sum fun r _ => (coarseD_smooth X B hv r).const_smul _

theorem carry_deriv {v : G' → F → E} (j : ℕ)
    (hv : ∀ Y, ContDiffAt ℝ (⊤ : ℕ∞) (v Y) 0) (h : MRow X B) :
    iteratedFDeriv ℝ j (fun z => carry X B (fun Y => v Y z) h) 0 =
      carry X B (fun Y => iteratedFDeriv ℝ j (v Y) 0) h := by
  unfold carry
  rw [iteratedFDeriv_fun_sum_apply]
  · apply Finset.sum_congr rfl
    intro r _
    rw [iteratedFDeriv_const_smul_apply' ((coarseD_smooth X B hv r).of_le (by simp)),
      coarseD_deriv X B j hv r]
  · intro r _
    exact ((coarseD_smooth X B hv r).const_smul _).of_le (by simp)

theorem zResidual_smooth {v : G' → F → E} (hv : ∀ Y, ContDiffAt ℝ (⊤ : ℕ∞) (v Y) 0)
    (r : CoarseRow X B) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z => zResidual X B (fun Y => v Y z) r) 0 := by
  unfold zResidual
  exact ((coarseD_smooth X B hv r).sub (ContDiffAt.sum fun h _ =>
    (carry_smooth X B hv h).const_smul _)).sub
      (ContDiffAt.sum fun h _ => (defect_smooth X B hv h).const_smul _)

theorem zResidual_deriv {v : G' → F → E} (j : ℕ)
    (hv : ∀ Y, ContDiffAt ℝ (⊤ : ℕ∞) (v Y) 0) (r : CoarseRow X B) :
    iteratedFDeriv ℝ j (fun z => zResidual X B (fun Y => v Y z) r) 0 =
      zResidual X B (fun Y => iteratedFDeriv ℝ j (v Y) 0) r := by
  unfold zResidual
  have h₁ := coarseD_smooth X B hv r
  have h₂ := ContDiffAt.sum (fun h (_ : h ∈ (Finset.univ : Finset (MRow X B))) =>
    (carry_smooth X B hv h).const_smul (X.ker.isoM (mRowVal X B h) (rowVal X B r)))
  have h₃ := ContDiffAt.sum (fun h (_ : h ∈ (Finset.univ : Finset (DefectRow X B))) =>
    (defect_smooth X B hv h).const_smul (X.ker.isoN (defectVal X B h) (rowVal X B r)))
  let f₁ (z : F) := coarseD X B (fun Y => v Y z) r
  let f₂ (z : F) := ∑ h : MRow X B, X.ker.isoM (mRowVal X B h) (rowVal X B r) •
      carry X B (fun Y => v Y z) h
  let f₃ (z : F) := ∑ h : DefectRow X B, X.ker.isoN (defectVal X B h) (rowVal X B r) •
      defect X B (fun Y => v Y z) h
  have hf₁ : ContDiffAt ℝ j f₁ 0 := h₁.of_le (by simp)
  have hf₂ : ContDiffAt ℝ j f₂ 0 := h₂.of_le (by simp)
  have hf₃ : ContDiffAt ℝ j f₃ 0 := h₃.of_le (by simp)
  have hf₁₂ : ContDiffAt ℝ j (f₁ - f₂) 0 := hf₁.sub hf₂
  change iteratedFDeriv ℝ j (f₁ - f₂ - f₃) 0 = _
  rw [iteratedFDeriv_sub_apply hf₁₂ hf₃, iteratedFDeriv_sub_apply hf₁ hf₂]
  dsimp only [f₁, f₂, f₃]
  rw [coarseD_deriv X B j hv r]
  congr 1
  · congr 1
    rw [iteratedFDeriv_fun_sum_apply]
    · apply Finset.sum_congr rfl
      intro h _
      rw [iteratedFDeriv_const_smul_apply' ((carry_smooth X B hv h).of_le (by simp)),
        carry_deriv X B j hv h]
    · intro h _
      exact ((carry_smooth X B hv h).const_smul _).of_le (by simp)
  · rw [iteratedFDeriv_fun_sum_apply]
    · apply Finset.sum_congr rfl
      intro h _
      rw [iteratedFDeriv_const_smul_apply' ((defect_smooth X B hv h).of_le (by simp)),
        defect_deriv X B j hv h]
    · intro h _
      exact ((defect_smooth X B hv h).const_smul _).of_le (by simp)

theorem fineD_smooth {v : G → F → E} (hv : ∀ Y, ContDiffAt ℝ (⊤ : ℕ∞) (v Y) 0)
    (r : FineRow X B) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z => fineD X B (fun Y => v Y z) r) 0 := by
  unfold fineD
  split_ifs
  · exact ((hv _).sub (hv _)).const_smul _
  · exact ContDiffAt.sum fun f _ => ((hv _).sub (hv _)).const_smul _

theorem fineD_deriv {v : G → F → E} (j : ℕ)
    (hv : ∀ Y, ContDiffAt ℝ (⊤ : ℕ∞) (v Y) 0) (r : FineRow X B) :
    iteratedFDeriv ℝ j (fun z => fineD X B (fun Y => v Y z) r) 0 =
      fineD X B (fun Y => iteratedFDeriv ℝ j (v Y) 0) r := by
  unfold fineD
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

theorem mean_smooth {v : G → F → E} (hv : ∀ Y, ContDiffAt ℝ (⊤ : ℕ∞) (v Y) 0)
    (Y : G') : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => mean X (fun x => v x z) Y) 0 := by
  unfold mean
  exact ContDiffAt.sum fun k _ => (hv _).const_smul _

theorem mean_deriv {v : G → F → E} (j : ℕ)
    (hv : ∀ Y, ContDiffAt ℝ (⊤ : ℕ∞) (v Y) 0) (Y : G') :
    iteratedFDeriv ℝ j (fun z => mean X (fun x => v x z) Y) 0 =
      mean X (fun x => iteratedFDeriv ℝ j (v x) 0) Y := by
  unfold mean
  rw [iteratedFDeriv_fun_sum_apply]
  · exact Finset.sum_congr rfl (fun k _ =>
      iteratedFDeriv_const_smul_apply' ((hv _).of_le (by simp)))
  · intro k _
    exact ((hv _).const_smul _).of_le (by simp)

theorem uResidual_smooth {q : G → F → E} {v : G' → F → E}
    (hq : ∀ x, ContDiffAt ℝ (⊤ : ℕ∞) (q x) 0)
    (hv : ∀ Y, ContDiffAt ℝ (⊤ : ℕ∞) (v Y) 0) (r : CoarseRow X B) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun z => uResidual X B (fun x => q x z) (fun Y => v Y z) r) 0 := by
  unfold uResidual
  have h₁ := ContDiffAt.sum (fun h (_ : h ∈ (Finset.univ : Finset (FineRow X B))) =>
    (fineD_smooth X B hq h).const_smul (X.ker.isoM (Sum.inl (fineRowVal X B h)) (rowVal X B r)))
  have h₂ := ContDiffAt.sum (fun Y (_ : Y ∈ (Finset.univ : Finset B)) =>
    ((hv Y.val).sub (mean_smooth X hq Y)).const_smul (X.ker.isoM (Sum.inr Y.val) (rowVal X B r)))
  exact (h₁.add h₂).sub (coarseD_smooth X B hv r)

theorem uResidual_deriv {q : G → F → E} {v : G' → F → E} (j : ℕ)
    (hq : ∀ x, ContDiffAt ℝ (⊤ : ℕ∞) (q x) 0)
    (hv : ∀ Y, ContDiffAt ℝ (⊤ : ℕ∞) (v Y) 0) (r : CoarseRow X B) :
    iteratedFDeriv ℝ j (fun z => uResidual X B (fun x => q x z) (fun Y => v Y z) r) 0 =
      uResidual X B (fun x => iteratedFDeriv ℝ j (q x) 0)
        (fun Y => iteratedFDeriv ℝ j (v Y) 0) r := by
  unfold uResidual
  let f₁ (z : F) := ∑ h : FineRow X B,
    X.ker.isoM (Sum.inl (fineRowVal X B h)) (rowVal X B r) • fineD X B (fun x => q x z) h
  let f₂ (z : F) := ∑ Y : B, X.ker.isoM (Sum.inr Y.val) (rowVal X B r) •
    (v Y.val z - mean X (fun x => q x z) Y.val)
  let f₃ (z : F) := coarseD X B (fun Y => v Y z) r
  have hf₁ : ContDiffAt ℝ j f₁ 0 :=
    ContDiffAt.sum fun h _ => ((fineD_smooth X B hq h).const_smul _).of_le (by simp)
  have hf₂ : ContDiffAt ℝ j f₂ 0 :=
    ContDiffAt.sum fun Y _ => (((hv _).sub (mean_smooth X hq Y)).const_smul _).of_le (by simp)
  have hf₃ : ContDiffAt ℝ j f₃ 0 := (coarseD_smooth X B hv r).of_le (by simp)
  have hf₁₂ : ContDiffAt ℝ j (f₁ + f₂) 0 := hf₁.add hf₂
  change iteratedFDeriv ℝ j (f₁ + f₂ - f₃) 0 = _
  rw [iteratedFDeriv_sub_apply hf₁₂ hf₃, iteratedFDeriv_add_apply hf₁ hf₂]
  dsimp only [f₁, f₂, f₃]
  rw [coarseD_deriv X B j hv r]
  congr 1
  congr 1
  · rw [iteratedFDeriv_fun_sum_apply]
    · apply Finset.sum_congr rfl
      intro h _
      rw [iteratedFDeriv_const_smul_apply' ((fineD_smooth X B hq h).of_le (by simp)),
        fineD_deriv X B j hq h]
    · intro h _
      exact ((fineD_smooth X B hq h).const_smul _).of_le (by simp)
  · rw [iteratedFDeriv_fun_sum_apply]
    · apply Finset.sum_congr rfl
      intro Y _
      rw [iteratedFDeriv_const_smul_apply' (((hv _).sub (mean_smooth X hq Y)).of_le (by simp))]
      congr 1
      change iteratedFDeriv ℝ j (v Y.val - (fun z => mean X (fun x => q x z) Y.val)) 0 = _
      rw [iteratedFDeriv_sub_apply ((hv _).of_le (by simp))
        ((mean_smooth X hq Y).of_le (by simp)), mean_deriv X j hq Y]
    · intro Y _
      exact (((hv _).sub (mean_smooth X hq Y)).const_smul _).of_le (by simp)

end SigmaModel.BondTerms
