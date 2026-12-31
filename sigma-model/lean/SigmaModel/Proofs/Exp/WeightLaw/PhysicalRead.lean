module

public import SigmaModel.Proofs.Exp.WeightLaw.PhysicalJets
public import SigmaModel.Proofs.Exp.TransferSmooth.Mean

/-! # The physical-vector formula at the parent spins (L1323–L1324, L7073). -/

public section

namespace SigmaModel.WeightLaw

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']

/-- Regional physical vectors are the finite linear contractions on the parent field. -/
theorem phys_parent_linear (X : StepOn 𝕜 n G G') {A : ℕ → ℝ}
    (hg : X.g.IsRegular A) (hc : X.T.IsCoarse X.g X.T')
    (B : Finset G') (V : Config G' n) (ρ : (Fin 2 × X.edges B) ⊕ B) :
    let D := X.quad B (X.parent V) V
    X.phys B (X.parent V) V (Sum.map (Prod.map id Subtype.val) Subtype.val ρ) =
      linearPhysical (√X.S.c₀) D.root D.root' D.isoM D.grad D.grad' ρ := by
  classical
  intro D
  have hζ (r : Fin 2 × X.T'.bondsIn B) :
      D.ζ r = linearRow (√X.S.c₀) D.root' D.grad' r := by
    have hclip : ¬ D.Long r.2 := by
      simp [EnergyData.Long,D,StepOn.quad,StepOn.energyIn]
    by_cases hr : r.1 = 0
    · simp only [EnergyData.ζ,linearRow,hr,ite_true,hclip,ite_false]
      rfl
    · simp only [EnergyData.ζ,linearRow,EnergyData.X',hr,ite_false]
      have hmask : D.mask' r.2 = 1 := rfl
      rw [hmask,one_smul]
  have hzw (r : (Fin 2 × X.edges B) ⊕ B) :
      D.zw r = ∑ y, D.isoM r y • linearRow (√X.S.c₀) D.root' D.grad' y := by
    simp only [EnergyData.zw,hζ]
  have hobs (Y : B) : D.obs Y = 0 := by
    change (V Y : Amb n) - X.chosen (fun _ => none) (X.parent V) Y = 0
    rw [TransferSmooth.chosen_parent X hg hc, sub_self]
  cases ρ with
  | inl r =>
    have hr : (r.2 : EdgeOf G) ∈ X.edges B := r.2.property
    change (if h : (r.2 : EdgeOf G) ∈ X.edges B then D.X (r.1,⟨r.2,h⟩) -
      D.zw (Sum.inl (r.1,⟨r.2,h⟩)) else 0) = _
    rw [dite_eq_left hr]
    simp only [linearPhysical,Sum.elim_inl,← hzw]
    rfl
  | inr Y =>
    have hy : (Y : G') ∈ B := Y.property
    change (if h : (Y : G') ∈ B then D.obs ⟨Y,h⟩ - D.zw (Sum.inr ⟨Y,h⟩) else 0) = _
    rw [dite_eq_left hy]
    simp only [hobs, linearPhysical, Sum.elim_inr, ← hzw]

end SigmaModel.WeightLaw
