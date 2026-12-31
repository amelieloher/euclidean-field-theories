module

public import SigmaModel.Proofs.Step.LowExpansion.FieldOrders

/-! Taylor identification of the physical and affine square terms of the ordinary exponent
in LowExpansionParts (L1916–L1922, L2038). -/

@[expose] public section

namespace SigmaModel.LowExpansionAux.FormalInput

variable {X X' : Type} [AddCommGroup X] [AddCommGroup X'] {n : ℕ}
  (I : SigmaModel.FormalInput X X') (φ : Leg X X' → Amb n)

noncomputable def pathPhysical : (RowOf X ⊕ X') → ℝ → Amb n :=
  pathPhysicalAt I φ (pathFineSpin I φ) (pathBlockDir I φ)

noncomputable def pathCross (f : RowOf X') (t : ℝ) : ℝ :=
  inner ℝ (pathDual I φ f t)
    (pathApply (kerT I.ops.isoM)
      (Sum.elim (pathApply I.rows (pathFineSpin I φ))
        (fun Y => pathOut φ Y - pathBlockDir I φ Y)) f t - pathDual I φ f t)

noncomputable def pathNormal (h : RowOf X' ⊕ X') (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) • inner ℝ (pathApply I.ops.isoN (pathDual I φ) h t)
    (pathApply I.ops.isoN (pathDual I φ) h t)

noncomputable def pathDefect (f : RowOf X') (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) • inner ℝ (pathDual I φ f t)
    (pathDual I φ f t - pathApply (kerT I.ops.isoM) (pathCarry I φ) f t -
      pathApply (kerT I.ops.isoN) (pathApply I.ops.isoN (pathDual I φ)) f t)

noncomputable def pathAffine (h : RowOf X ⊕ X') : ℝ → Amb n :=
  pathApply I.full (pathChart I φ) h + pathOffset I φ h

noncomputable def pathResidual (h : RowOf X ⊕ X') : ℝ → Amb n :=
  pathApply I.full (pathMean I φ) h + pathOffset I φ h

noncomputable def pathSquares (h : RowOf X ⊕ X') (t : ℝ) : ℝ :=
  inner ℝ (pathPhysical I φ h t) (pathPhysical I φ h t) -
    inner ℝ (pathAffine I φ h t) (pathAffine I φ h t) +
      inner ℝ (pathResidual I φ h t) (pathResidual I φ h t)

variable (hS : FiniteFieldStencils I) (hM : FieldMass I)
  (he : inner ℝ (φ Leg.pole) (φ Leg.pole) = 1)
  (ht : ∀ y, inner ℝ (φ Leg.pole) (φ (Leg.out y)) = 0)

include hS hM he ht in
theorem fineSpin_taylor (x : X) :
    VectorRealization φ 7 (pathFineSpin I φ x) (I.fineSpin x) :=
  pathFineSpin_taylor I φ hS he ht x (chart_norm_orders I φ hS hM he ht x)

include hS hM he ht in
theorem blockDir_taylor (Y : X') :
    VectorRealization φ 7 (pathBlockDir I φ Y) (I.blockDir Y) :=
  pathBlockDir_taylor I φ hS he ht (chart_norm_orders I φ hS hM he ht) Y
    (blockMean_norm_orders I φ hS hM he ht Y)

include hS hM he ht in
theorem physical_taylor (h : RowOf X ⊕ X') :
    VectorRealization φ 7 (pathPhysical I φ h) (I.physical h) :=
  pathPhysicalAt_taylor I φ hS he ht (fineSpin_taylor I φ hS hM he ht)
    (blockDir_taylor I φ hS hM he ht) h

include hS hM he ht in
theorem cross_taylor (f : RowOf X') :
    TaylorRealization φ 7 (pathCross I φ f) (I.crossTerm f) := by
  have h (a : RowOf X ⊕ X') : VectorRealization φ 7
      (a.elim (pathApply I.rows (pathFineSpin I φ))
        (fun Y => pathOut φ Y - pathBlockDir I φ Y))
      (a.elim (kerVec I.rows I.fineSpin) (fun Y => outSpin Y - I.blockDir Y)) := by
    cases a with
    | inl r =>
      exact VectorRealization.kernel_tsum I.rows hS.rows _ _
        (fineSpin_taylor I φ hS hM he ht) r
    | inr Y =>
      exact (pathOut_taylor φ Y he ht).sub (blockDir_taylor I φ hS hM he ht Y)
  have hh := VectorRealization.kernel_tsum (kerT I.ops.isoM) hS.isoMT _ _ h f
  have hd := pathDual_taylor I φ hS he ht f
  exact hd.dot (hh.sub hd) he ht

include hS he ht in
theorem normal_taylor (h : RowOf X' ⊕ X') :
    TaylorRealization φ 7 (pathNormal I φ h) (I.normalTerm h) := by
  have hh := VectorRealization.kernel_tsum I.ops.isoN hS.isoN _ _
    (pathDual_taylor I φ hS he ht) h
  exact (hh.dot hh he ht).smul (1 / 2)

include hS he ht in
theorem defect_taylor (f : RowOf X') :
    TaylorRealization φ 7 (pathDefect I φ f) (I.defectTerm f) := by
  have hd := pathDual_taylor I φ hS he ht f
  have hc := VectorRealization.kernel_tsum (kerT I.ops.isoM) hS.isoMT _ _
    (pathCarry_taylor I φ hS he ht) f
  have hn := VectorRealization.kernel_tsum (kerT I.ops.isoN) hS.isoNT _ _
    (fun h => VectorRealization.kernel_tsum I.ops.isoN hS.isoN _ _
      (pathDual_taylor I φ hS he ht) h) f
  exact (hd.dot ((hd.sub hc).sub hn) he ht).smul (1 / 2)

include hS he ht in
theorem affine_taylor (h : RowOf X ⊕ X') :
    VectorRealization φ 7 (pathAffine I φ h) (kerVec I.full I.chart h + I.offset h) :=
  (VectorRealization.kernel_tsum I.full hS.full _ _
    (pathChart_taylor I φ hS he ht) h).add (pathOffset_taylor I φ hS he ht h)

include hS he ht in
theorem residual_taylor (h : RowOf X ⊕ X') :
    VectorRealization φ 7 (pathResidual I φ h) (I.residual h) :=
  (VectorRealization.kernel_tsum I.full hS.full _ _
    (pathMean_taylor I φ hS he ht) h).add (pathOffset_taylor I φ hS he ht h)

include hS hM he ht in
theorem squares_taylor (h : RowOf X ⊕ X') :
    TaylorRealization φ 7 (pathSquares I φ h)
      (formalDot (I.physical h) (I.physical h) -
        formalDot (kerVec I.full I.chart h + I.offset h) (kerVec I.full I.chart h + I.offset h) +
        formalDot (I.residual h) (I.residual h)) := by
  have hp := physical_taylor I φ hS hM he ht h
  have ha := affine_taylor I φ hS he ht h
  have hr := residual_taylor I φ hS he ht h
  exact ((hp.dot hp he ht).sub (ha.dot ha he ht)).add (hr.dot hr he ht)

end SigmaModel.LowExpansionAux.FormalInput

