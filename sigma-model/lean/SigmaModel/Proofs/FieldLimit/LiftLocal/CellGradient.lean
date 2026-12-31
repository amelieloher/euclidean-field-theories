module

public import SigmaModel.Defs.FieldLimit.Drift
public import SigmaModel.Proofs.FieldLimit.CellResidual.Gradient
public import SigmaModel.Proofs.FieldLimit.CellResidual.Projection
public import SigmaModel.Proofs.FormCalc.NormDual.Fibre
public import SigmaModel.Proofs.FormCalc.Restrict.Potential
public import SigmaModel.Proofs.FieldLimit.DriftPatch.Geometry

/-! FieldLiftLocal, L8019–L8033: ambient gradients read on embedded cells. -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.FieldLiftLocalAux

open FormCalc

variable {R n : ℕ}

/-- The continuous linear read of ambient coordinates on a finite cell. -/
noncomputable def cellRestrict (Z : Finset (Site R R)) : (Site R R → Amb n) →L[ℝ] (Z → Amb n) :=
  ContinuousLinearMap.pi fun x => ContinuousLinearMap.proj x.val

/-- Restricting the ambient tangent frame to a cell preserves the local frame. -/
theorem cellRestrict_frame (Z : Finset (Site R R)) (q : Config (Site R R) n)
    (x : Z) (i : Fin n) :
    cellRestrict Z (frame q (x.val,i)) = frame (Z.restrict q) (x,i) := by
  classical
  funext y
  by_cases h : y = x
  · subst y
    simp [cellRestrict, frame, ambFrame, ambient]
  · have h' : y.val ≠ x.val := fun he => h (Subtype.ext he)
    simp [cellRestrict, frame, ambFrame, Pi.single, h, h']

/-- An ambient frame outside the cell restricts to zero. -/
theorem cellRestrict_frame_zero (Z : Finset (Site R R)) (q : Config (Site R R) n)
    (x : Site R R) (i : Fin n) (hx : x ∉ Z) :
    cellRestrict Z (frame q (x,i)) = 0 := by
  classical
  funext y
  have h : y.val ≠ x := fun h => hx (h ▸ y.property)
  simp [cellRestrict, frame, ambFrame, Pi.single, h]

/-- A cell gradient on the full configuration, extended by zero off the cell. -/
theorem cellGradient_support [NeZero R] (Z : Finset (Site R R))
    (F : (Z → Amb n) → ℝ) (hF : Differentiable ℝ F)
    (q : Config (Site R R) n) (x : Site R R) (hx : x ∉ Z) (i : Fin n) :
    fieldGradient (F ∘ cellRestrict Z) q (fun _ => (x,i)) = 0 := by
  simp only [fieldGradient, oneArr]
  rw [fderiv_comp _ (hF _) (cellRestrict Z).differentiableAt,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, cellRestrict_frame_zero Z q x i hx,
    map_zero]

/-- Conditioning the full cell gradient on that cell gives its local gradient. -/
theorem cellGradient_box [NeZero R] (Z : Finset (Site R R))
    (F : (Z → Amb n) → ℝ) (hF : Differentiable ℝ F) (η : Config (Site R R) n) :
    boxArr Z (fieldGradient (F ∘ cellRestrict Z)) η =
      fun q I => fderiv ℝ F (ambient q) (frame q (I 0)) := by
  funext q I
  simp only [boxArr, fieldGradient, oneArr]
  rw [fderiv_comp _ (hF _) (cellRestrict Z).differentiableAt,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, cellRestrict_frame]
  have he : Z.restrict (glue Z q η) = q := NormDualTools.restrict_glue η q
  rw [he]
  have hr : cellRestrict Z (ambient (glue Z q η)) = ambient q := by
    funext x
    exact congrArg Subtype.val (glue_of_mem q η x.property)
  rw [hr]

/-- Gradients commute with weighted smooth finite sums. -/
theorem fieldGradient_sum {I : Type} [Fintype I] [NeZero R]
    (F : I → (Site R R → Amb n) → ℝ) (hF : ∀ i, Differentiable ℝ (F i))
    (w : I → ℝ) (q : Config (Site R R) n) (J : Idx (Site R R) n 1) :
    fieldGradient (fun v => ∑ i, w i * F i v) q J =
      ∑ i, w i * fieldGradient (F i) q J := by
  simp only [fieldGradient, oneArr]
  rw [fderiv_fun_sum (fun i _ => (hF i _).const_mul _), _root_.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_const_mul (hF i _), _root_.smul_apply, smul_eq_mul]

/-- Scalar field on a microscopic cell, read through its subtype. -/
@[expose] noncomputable def cellScalar {L : ℕ} [NeZero L] (ρ : ℝ → ℝ) (c : ℝ) (S : ℕ → ℝ)
    (k : ℕ) (a : Site R R) (u : Amb n) :
    (square a (L^k) → Amb n) → ℝ :=
  fun q => inner ℝ u (mobBoxDirection (L := L) ρ c S k a q)

/-- Cell scalar smoothness from the direction's ambient smoothness. -/
theorem cellScalar_smooth {L : ℕ} [NeZero L] (ρ : ℝ → ℝ) (c : ℝ) (S : ℕ → ℝ)
    (k : ℕ) (a : Site R R) (u : Amb n) (hfit : L^k ≤ R)
    (hy : ContDiff ℝ (⊤ : ℕ∞) (mobDirection (n := n) (L := L) ρ c S k)) :
    ContDiff ℝ (⊤ : ℕ∞) (cellScalar (L := L) ρ c S k a u) := by
  unfold cellScalar
  apply ContDiff.inner ℝ contDiff_const
  rw [MobResidualProof.boxDirection_eq ρ c S k a hfit]
  exact hy.comp (MobResidualProof.cellRead a hfit).contDiff

/-- Rewrite the plane field as a finite sum of the scalar cell tests. -/
theorem fieldSmooth_scalar_sum {L : ℕ} [NeZero L] (ρ : ℝ → ℝ) (c : ℝ) (S : ℕ → ℝ)
    (k : ℕ) (m : ℝ) (ζ h f : E2 → ℝ) (o : Lattice) (u : Amb n)
    (D : Finset Lattice) (hw : ∀ z ∉ D, fieldWeight m⁻¹ (fieldLocalize ζ h m f) z = 0) :
    (fun q : Site R R → Amb n =>
      inner ℝ u (fieldSmoothAmbient (L := L) ρ c S k m ζ h f
        (fun x => q (fieldCorner R R (L^k) o + x)))) =
    fun q => ∑ z : D, (Real.sqrt (S k) * fieldWeight m⁻¹ (fieldLocalize ζ h m f) z.val) *
      cellScalar (L := L) ρ c S k (fieldCorner R R (L^k) (o+z.val)) u
        (cellRestrict (square (fieldCorner R R (L^k) (o+z.val)) (L^k)) q) := by
  classical
  funext q
  unfold fieldSmoothAmbient
  rw [tsum_eq_sum (s := D) (fun z hz => by rw [hw z hz, zero_smul]), inner_smul_right,
    inner_sum, Finset.mul_sum]
  rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro z hz
  rw [inner_smul_right, ← mul_assoc]
  congr 1
  unfold cellScalar mobBoxDirection
  congr 2
  funext x
  have hx : mobSite (fieldCorner R R (L^k) (o+z)) x ∈
      square (fieldCorner R R (L^k) (o+z)) (L^k) := by
    apply CostTuples.mem_square_coords.mpr
    exact ⟨x.1.val, x.1.isLt, x.2.val, x.2.isLt, rfl⟩
  rw [dite_eq_left hx, show cellRestrict _ q _ = q (mobSite
    (fieldCorner R R (L^k) (o+z)) x) from rfl]
  apply congrArg q
  have ha : fieldCorner R R (L^k) (o+(z : Lattice)) =
      fieldCorner R R (L^k) o + fieldCorner R R (L^k) z := by
    simp [fieldCorner, Bg.reduceSite, Pi.add_apply, mul_add]
  rw [ha]
  simp [mobSite, add_assoc]

/-- The restriction of a smooth gradient on any ambient configuration is a
smooth gradient on a conditional box. Consequently the gradient projection fixes it. -/
theorem fieldGradient_box_fixed [NeZero R] (hn : 0 < n) (β : ℝ)
    (Q : Finset (Site R R)) (F : (Site R R → Amb n) → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (η : Config (Site R R) n) :
    pointProjection β Q (fieldGradient F) η = boxCls β Q (fieldGradient F) η := by
  classical
  let ν := condLaw β Q η
  let : IsProbabilityMeasure ν := isProbabilityMeasure_condLaw hn β Q η
  let L : (Q → Amb n) →L[ℝ] (Site R R → Amb n) :=
    ContinuousLinearMap.pi fun x => if h : x ∈ Q then ContinuousLinearMap.proj ⟨x,h⟩ else 0
  let E (u : Q → Amb n) : Site R R → Amb n :=
    L u + fun x => if x ∈ Q then 0 else (η x : Amb n)
  have hE : ContDiff ℝ (⊤ : ℕ∞) E := L.contDiff.add contDiff_const
  have hval (q : Config Q n) : E (ambient q) = ambient (glue Q q η) := by
    funext x
    by_cases hx : x ∈ Q <;> simp [E,L,ambient,glue,hx]
  have hderiv (q : Config Q n) (a : Q × Fin n) :
      L (frame q a) = frame (glue Q q η) (a.1.val,a.2) := by
    funext x
    by_cases hx : x ∈ Q
    · by_cases h' : x = a.1.val
      · subst x
        simp [L,frame,ambFrame,ambient,glue,a.1.property]
      · have hh : (⟨x,hx⟩ : Q) ≠ a.1 := fun h => h' (congrArg Subtype.val h)
        simp [L,frame,ambFrame,ambient,Pi.single,hx,h',hh]
    · have hh : x ≠ a.1.val := fun h => hx (h ▸ a.1.property)
      simp [L,frame,ambFrame,Pi.single,hx,hh]
  have hbox : boxArr Q (fieldGradient F) η = MobResidualProof.gradArray (F ∘ E) := by
    funext q I
    simp only [boxArr, fieldGradient, oneArr, MobResidualProof.gradArray]
    have hd : HasFDerivAt E L (ambient q) := L.hasFDerivAt.add_const _
    rw [fderiv_comp _ (hF.differentiable (by simp) _) hd.differentiableAt,
      hd.fderiv, ContinuousLinearMap.comp_apply, hval, hderiv]
  unfold pointProjection boxCls
  rw [hbox]
  let : CompleteSpace (pointGradientSpan (condLaw β Q η)) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  apply Submodule.starProjection_eq_self_iff.mpr
  exact FieldCellResidual.gradient_mem_span ν _ (hF.comp hE)

end SigmaModel.FieldLiftLocalAux
