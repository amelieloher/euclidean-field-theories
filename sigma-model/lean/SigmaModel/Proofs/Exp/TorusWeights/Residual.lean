module

public import SigmaModel.Proofs.Exp.TorusWeights.WalkValues
public import SigmaModel.Proofs.Exp.TorusWeights.WalkDiag

/-! Transport of the residual walk values (paper L1460–L1463, L2112). -/

public section

open scoped Matrix Classical

namespace SigmaModel.TorusWeightsProof

open Bg.Polymer ExpTranslation

noncomputable local instance decEqResidual {H : Type} (P : Finset H) : DecidableEq P :=
  @Subtype.instDecidableEq H (fun x => x ∈ P) (Classical.decEq H)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']
variable {X : StepOn 𝕜 n G G'} {Y : StepOn 𝕜 n Lattice Lattice}
    {C : Finset (StepLabel Lattice Lattice)} {w₀ w : ℝ}
    {V : Config G' n} {q : Config Lattice n} {q' : Config G n}
    {A₀ : Lattice → Option Lattice} {A : G' → Option Lattice}
    (h : MatchedState (X := X) (Y := Y) (C := C) (w₀ := w₀) (w := w) V q q' A₀ A)

local notation "f" => projLabel X.T X.T'
local notation "P" => supportUnion Y.supp C
local notation "P'" => supportUnion X.supp (C.image f)
local notation "m" => StepOn.patternOf C
local notation "m'" => StepOn.patternOf (C.image f)
local notation "V₀" V => (fun o => V (X.T'.proj o))
local notation "s" => StepState.mk P m (V₀ V) q
local notation "s'" => StepState.mk P' m' V q'

include h

theorem MatchedState.defectWalk_eq (R : Finset Lattice) (hR : R ⊆ P)
    (x : Y.freeIn s R) (j : ℕ) :
    @walkDiag G (Classical.decEq G) (X.freeIn s' (R.image X.T'.proj)) kerOne
      (@windowDefect G (Classical.decEq G) X.prec X.T.dist (X.free P' m') X.range 0)
      j (h.walkEquiv R hR x) =
    @walkDiag Lattice (Classical.decEq Lattice) (Y.freeIn s R) kerOne
      (@windowDefect Lattice (Classical.decEq Lattice) Y.prec Y.T.dist
        (Y.free P m) Y.range 0) j x := by
  classical
  refine @walkDiag_equiv Lattice G (Classical.decEq Lattice) (Classical.decEq G)
    _ _ (h.walkEquiv R hR) _ _ _ _ ?_ ?_ j x
  · intro a b
    simp only [kerOne]
    have e : (h.walkEquiv R hR a).val = (h.walkEquiv R hR b).val ↔ a.val = b.val := by
      simp only [← Subtype.ext_iff, Equiv.apply_eq_iff_eq]
    by_cases hb : a.val = b.val
    · rw [ite_eq_left (e.mpr hb), ite_eq_left hb]
    · rw [ite_eq_right (mt e.mp hb), ite_eq_right hb]
  · intro a b
    have he := h.region.defect_eq h.integration.toKernelData.toPrecisionData 0
      ⟨a, walk_mem_free V q R a⟩ ⟨b, walk_mem_free V q R b⟩
    change @windowDefect G (Classical.decEq G) X.prec X.T.dist (X.free P' m')
        X.range 0 (X.T.proj a) (X.T.proj b) =
      @windowDefect Lattice (Classical.decEq Lattice) Y.prec Y.T.dist (Y.free P m)
        Y.range 0 a b
    convert he <;> rfl

theorem MatchedState.resolventWalk_eq (R : Finset Lattice) (hR : R ⊆ P)
    (x : Y.freeIn s R) (j : ℕ) (v : ℝ) :
    @walkDiag G (Classical.decEq G) (X.freeIn s' (R.image X.T'.proj))
      (@windowCov G (Classical.decEq G) X.prec X.T.dist (X.free P' m') X.range v)
      (fun a b => -@windowDefect G (Classical.decEq G) X.prec X.T.dist
        (X.free P' m') X.range v a b) j (h.walkEquiv R hR x) =
    @walkDiag Lattice (Classical.decEq Lattice) (Y.freeIn s R)
      (@windowCov Lattice (Classical.decEq Lattice) Y.prec Y.T.dist (Y.free P m) Y.range v)
      (fun a b => -@windowDefect Lattice (Classical.decEq Lattice) Y.prec Y.T.dist
        (Y.free P m) Y.range v a b) j x := by
  classical
  refine @walkDiag_equiv Lattice G (Classical.decEq Lattice) (Classical.decEq G)
    _ _ (h.walkEquiv R hR) _ _ _ _ ?_ ?_ j x
  · intro a b
    have he := h.region.covariance_eq h.integration.toKernelData.toPrecisionData v
      ⟨a, walk_mem_free V q R a⟩ ⟨b, walk_mem_free V q R b⟩
    change @windowCov G (Classical.decEq G) X.prec X.T.dist (X.free P' m')
        X.range v (X.T.proj a) (X.T.proj b) =
      @windowCov Lattice (Classical.decEq Lattice) Y.prec Y.T.dist (Y.free P m)
        Y.range v a b
    convert he <;> rfl
  · intro a b
    have he := h.region.defect_eq h.integration.toKernelData.toPrecisionData v
      ⟨a, walk_mem_free V q R a⟩ ⟨b, walk_mem_free V q R b⟩
    apply congrArg Neg.neg
    change @windowDefect G (Classical.decEq G) X.prec X.T.dist (X.free P' m')
        X.range v (X.T.proj a) (X.T.proj b) =
      @windowDefect Lattice (Classical.decEq Lattice) Y.prec Y.T.dist (Y.free P m)
        Y.range v a b
    convert he <;> rfl

theorem MatchedState.resTangent_eq (R : Finset Lattice) (hR : R ⊆ P)
    (x : Y.freeIn s R) (z : X.freeIn s' (R.image X.T'.proj) → Amb n) :
    (let A := X.walkA s' (R.image X.T'.proj)
     let H := X.walkH s' (R.image X.T'.proj)
     X.b / 2 * ∑ y, (H - A) (h.walkEquiv R hR x) y *
       inner ℝ (z (h.walkEquiv R hR x)) (z y)) =
    (let A := Y.walkA s R
     let H := Y.walkH s R
     Y.b / 2 * ∑ y, (H - A) x y * inner ℝ ((z ∘ h.walkEquiv R hR) x)
       ((z ∘ h.walkEquiv R hR) y)) := by
  dsimp only
  rw [show Y.b = X.b from congrArg StepData.b h.region.folded.data]
  congr 1
  rw [← (h.walkEquiv R hR).sum_comp]
  apply Finset.sum_congr rfl
  intro y _
  have hA := congrArg (fun M => M x y)
    (h.region.walkA_eq V q q' R hR h.integration.toKernelData.toPrecisionData)
  have hH := congrArg (fun M => M x y)
    (h.region.walkH_eq V q q' R hR h.integration.toKernelData.toPrecisionData)
  simp only [pullMatrix_apply] at hA hH
  change _ * _ = _ * _
  rw [Matrix.sub_apply, Matrix.sub_apply]
  rw [← hA, ← hH]
  rfl

theorem MatchedState.resAt_eq (R : Finset Lattice) (hR : R ⊆ P)
    (x : Y.freeIn s R) :
    X.resAt s' (R.image X.T'.proj) (h.walkEquiv R hR x) = Y.resAt s R x := by
  classical
  unfold StepOn.resAt
  dsimp only
  have hA := h.region.walkA_eq V q q' R hR h.integration.toKernelData.toPrecisionData
  have hH := h.region.walkH_eq V q q' R hR h.integration.toKernelData.toPrecisionData
  change pullMatrix (h.walkEquiv R hR) _ = _ at hA hH
  have ht := h.resTangent_eq R hR x (fun y => X.coord V q' y)
  have hm := h.resTangent_eq R hR x (fun y => X.mu s' y)
  rw [ht, hm]
  simp only [h.traceWalk_eq R hR x _ _ hA, h.traceWalk_eq R hR x _ _ hH,
    h.tangentWalk_eq R hR x _ _ hA, h.tangentWalk_eq R hR x _ _ hH,
    h.coordWalk_eq R hR, h.muWalk_eq R hR,
    h.defectWalk_eq R hR x, h.resolventWalk_eq R hR x]

end SigmaModel.TorusWeightsProof
