module

public import SigmaModel.Proofs.Exp.TorusWeights.WalkRegion
public import SigmaModel.Proofs.Exp.TorusWeights.MarkedState

/-! Transport of trace and tangent walk values (paper L1460–L1463, L2112). -/

public section

open scoped Matrix Classical

namespace SigmaModel.TorusWeightsProof

open Bg.Polymer ExpTranslation

noncomputable local instance decEqWalkValues {H : Type} (P : Finset H) : DecidableEq P :=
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

/-- The finite walk index map of the matched state. -/
@[expose] noncomputable def MatchedState.walkEquiv (R : Finset Lattice) (hR : R ⊆ P) :
    Y.freeIn s R ≃ X.freeIn s' (R.image X.T'.proj) :=
  h.region.walkEquiv V q q' R hR

theorem MatchedState.traceWalk_eq (R : Finset Lattice) (hR : R ⊆ P)
    (x : Y.freeIn s R)
    (M : Matrix (Y.freeIn s R) (Y.freeIn s R) ℝ)
    (M' : Matrix (X.freeIn s' (R.image X.T'.proj)) (X.freeIn s' (R.image X.T'.proj)) ℝ)
    (hM : pullMatrix (h.walkEquiv R hR) M' = M) (j : ℕ) :
    traceTerm (X.walkC s' (R.image X.T'.proj))
      (chordMat M' (X.walkT s' (R.image X.T'.proj))) j (h.walkEquiv R hR x) =
      traceTerm (Y.walkC s R) (chordMat M (Y.walkT s R)) j x := by
  have he := traceTerm_reindex (h.walkEquiv R hR) (X.walkC s' (R.image X.T'.proj))
    (chordMat M' (X.walkT s' (R.image X.T'.proj))) j x
  have hC := h.region.walkC_eq V q q' R hR h.integration.toKernelData.toPrecisionData
  have hT := h.region.walkT_eq V q q' R hR
  change pullMatrix (h.walkEquiv R hR) _ = _ at hC
  change X.walkT s' (R.image X.T'.proj) ∘ h.walkEquiv R hR = _ at hT
  rw [← chordMat_reindex, hM, hT, hC] at he
  exact he.symm

theorem MatchedState.tangentWalk_eq (R : Finset Lattice) (hR : R ⊆ P)
    (x : Y.freeIn s R)
    (M : Matrix (Y.freeIn s R) (Y.freeIn s R) ℝ)
    (M' : Matrix (X.freeIn s' (R.image X.T'.proj)) (X.freeIn s' (R.image X.T'.proj)) ℝ)
    (hM : pullMatrix (h.walkEquiv R hR) M' = M)
    (z : X.freeIn s' (R.image X.T'.proj) → Amb n) (j : ℕ) :
    tangentTerm X.b M' (X.walkC s' (R.image X.T'.proj))
      (chordMat M' (X.walkT s' (R.image X.T'.proj)))
      (X.walkT s' (R.image X.T'.proj)) z j (h.walkEquiv R hR x) =
      tangentTerm Y.b M (Y.walkC s R) (chordMat M (Y.walkT s R)) (Y.walkT s R)
        (z ∘ h.walkEquiv R hR) j x := by
  have he := tangentTerm_reindex (h.walkEquiv R hR) X.b M'
    (X.walkC s' (R.image X.T'.proj)) (chordMat M' (X.walkT s' (R.image X.T'.proj)))
    (X.walkT s' (R.image X.T'.proj)) z j x
  have hC := h.region.walkC_eq V q q' R hR h.integration.toKernelData.toPrecisionData
  have hT := h.region.walkT_eq V q q' R hR
  change pullMatrix (h.walkEquiv R hR) _ = _ at hC
  change X.walkT s' (R.image X.T'.proj) ∘ h.walkEquiv R hR = _ at hT
  rw [← chordMat_reindex, hM, hT, hC,
    show X.b = Y.b from congrArg StepData.b h.region.folded.data.symm] at he
  rw [show Y.b = X.b from congrArg StepData.b h.region.folded.data] at he ⊢
  exact he.symm

theorem MatchedState.coordWalk_eq (R : Finset Lattice) (hR : R ⊆ P) :
    (fun y : X.freeIn s' (R.image X.T'.proj) => X.coord V q' y) ∘ h.walkEquiv R hR =
      (fun y : Y.freeIn s R => Y.coord (V₀ V) q y) := by
  funext y
  have hy := walk_mem_free V q R y
  simp only [StepOn.free, Finset.mem_filter] at hy
  exact h.region.coord_eq h.spin.toSpinAgreement V hy.1

theorem MatchedState.muWalk_eq (R : Finset Lattice) (hR : R ⊆ P) :
    (fun y : X.freeIn s' (R.image X.T'.proj) => X.mu s' y) ∘ h.walkEquiv R hR =
      (fun y : Y.freeIn s R => Y.mu s y) := by
  funext y
  exact h.region.mu_eq h.integration V q q' h.spin.toSpinAgreement ⟨y, walk_mem_free V q R y⟩

theorem MatchedState.matAt_eq (R : Finset Lattice) (hR : R ⊆ P) (j : ℕ)
    (x : Y.freeIn s R) :
    X.matAt s' (R.image X.T'.proj) j (h.walkEquiv R hR x) = Y.matAt s R j x := by
  unfold StepOn.matAt
  dsimp only
  have hA := h.region.walkA_eq V q q' R hR h.integration.toKernelData.toPrecisionData
  change pullMatrix (h.walkEquiv R hR) _ = _ at hA
  rw [h.traceWalk_eq R hR x _ _ hA,
    h.tangentWalk_eq R hR x _ _ hA, h.tangentWalk_eq R hR x _ _ hA,
    h.coordWalk_eq R hR, h.muWalk_eq R hR]

end SigmaModel.TorusWeightsProof
