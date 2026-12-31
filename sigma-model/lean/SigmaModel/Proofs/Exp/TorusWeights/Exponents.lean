module

public import SigmaModel.Proofs.Exp.TorusWeights.Residual
public import SigmaModel.Proofs.Exp.TorusWeights.WalkSums
public import SigmaModel.Proofs.Exp.TorusWeights.TailOut
public import SigmaModel.Proofs.Exp.TorusWeights.Polynomial

/-! Equality of the exponent belonging to each projected term label (paper L1459–L1468, L2112). -/

public section

open scoped Matrix Classical

namespace SigmaModel.TorusWeightsProof

open Bg.Polymer

noncomputable local instance decEqExponents : DecidableEq Lattice :=
  fun a b => Classical.propDecidable (a = b)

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

theorem MatchedState.matExp_eq (j : Fin 3) {o : Lattice} (ho : o ∈ P)
    {B : Finset Lattice} (hB : B ⊆ P) :
    X.matExp s' j (X.T'.proj o) (B.image X.T'.proj) = Y.matExp s j o B := by
  unfold StepOn.matExp
  apply h.walkSum_eq ho hB
  intro R hR x
  by_cases hj : j = 2
  · simp only [hj, ite_true]
    exact tsum_congr fun l => h.matAt_eq R hR (l + 2) x
  · simp only [hj, ite_false]
    exact h.matAt_eq R hR j x

theorem MatchedState.resExp_eq {o : Lattice} (ho : o ∈ P) {B : Finset Lattice}
    (hB : B ⊆ P) :
    X.resExp s' (X.T'.proj o) (B.image X.T'.proj) = Y.resExp s o B := by
  unfold StepOn.resExp
  exact h.walkSum_eq ho hB _ _ fun R hR x => h.resAt_eq R hR x

theorem MatchedState.expo_eq {r : ℕ} {δ : ℝ}
    (hF : Y.F.IsRegular Y.T r Y.M Y.u 32 δ)
    (hF' : X.F.IsRegular X.T r X.M X.u 32 δ)
    (hs : IsSmallSet w₀ P) (hside : 2 ≤ X.g.side)
    {κ : TermKind} {o : Lattice} {B : Finset Lattice} {i : Fin 3}
    (hl : StepLabel.term κ o B i ∈ C) :
    X.expo s' κ (X.T'.proj o) (B.image X.T'.proj) = Y.expo s κ o B := by
  have ho : o ∈ P := place_sub hl (by simp [StepOn.place])
  have hB : B ⊆ P := fun _ hz => place_sub hl (by simp [StepOn.place, hz])
  cases κ with
  | loc =>
    simp only [StepOn.expo, Finset.image_eq_empty, h.locExp_eq ho]
  | mat j =>
    simp only [StepOn.expo, h.matExp_eq j ho hB]
  | res =>
    simp only [StepOn.expo, h.resExp_eq ho hB]
  | tail =>
    simp only [StepOn.expo, h.tailIn_eq ho hB, h.tailOut_eq ho hB,
      show Y.b = X.b from congrArg StepData.b h.region.folded.data]
  | poly j =>
    simp only [StepOn.expo, h.region.polyExp_eq V q q' h.spin.toSpinAgreement (j + 1) ho hB]
  | smooth =>
    exact h.region.smoothExp_eq V q q' h.spin.toSpinAgreement hF hF' hs hside hl

end SigmaModel.TorusWeightsProof
