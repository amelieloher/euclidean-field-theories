module

public import SigmaModel.Proofs.Exp.TorusWeights.WalkRegion
public import SigmaModel.Proofs.Exp.TorusWeights.LocalExponent

/-! Inclusion-exclusion of the restricted walks on a common lift (paper L1463, L2112). -/

public section

open scoped Matrix Classical

namespace SigmaModel.TorusWeightsProof

open Bg.Polymer

noncomputable local instance decEqWalkSums : DecidableEq Lattice :=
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

/-- Cardinality of a set difference in the small support is preserved under projection. -/
theorem MatchedState.sdiff_card_eq {B R : Finset Lattice} (hB : B ⊆ P) (hR : R ⊆ B) :
    ((B.image X.T'.proj) \ (R.image X.T'.proj)).card = (B \ R).card := by
  have he : (B.image X.T'.proj) \ (R.image X.T'.proj) = (B \ R).image X.T'.proj := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hn⟩
      exact ⟨a, ⟨ha, fun hr => hn ⟨a, hr, rfl⟩⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hn⟩, rfl⟩
      refine ⟨⟨a, ha, rfl⟩, ?_⟩
      rintro ⟨b, hb, he⟩
      exact hn (h.region.patch.coarse_inj (hB (hR hb)) (hB ha) he ▸ hb)
  rw [he, Finset.card_image_of_injOn]
  intro a ha b hb hab
  exact h.region.patch.coarse_inj (hB (Finset.mem_sdiff.mp ha).1)
    (hB (Finset.mem_sdiff.mp hb).1) hab

/-- The Möbius sum over all restricted sets transports if their individual walk values do. -/
theorem MatchedState.walkSum_eq {o : Lattice} (ho : o ∈ P)
    {B : Finset Lattice} (hB : B ⊆ P)
    (F : (R : Finset Lattice) → Y.freeIn s R → ℝ)
    (F' : (R : Finset G') → X.freeIn s' R → ℝ)
    (hF : ∀ R (hR : R ⊆ P) x,
      F' (R.image X.T'.proj) (h.region.walkEquiv V q q' R hR x) = F R x) :
    X.walkSum s' F' (X.T'.proj o) (B.image X.T'.proj) = Y.walkSum s F o B := by
  classical
  unfold StepOn.walkSum
  rw [Finset.powerset_image, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro R hR
    have hr := Finset.mem_powerset.mp hR
    have hk := hr.trans hB
    rw [h.sdiff_card_eq hB hr]
    congr 1
    symm
    apply Fintype.sum_equiv (h.region.walkEquiv V q q' R hk)
    intro x
    rw [hF R hk x]
    have hx := walk_mem_free V q R x
    simp only [StepOn.free, Finset.mem_filter] at hx
    have ht : X.T.blockOf X.g X.T' (h.region.walkEquiv V q q' R hk x) =
        X.T'.proj o ↔ Y.T.blockOf Y.g Y.T' x = o :=
      h.parent_test hx.1 ho
    by_cases hp : Y.T.blockOf Y.g Y.T' x = o
    · rw [ite_eq_left hp, ite_eq_left (ht.mpr hp)]
    · rw [ite_eq_right hp, ite_eq_right (mt ht.mp hp)]
  · intro A hA D hD he
    exact TorusGeometry.image_inj h.region.patch.coarse_inj
      ((Finset.mem_powerset.mp hA).trans hB) ((Finset.mem_powerset.mp hD).trans hB) he

end SigmaModel.TorusWeightsProof
