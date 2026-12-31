module

public import SigmaModel.Proofs.Exp.TorusWeights.FactorsLocal
public import SigmaModel.Proofs.Obs.Loads.SmallLayerProjection

/-! Agreement of inherited fine-family terms (paper L1055, L1471, L2112). -/

public section

open scoped Matrix Classical

namespace SigmaModel.TorusWeightsProof

open Bg.Polymer

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']
variable {X : StepOn 𝕜 n G G'} {Y : StepOn 𝕜 n Lattice Lattice}
    {C : Finset (StepLabel Lattice Lattice)} {w₀ w : ℝ}
    (h : RegionLift X Y C w₀ w)

local notation "f" => projLabel X.T X.T'
local notation "P" => supportUnion Y.supp C
local notation "P'" => supportUnion X.supp (C.image f)
local notation "m" => StepOn.patternOf C
local notation "m'" => StepOn.patternOf (C.image f)
local notation "V₀" V => (fun o => V (X.T'.proj o))

include h

/-- The parent layer around the raw placement of a factor gives the fine small-support test. -/
theorem RegionLift.small_fine (hs : IsSmallSet w₀ P) (hside : 2 ≤ X.g.side)
    {l : StepLabel Lattice Lattice} (hl : l ∈ C) (S : Finset Lattice)
    (hPar : ∀ x ∈ S, X.g.index x ∈ Y.place l) :
    IsSmallSet (X.g.side * w₀) S := by
  obtain ⟨c, hc⟩ := hs
  apply SmallLayerProjection.proof X.g S c w₀ h.patch.grid hside
  intro x hx z hz
  apply hc
  apply TorusGeometry.supp_subset_union Y.supp hl
  unfold StepOn.supp
  rw [h.folded.plane.2, h.geometry.grid_eq]
  have hz' : euclNorm z ≤ 2 := by
    apply (ObsLoads.euclNorm_le_stepNorm z).trans
    have hn (i : Fin 2) : (z i).natAbs ≤ 1 := by
      have hi : ((z i).natAbs : ℤ) ≤ 1 := by rw [Int.natCast_natAbs]; exact hz i
      exact_mod_cast hi
    have h0 := hn 0
    have h1 := hn 1
    unfold stepNorm
    exact_mod_cast (show (z 0).natAbs + (z 1).natAbs ≤ 2 by omega)
  simp only [wide, Finset.mem_biUnion, Finset.mem_image]
  refine ⟨X.g.index x, hPar x hx, X.g.index x + z, ?_, rfl⟩
  rw [Tools.mem_plane_ball]
  change euclNorm (X.g.index x + z - X.g.index x) ≤ _
  rw [add_sub_cancel_left]
  apply hz'.trans
  have hn : 0 ≤ (if l.IsMark then 50 else 20 : ℝ) * Y.M / X.g.side := by
    split_ifs <;> positivity
  linarith

theorem RegionLift.old_parent {A : Finset Lattice} {J : Finset (EdgeOf Lattice)}
    (hl : StepLabel.old A J ∈ C) {x : Lattice} (hx : x ∈ A) :
    X.g.index x ∈ Y.place (.old A J) := by
  have hne := TorusGeometry.old_nonempty (TorusGeometry.oldOK_of_valid h.valid hl)
  simp only [StepOn.place, ite_eq_right hne.ne_empty, blocksOf, Finset.mem_image]
  refine ⟨x, hx, ?_⟩
  rw [h.folded.plane.1, h.folded.plane.2, h.geometry.grid_eq]
  rfl

variable (V : Config G' n) (q : Config Lattice n) (q' : Config G n)
    (hq : SpinAgreement (X := X) (Y := Y) (C := C) q q')

local notation "s" => StepState.mk P m (V₀ V) q
local notation "s'" => StepState.mk P' m' V q'

include hq

/-- Fine old labels have their entire support inside a small inherited patch,
so the incoming keyed weights transport exactly. -/
theorem RegionLift.old_factor_eq (hs : IsSmallSet w₀ P) (hside : 2 ≤ X.g.side)
    {κ : ℝ} (hK : Y.K.IsRegular Y.T Y.M Y.u 32 κ)
    {A : Finset Lattice} {J : Finset (EdgeOf Lattice)}
    (hl : StepLabel.old A J ∈ C) :
    X.factor s' (f (.old A J)) = Y.factor s (.old A J) := by
  have hPar : ∀ x ∈ A, X.g.index x ∈ Y.place (.old A J) :=
    fun _ hx => h.old_parent hl hx
  have hsA := h.small_fine hs hside hl A hPar
  have hJ := (h.valid.old A J hl).2
  rw [h.folded.plane.1] at hJ
  have hEq := (h.folded.agrees A J hsA hJ q').2
  change X.K (A.image X.T.proj) (J.image X.T.projEdge) q' =
    Y.K A J (fun x => q' (X.T.proj x)) at hEq
  have hVal : Y.K A J (fun x => q' (X.T.proj x)) = Y.K A J q := by
    apply hK.isLocal
    intro x hx
    apply hq.sites
    apply (h.mem_sites_iff x).mpr
    have hp : X.g.index x ∈ P := place_sub (Y := Y) hl (hPar x hx)
    rw [h.geometry.grid_eq, h.folded.plane.1, h.folded.plane.2]
    exact hp
  change X.factor s' (.old (A.image X.T.proj) (J.image X.T.projEdge)) = _
  simp only [StepOn.factor]
  change (X.att s' (X.place (f (.old A J))) : 𝕜) *
      X.K (A.image X.T.proj) (J.image X.T.projEdge) q' =
    (Y.att s (Y.place (.old A J)) : 𝕜) * Y.K A J q
  rw [h.att_eq V q q' hq hl, hEq, hVal]

end SigmaModel.TorusWeightsProof
