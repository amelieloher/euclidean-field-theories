module

public import SigmaModel.Proofs.Exp.SquareSymmetry.StateSigned
public import SigmaModel.Proofs.Exp.SquareSymmetry.StateReadouts

/-! Squares, affine fields and means under the square action (L1217–L1224, L1324–L1329, L1752). -/

@[expose] public section

open scoped Matrix
open Classical
namespace SigmaModel.ExpSquareSymmetry

open ExpTranslation (PlaneStep)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {D : StepData}
  {F : TermFamily 𝕜 n Lattice} {K : WeightFamily 𝕜 n Lattice} {h : Code}
  (H : SquareData D h) (s : StepState n Lattice Lattice)
include H

local notation "X" => PlaneStep D F K
local notation "s'" => pushState D.g h s
local notation "G" => H.geometry (F := F) (K := K)

theorem state_energy (clip : Bool) (A : Lattice → Option Lattice) :
    EnergyRelabel
      (D := (X).energyIn s.B clip s.q s.V ((X).chosen A s.q))
      (D' := (X).energyIn (s').B clip (s').q (s').V ((X).chosen (pushChoice D.g h A) (s').q))
      (fineSigned H s) (coarseSigned (F := F) (K := K) H s)
      (PlaneSymmetry.blockEquiv (h := h) s.B) (normalSigned (F := F) (K := K) H s) := by
  have hl := cut_laws (F := F) (K := K) H
  constructor
  · simp only [StepOn.energyIn]
  · simp only [StepOn.energyIn]
  · simp only [StepOn.energyIn]
  · simp only [StepOn.energyIn]
  · simp only [StepOn.energyIn]
  · intro e f
    simp only [StepOn.energyIn,fineSigned_val,fineSigned_sign]
    exact hl.root e f
  · intro e f
    simp only [StepOn.energyIn,coarseSigned_val,coarseSigned_sign]
    exact hl.root' e f
  · intro r t
    simp only [StepOn.energyIn]
    cases r with
    | inl r => exact hl.isoM (r.1,r.2.val) (t.1,t.2.val)
    | inr Y => exact kerIsoM_sym (F := F) (K := K) H (.inr Y.val) (t.1,t.2.val)
  · intro r t
    simp only [StepOn.energyIn]
    cases r with
    | inl r => exact hl.isoN (r.1,r.2.val) (t.1,t.2.val)
    | inr Y => exact hl.isoN' Y.val (t.1,t.2.val)
  · intro e
    simp only [StepOn.energyIn,fineSigned_val]
    exact stateFineMask s D.S.rStar D.u e.val
  · intro e
    cases clip
    · simp only [StepOn.energyIn, Bool.false_eq_true, ite_false]
    · simp only [StepOn.energyIn,coarseSigned_val,ite_true]
      exact stateCoarseMask s D.S.rStar D.u' e.val
  · intro e
    simp only [StepOn.energyIn,fineSigned_val,fineSigned_sign]
    exact stateFineDiff s e.val
  · intro e
    simp only [StepOn.energyIn,coarseSigned_val,coarseSigned_sign]
    exact stateCoarseDiff s e.val
  · intro Y
    simp only [StepOn.energyIn]
    change ((s').V (symMap h Y.val) : Amb n) -
        (X).chosen (pushChoice D.g h A) (s').q (symMap h Y.val) =
      (s.V Y.val : Amb n) - (X).chosen A s.q Y.val
    rw [stateV,chosen_sym H]

theorem state_quad :
    EnergyRelabel (D := (X).quad s.B s.q s.V) (D' := (X).quad (s').B (s').q (s').V)
      (fineSigned H s) (coarseSigned (F := F) (K := K) H s)
      (PlaneSymmetry.blockEquiv (h := h) s.B) (normalSigned (F := F) (K := K) H s) := by
  have hp : pushChoice D.g h (fun _ => none) = fun _ => none := by
    funext Y
    simp only [pushChoice, Option.map_none]
  have he := state_energy (F := F) (K := K) H s false (fun _ => none)
  rw [hp] at he
  simpa only [StepOn.quad] using he

end SigmaModel.ExpSquareSymmetry
