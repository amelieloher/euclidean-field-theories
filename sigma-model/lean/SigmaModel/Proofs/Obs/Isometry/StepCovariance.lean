module

public import SigmaModel.Proofs.Obs.Isometry.StepInput
public import SigmaModel.Proofs.Obs.Isometry.Conjugation
public import SigmaModel.Proofs.Obs.Isometry.CurlBounds

/-!
# Block translations and quarter turns of the preliminary defects
(Isometry, L946, L984, L990–L1006).
-/

public section

namespace SigmaModel.ObsIsometry

open StepSymmetry ObsEdgeLift
open scoped Matrix

local infixr:75 " ⬝ " => kerMul
local postfix:max "ᵀₖ" => kerT

theorem kernel_sub_move {X Y : Type} {e : X ≃ X} {f : Y ≃ Y} {s : X → ℝ} {t : Y → ℝ}
    {K J : X → Y → ℝ} (hK : KernelMoved e f s t K) (hJ : KernelMoved e f s t J) :
    KernelMoved e f s t (K - J) := by
  intro x y
  simp only [Pi.sub_apply]
  rw [hK x y, hJ x y]
  ring

theorem edgeKer_shift (z : Lattice) (β : EdgeCoef) :
    KernelMoved (StepSymmetry.EdgeMove.shift Periods.plane z).edge
      (StepSymmetry.EdgeMove.shift Periods.plane z).edge
      (StepSymmetry.EdgeMove.shift Periods.plane z).sign
      (StepSymmetry.EdgeMove.shift Periods.plane z).sign
      (edgeKer β) := by
  intro e f
  change β (f.1 + z - (e.1 + z)) e.2 f.2 = 1 * 1 * β (f.1 - e.1) e.2 f.2
  simp

namespace StepInput

variable {A : ℕ → ℝ} {F : FormClass} {p : PreliminaryFamily F} {a B : ℝ}
    (d : StepInput A p a B)

theorem H_shift (e f : EdgeOf Lattice) (Z : Lattice) :
    d.H (e.1 + Z, e.2) (f.1 + Z, f.2) = d.H e f := by
  let t := StepSymmetry.EdgeMove.shift Periods.plane Z
  let s := StepSymmetry.EdgeMove.shift Periods.plane (d.g.mat *ᵥ Z)
  have hT : KernelMoved s.edge t.edge s.sign t.sign d.T := by
    intro e f
    change d.T (e.1 + d.g.mat *ᵥ Z, e.2) (f.1 + Z, f.2) = 1 * 1 * d.T e f
    simpa using d.map_shift e f Z
  have hJ := edgeKer_shift (d.g.mat *ᵥ Z) d.J
  have hJ' := edgeKer_shift Z d.J'
  have hB := edgeKer_shift Z d.β'
  have hU : KernelMoved t.edge t.edge t.sign t.sign d.U :=
    kernel_sub_move (kernel_sub_move hJ'
      (kernel_mul_move (kernel_transpose_move hT) (kernel_mul_move hJ hT s.sign_sq) s.sign_sq))
      (kernel_mul_move t.grad_move (kernel_transpose_move t.grad_move) (fun _ => one_mul _))
  have hH : KernelMoved t.edge t.edge t.sign t.sign d.H :=
    kernel_mul_move hB (kernel_mul_move hU hB t.sign_sq) t.sign_sq
  have hh := hH e f
  change d.H (e.1 + Z, e.2) (f.1 + Z, f.2) = 1 * 1 * d.H e f at hh
  simpa only [one_mul] using hh

theorem W_shift (x : Lattice) (f : EdgeOf Lattice) (Z : Lattice) :
    d.W (x + d.g.mat *ᵥ Z) (f.1 + Z, f.2) = d.W x f := by
  let t := StepSymmetry.EdgeMove.shift Periods.plane Z
  let s := StepSymmetry.EdgeMove.shift Periods.plane (d.g.mat *ᵥ Z)
  have hT : KernelMoved s.edge t.edge s.sign t.sign d.T := by
    intro e f
    change d.T (e.1 + d.g.mat *ᵥ Z, e.2) (f.1 + Z, f.2) = 1 * 1 * d.T e f
    simpa using d.map_shift e f Z
  have hJ := edgeKer_shift (d.g.mat *ᵥ Z) d.J
  have hB := edgeKer_shift Z d.β'
  have hC : KernelMoved (Equiv.addRight (d.g.mat *ᵥ Z)) s.edge (fun _ => 1) s.sign curlKer := by
    intro x e
    change curlKer (x + d.g.mat *ᵥ Z) (e.1 + d.g.mat *ᵥ Z, e.2) =
      1 * 1 * curlKer x e
    simpa using curl_translate x e.1 (d.g.mat *ᵥ Z) e.2
  have hW : KernelMoved (Equiv.addRight (d.g.mat *ᵥ Z)) t.edge (fun _ => 1) t.sign d.W :=
    kernel_mul_move hC (kernel_mul_move hJ (kernel_mul_move hT hB t.sign_sq)
      s.sign_sq) s.sign_sq
  have hh := hW x f
  change d.W (x + d.g.mat *ᵥ Z) (f.1 + Z, f.2) = 1 * 1 * d.W x f at hh
  simpa only [one_mul] using hh

theorem H_turn : KernelMoved (turnEdges 0).edge (turnEdges 0).edge
    (turnEdges 0).sign (turnEdges 0).sign d.H := by
  let s := turnEdges d.g.offset
  let t := turnEdges 0
  have hT : KernelMoved s.edge t.edge s.sign t.sign d.T := by
    intro e f
    change d.T ((turnEdge e).1 + d.g.offset, (turnEdge e).2)
      ((turnEdge f).1 + 0, (turnEdge f).2) = _
    simpa only [s, t, add_zero, turn_sign, Prod.eta] using d.map_turn e f
  have hJ := turn_root d.g.offset (p.J_turn d.form)
  have hJ' := turn_root 0 (p.J_turn d.form')
  have hB := turn_root 0 (p.lift _ d.form').turn
  have hU : KernelMoved t.edge t.edge t.sign t.sign d.U :=
    kernel_sub_move (kernel_sub_move hJ'
      (kernel_mul_move (kernel_transpose_move hT) (kernel_mul_move hJ hT s.sign_sq) s.sign_sq))
      (kernel_mul_move t.grad_move (kernel_transpose_move t.grad_move) (fun _ => one_mul _))
  exact kernel_mul_move hB (kernel_mul_move hU hB t.sign_sq) t.sign_sq

theorem W_turn (x : Lattice) (f : EdgeOf Lattice) :
    d.W (quarterTurn x - unitStep 0 + d.g.offset) (turnEdge f) =
      turnSign f.2 * d.W x f := by
  let s := turnEdges d.g.offset
  let t := turnEdges 0
  let eP := StepSymmetry.quarterEquiv.trans (Equiv.addRight (d.g.offset - unitStep 0))
  have hT : KernelMoved s.edge t.edge s.sign t.sign d.T := by
    intro e f
    change d.T ((turnEdge e).1 + d.g.offset, (turnEdge e).2)
      ((turnEdge f).1 + 0, (turnEdge f).2) = _
    simpa only [s, t, add_zero, turn_sign, Prod.eta] using d.map_turn e f
  have hJ := turn_root d.g.offset (p.J_turn d.form)
  have hB := turn_root 0 (p.lift _ d.form').turn
  have hC : KernelMoved eP s.edge (fun _ => 1) s.sign curlKer := by
    intro Y e
    change curlKer (quarterTurn Y + (d.g.offset - unitStep 0))
      ((turnEdge e).1 + d.g.offset, (turnEdge e).2) = _
    rw [show quarterTurn Y + (d.g.offset - unitStep 0) =
      quarterTurn Y - unitStep 0 + d.g.offset by abel, curl_translate, turn_sign, one_mul]
    exact curl_turn Y e
  have hW : KernelMoved eP t.edge (fun _ => 1) t.sign d.W :=
    kernel_mul_move hC (kernel_mul_move hJ (kernel_mul_move hT hB t.sign_sq)
      s.sign_sq) s.sign_sq
  have hh := hW x f
  change d.W (quarterTurn x + (d.g.offset - unitStep 0))
    ((turnEdge f).1 + 0, (turnEdge f).2) = _ at hh
  simpa only [show quarterTurn x + (d.g.offset - unitStep 0) =
    quarterTurn x - unitStep 0 + d.g.offset by abel,
    t, add_zero, one_mul, turn_sign, Prod.eta] using hh

end StepInput

end SigmaModel.ObsIsometry
