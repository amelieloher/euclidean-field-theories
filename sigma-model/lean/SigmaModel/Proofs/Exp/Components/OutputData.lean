module

public import SigmaModel.Proofs.Exp.Components.MaskLocal

/-! The output dependence of the affine field and the finite energy data (L1471, L1501). -/

public section

namespace SigmaModel.ExpComponents.OutputContext

open Bg.Polymer ExpMarginals ExpRegion Classical
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G]
    [AddCommGroup G'] {X : StepOn 𝕜 n G G'} {C : Finset (StepLabel G G')}
    {V W : Config G' n} (h : OutputContext X C V W) (q : Config G n)

local notation "B" => supportUnion X.supp C
local notation "m" => StepOn.patternOf C
local notation "sV" => StepState.mk B m V q
local notation "sW" => StepState.mk B m W q

include h

theorem turn_eq (x : G) (hx : x ∈ X.sites B) :
    X.turnSq V q x = X.turnSq W q x := by
  simp only [StepOn.turnSq,h.parent_eq x hx]

theorem coord_eq (x : G) (hx : x ∈ X.sites B) :
    X.coord V q x = X.coord W q x := by
  simp only [StepOn.coord,h.parent_eq x hx]

theorem energy_update (clip : Bool) (a : G' → Amb n) :
    X.energyIn B clip q V a =
      { X.energyIn B clip q W a with mask' := fun f : X.T'.bondsIn B =>
          (if clip = true then X.T'.mask X.S.rStar X.u' V f else 1) } := by
  have hg : (fun f : X.T'.bondsIn B => X.T'.diff V f) =
      fun f : X.T'.bondsIn B => X.T'.diff W f := funext fun f => h.diff_eq f.property
  have ho : (fun Y : B => (V Y : Amb n) - a Y) =
      fun Y : B => (W Y : Amb n) - a Y := funext fun Y => by rw [h.agree _ Y.property]
  unfold StepOn.energyIn
  rw [hg,ho]

theorem quad_eq : X.quad B q V = X.quad B q W := by
  unfold StepOn.quad
  rw [h.energy_update q false]
  rfl

theorem phys_eq (r : RowOf G ⊕ G') : X.phys B q V r = X.phys B q W r := by
  classical
  cases r with
  | inl r =>
    by_cases hr : r.2 ∈ X.edges B
    · simp only [StepOn.phys,dite_eq_left hr,h.quad_eq q]
    · simp [StepOn.phys,hr]
  | inr Y =>
    by_cases hY : Y ∈ B
    · simp only [StepOn.phys,dite_eq_left hY,h.quad_eq q]
    · simp [StepOn.phys,hY]

theorem affine_eq (r : RowOf G ⊕ G') : X.affine sV r = X.affine sW r := by
  unfold StepOn.affine
  dsimp only
  rw [IntegralBase.phys_parent_congr X h.scales.grid h.coarse B W V h.agree r]
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  have hx' := (Finset.mem_filter.mp hx).1
  rw [h.turn_eq q x hx',h.coord_eq q x hx']

theorem mu_eq (x : G) : X.mu sV x = X.mu sW x := by
  classical
  have hp : (fun y : X.free B m => X.parent V y) =
      fun y : X.free B m => X.parent W y :=
    funext fun y => h.parent_eq y (Finset.mem_filter.mp y.property).1
  have ha := funext (h.affine_eq q)
  dsimp only [StepOn.mu]
  rw [hp,ha]

theorem affineAt_eq (r : RowOf G ⊕ G') :
    X.affineAt sV (X.coord V q) r = X.affineAt sW (X.coord W q) r := by
  unfold StepOn.affineAt
  rw [h.affine_eq q]
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  rw [h.coord_eq q x (Finset.mem_filter.mp hx).1]

theorem resid_eq (r : RowOf G ⊕ G') : X.resid sV r = X.resid sW r := by
  simp only [StepOn.resid,StepOn.affineAt,h.affine_eq q,funext (h.mu_eq q)]

theorem rowStat_eq (r : RowOf G ⊕ G') : X.rowStat sV r = X.rowStat sW r := by
  simp only [StepOn.rowStat,h.resid_eq q]

theorem locExp_eq (o : G') : X.locExp sV o = X.locExp sW o := by
  have hrow (r : RowOf G ⊕ G') : X.rowFar sV r = X.rowFar sW r := by
    simp only [StepOn.rowFar,StepOn.rowRest,h.phys_eq q,h.affineAt_eq q,h.rowStat_eq q]
  unfold StepOn.locExp
  simp only [hrow,StepOn.bondFar,StepOn.plaquetteFar,h.quad_eq q]
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  rw [h.parent_eq x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1]

end SigmaModel.ExpComponents.OutputContext


