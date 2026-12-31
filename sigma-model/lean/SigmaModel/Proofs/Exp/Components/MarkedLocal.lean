module

public import SigmaModel.Proofs.Exp.Components.AssignedEnergy

/-! The compulsory factors read the buffered output support (L1471, L1501). -/

public section

namespace SigmaModel.ExpComponents.OutputContext

open Bg.Polymer ExpMarginals ExpRegion
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G]
    [AddCommGroup G'] {X : StepOn 𝕜 n G G'} {C : Finset (StepLabel G G')}
    {V W : Config G' n} (h : OutputContext X C V W) (q : Config G n)

local notation "B" => supportUnion X.supp C
local notation "m" => StepOn.patternOf C
local notation "sV" => StepState.mk B m V q
local notation "sW" => StepState.mk B m W q

include h

theorem assigned_eq (A : G' → Option Lattice) : X.assigned sV A = X.assigned sW A := by
  classical
  let clip := decide (hasOutput m)
  let D₁ := X.energyIn B clip q V (X.chosen A q)
  let D₂ := X.energyIn B clip q W (X.chosen A q)
  have sel_eq (r : RowOf G ⊕ G') :
      (if r ∈ X.rows B m then ‖X.affineAt sV (X.coord V q) r‖ ^ 2 / 2 else 0) =
      (if r ∈ X.rows B m then ‖X.affineAt sW (X.coord W q) r‖ ^ 2 / 2 else 0) := by
    rw [h.affineAt_eq q]
  have near (a : Lattice) (ha : X.Near m 5 a) : Core X C a :=
    (h.read q).near_core (by norm_num) ha
  have close (a : Lattice) : Close X.T a a (X.M / 8 : ℝ) :=
    ReadContext.self_close a (by positivity)
  have hf : (∑ e : X.edges B, X.within m 5 (X.T.bondPlace e)
      (D₁.F e - ∑ i, if Sum.inl (i,e.val) ∈ X.rows B m then
        ‖X.affineAt sV (X.coord V q) (Sum.inl (i,e.val))‖ ^ 2 / 2 else 0)) =
      ∑ e : X.edges B, X.within m 5 (X.T.bondPlace e)
      (D₂.F e - ∑ i, if Sum.inl (i,e.val) ∈ X.rows B m then
        ‖X.affineAt sW (X.coord W q) (Sum.inl (i,e.val))‖ ^ 2 / 2 else 0) := by
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : X.Near m 5 (X.T.bondPlace e)
    · have hval : D₁.F e = D₂.F e := h.F_eq q clip A (near _ he) e (close _)
      simp only [StepOn.within,he,ite_true,hval,sel_eq]
    · simp [StepOn.within,he]
  have hb : (∑ Y : B, X.within m 5 (X.g.blockPlace (X.T'.lift Y))
      (D₁.B Y - if Sum.inr Y.val ∈ X.rows B m then
        ‖X.affineAt sV (X.coord V q) (Sum.inr Y.val)‖ ^ 2 / 2 else 0)) =
      ∑ Y : B, X.within m 5 (X.g.blockPlace (X.T'.lift Y))
      (D₂.B Y - if Sum.inr Y.val ∈ X.rows B m then
        ‖X.affineAt sW (X.coord W q) (Sum.inr Y.val)‖ ^ 2 / 2 else 0) := by
    apply Finset.sum_congr rfl
    intro Y _
    by_cases hy : X.Near m 5 (X.g.blockPlace (X.T'.lift Y))
    · have hval : D₁.B Y = D₂.B Y := h.B_eq q clip A (near _ hy) Y (close _)
      simp only [StepOn.within,hy,ite_true,hval,sel_eq]
    · simp [StepOn.within,hy]
  have hc : (∑ f : X.T'.bondsIn B, X.within m 5 (coarsePos X f)
      (D₁.C f + D₁.U f + D₁.Z f + ∑ i, D₁.N (.inl (i,f)))) =
      ∑ f : X.T'.bondsIn B, X.within m 5 (coarsePos X f)
      (D₂.C f + D₂.U f + D₂.Z f + ∑ i, D₂.N (.inl (i,f))) := by
    apply Finset.sum_congr rfl
    intro f _
    by_cases hnear : X.Near m 5 (coarsePos X f)
    · have ha := near _ hnear
      have hn (i : Fin 2) : D₁.N (.inl (i,f)) = D₂.N (.inl (i,f)) :=
        h.N_eq q clip A ha _ ((close _).mono (by linarith [Nat.cast_nonneg (α := ℝ) X.M]))
      have hC : D₁.C f = D₂.C f := h.C_eq q clip A f
      have hU : D₁.U f = D₂.U f := h.U_eq q clip A ha f (close _)
      have hZ : D₁.Z f = D₂.Z f := h.Z_eq q clip A ha f (close _)
      simp only [StepOn.within,hnear,ite_true,hC,hU,hZ,hn]
    · simp [StepOn.within,hnear]
  have hp : (∑ Y : X.T'.plaquettesIn B, X.within m 5 (X.g.plaquettePlace (X.T'.lift Y.val))
      (D₁.N (.inr Y))) =
      ∑ Y : X.T'.plaquettesIn B, X.within m 5 (X.g.plaquettePlace (X.T'.lift Y.val))
      (D₂.N (.inr Y)) := by
    apply Finset.sum_congr rfl
    intro Y _
    by_cases hnear : X.Near m 5 (X.g.plaquettePlace (X.T'.lift Y.val))
    · have ha := near _ hnear
      have hn : D₁.N (.inr Y) = D₂.N (.inr Y) :=
        h.N_eq q clip A ha _ ((close _).mono (by linarith [Nat.cast_nonneg (α := ℝ) X.M]))
      simp only [StepOn.within,hnear,ite_true,hn]
    · simp [StepOn.within,hnear]
  have hs : (∑ r ∈ X.rows B m, X.within m 8 (rowPos X r) (X.rowStat sV r)) =
      ∑ r ∈ X.rows B m, X.within m 8 (rowPos X r) (X.rowStat sW r) := by
    simp only [h.rowStat_eq q]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) hf hb) hc) hp) hs

theorem markTests_eq (act : Finset (EdgeOf G)) (A : G' → Option Lattice) :
    X.markTests sV act A = X.markTests sW act A := by
  classical
  unfold StepOn.markTests
  dsimp only
  apply congrArg₂ (· * ·)
  · congr 1
    apply Finset.prod_congr rfl
    intro Y hY
    simp only [StepOn.profile,Sum.elim_inr,h.agree Y (Finset.mem_filter.mp hY).1]
  · apply Finset.prod_congr rfl
    intro f hf
    rw [h.diff_eq hf]

theorem marked_eq (act : Finset (EdgeOf G)) (A : G' → Option Lattice) :
    X.marked sV act A = X.marked sW act A := by
  classical
  unfold StepOn.marked
  dsimp only
  rw [h.assigned_eq q A,h.markTests_eq q act A]
  apply congrArg₂ (· * ·)
  · congr 1
    apply Finset.prod_congr rfl
    intro x hx
    have hs := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
    rw [h.turn_eq q x hs,h.parent_eq x hs]
  · apply Finset.prod_congr rfl
    intro x hx
    exact congrArg X.cutB (h.turn_eq q x
      (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)

end SigmaModel.ExpComponents.OutputContext

