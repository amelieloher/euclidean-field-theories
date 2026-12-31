module

public import SigmaModel.Proofs.Exp.Components.OutputData

/-! Locality of the optional output factors, including retained tail paths (L1471, L1501). -/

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

theorem att_eq (P : Finset G') : X.att sV P = X.att sW P := by
  classical
  unfold StepOn.att
  apply Finset.prod_congr rfl
  intro x hx
  rw [h.turn_eq q x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1]

private theorem walkT_eq (R : Finset G') : X.walkT sV R = X.walkT sW R := by
  funext x
  exact h.parent_eq x (Finset.mem_filter.mp (Finset.mem_inter.mp x.property).1).1

private theorem walkCoord_eq (R : Finset G') :
    (fun x : X.freeIn sV R => X.coord V q x) = fun x : X.freeIn sV R => X.coord W q x := by
  funext x
  exact h.coord_eq q x (Finset.mem_filter.mp (Finset.mem_inter.mp x.property).1).1

theorem matAt_eq (R : Finset G') (j : ℕ) (x : X.freeIn sV R) :
    X.matAt sV R j x = X.matAt sW R j x := by
  unfold StepOn.matAt
  dsimp only
  rw [h.walkT_eq q R,h.walkCoord_eq q R,funext (h.mu_eq q)]
  rfl

theorem resAt_eq (R : Finset G') (x : X.freeIn sV R) :
    X.resAt sV R x = X.resAt sW R x := by
  have hξ (y : X.freeIn sV R) := congrFun (h.walkCoord_eq q R) y
  unfold StepOn.resAt
  dsimp only
  simp only [h.walkT_eq q R,hξ,h.mu_eq q]
  rfl

theorem matExp_eq (j : Fin 3) (o : G') (P : Finset G') :
    X.matExp sV j o P = X.matExp sW j o P := by
  simp only [StepOn.matExp,StepOn.walkSum,h.matAt_eq q]
  rfl

theorem resExp_eq (o : G') (P : Finset G') :
    X.resExp sV o P = X.resExp sW o P := by
  simp only [StepOn.resExp,StepOn.walkSum,h.resAt_eq q]
  rfl

private theorem tailOutSummand_eq (P : Finset G') (hP : P ⊆ B)
    (e : EdgeOf G') (f : EdgeOf Lattice × EdgeOf Lattice) :
    X.tailOutSummand sV P e f = X.tailOutSummand sW P e f := by
  classical
  unfold StepOn.tailOutSummand
  dsimp only
  split
  next he =>
    have hread (z : Lattice) (hz : z ∈ bondPathSites (X.T'.lift e.1,e.2) f.1 ∪
        bondPathSites (X.T'.lift e.1,e.2) f.2) : V (X.T'.proj z) = W (X.T'.proj z) := by
      apply h.agree
      apply hP
      rw [← he.1]
      exact Finset.mem_image.mpr ⟨z,hz,rfl⟩
    have hbase (g : EdgeOf Lattice) : g.1 ∈ bondPathSites (X.T'.lift e.1,e.2) g := by
      unfold bondPathSites
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (by simp [pathSites,Finset.mem_Icc])))
    have htip (g : EdgeOf Lattice) :
        g.1 + unitStep g.2 ∈ bondPathSites (X.T'.lift e.1,e.2) g := by
      unfold bondPathSites
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (by simp [pathSites,Finset.mem_Icc])))
    have hd (g : EdgeOf Lattice)
        (hg : bondPathSites (X.T'.lift e.1,e.2) g ⊆
          bondPathSites (X.T'.lift e.1,e.2) f.1 ∪ bondPathSites (X.T'.lift e.1,e.2) f.2) :
        X.T'.diff V (X.T'.projEdge g) = X.T'.diff W (X.T'.projEdge g) := by
      have ht : X.T'.tip (X.T'.projEdge g) = X.T'.proj (g.1 + unitStep g.2) := by
        simp [Periods.tip,Periods.projEdge,Periods.step]
      unfold Periods.diff
      rw [ht,hread _ (hg (htip g))]
      exact congrArg (fun p : Sph n => (W (X.T'.proj (g.1 + unitStep g.2)) : Amb n) - p)
        (hread _ (hg (hbase g)))
    rw [hd f.1 Finset.subset_union_left,hd f.2 Finset.subset_union_right]
  next => rfl

theorem tailOut_eq {o : G'} {P : Finset G'} {r : Fin 3}
    (hl : StepLabel.term .tail o P r ∈ C) : X.tailOut sV o P = X.tailOut sW o P := by
  classical
  have ha := core_of_place X hl (o := o) (by simp [StepOn.place])
  have hP : P ⊆ B := fun Y hY => (h.read q).read_subset
    ((h.read q).place_read hl (by simp [StepOn.place,hY]))
  unfold StepOn.tailOut
  apply Finset.sum_congr rfl
  intro e he
  by_cases hz : coarseEndWeight X.T' e o = 0
  · simp [hz]
  · have he' := (h.read q).coarse_end_close hz
    rw [h.mask_eq ha (he'.mono (by linarith [Nat.cast_nonneg (α := ℝ) X.M])),
      tsum_congr (h.tailOutSummand_eq q P hP e)]

theorem expo_eq {k : TermKind} {o : G'} {P : Finset G'} {r : Fin 3}
    (hl : StepLabel.term k o P r ∈ C) : X.expo sV k o P = X.expo sW k o P := by
  classical
  cases k with
  | loc => simp only [StepOn.expo,h.locExp_eq q]
  | mat j => simp only [StepOn.expo,h.matExp_eq q]
  | res => simp only [StepOn.expo,h.resExp_eq q]
  | tail => simp only [StepOn.expo,h.tailOut_eq q hl]; rfl
  | poly => rfl
  | smooth => rfl

theorem factor_eq {l : StepLabel G G'} (hl : l ∈ C) : X.factor sV l = X.factor sW l := by
  classical
  cases l with
  | fineMark | blockMark | outMark => rfl
  | old => simp only [StepOn.factor,h.att_eq q]
  | prof a =>
    cases a with
    | inl e => simp only [StepOn.factor,h.att_eq q,StepOn.profile,Sum.elim_inl]
    | inr Y =>
      have hy : Y ∈ B := (h.read q).read_subset ((h.read q).place_read hl
        (by simp [StepOn.place]))
      simp only [StepOn.factor,h.att_eq q,StepOn.profile,Sum.elim_inr,h.agree Y hy]
  | chart o =>
    simp only [StepOn.factor]
    congr 2
    apply Finset.prod_congr rfl
    intro x hx
    rw [h.turn_eq q x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1]
  | term k o P r => simp only [StepOn.factor,h.att_eq q,h.expo_eq q hl]

end SigmaModel.ExpComponents.OutputContext

