module

public import SigmaModel.Proofs.Exp.Region.Incoming
public import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry

/-!
# Old polynomial factors for RegionFree (L1467–L1477)

The endpoints occurring in a polynomial are among the path vertices of its
retained graph.
-/

public section

namespace SigmaModel.ExpRegion.ReadContext

open ExpMarginals Bg.Polymer
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G]
  [AddCommGroup G'] {X : StepOn 𝕜 n G G'} {B : Finset G'} {C : Finset (StepLabel G G')}
  {V : Config G' n} {q q' : Config G n} (h : ReadContext X B C V q q')

local notation "S" => supportUnion X.supp C
local notation "U" => readBlocks X C
local notation "m" => StepOn.patternOf C
local notation "sB" => (StepState.mk B m V q)
local notation "sS" => (StepState.mk S m V q')

private theorem path_endpoint (o d : Site 0 0) :
    o + d = o ∨ ∃ e ∈ pathBonds o d, o + d = e.1 ∨ o + d = e.tip := by
  classical
  obtain ⟨a,b⟩ := d
  change ℤ at a b
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      left
      change o + (0 : Site 0 0) = o
      simp
    · right
      by_cases hb' : 0 < b
      · refine ⟨(o + ((0,((b-1 : ℤ) : ZMod 0)) : Site 0 0),1),?_,Or.inr ?_⟩
        · apply Finset.mem_union_right
          apply Finset.mem_image.mpr
          refine ⟨(0,b-1),?_,?_⟩
          · simp only [Finset.mem_product,Finset.mem_insert,Finset.mem_singleton,
              Finset.mem_Ico,coordInt]
            simp [min_eq_left hb'.le,max_eq_right hb'.le]
            omega
          · rfl
        · unfold Bond.tip
          change o + ((0,b) : Site 0 0) =
            o + ((0,((b-1 : ℤ) : ZMod 0)) : Site 0 0) + ((0,1) : Site 0 0)
          rw [add_assoc]
          congr 1
          apply Prod.ext
          · change (0 : ℤ) = 0 + 0
            omega
          · change b = b - 1 + 1
            omega
      · refine ⟨(o + ((0,b) : Site 0 0),1),?_,Or.inl rfl⟩
        apply Finset.mem_union_right
        apply Finset.mem_image.mpr
        refine ⟨(0,b),?_,rfl⟩
        simp only [Finset.mem_product,Finset.mem_insert,Finset.mem_singleton,
          Finset.mem_Ico,coordInt]
        simp [min_eq_right (show b ≤ 0 by omega),max_eq_left (show b ≤ 0 by omega)]
        omega
  · right
    by_cases ha' : 0 < a
    · refine ⟨(o + ((((a-1 : ℤ) : ZMod 0),b) : Site 0 0),0),?_,Or.inr ?_⟩
      · apply Finset.mem_union_left
        apply Finset.mem_image.mpr
        refine ⟨(a-1,b),?_,rfl⟩
        simp only [Finset.mem_product,Finset.mem_insert,Finset.mem_singleton,
          Finset.mem_Ico,coordInt]
        simp [min_eq_left ha'.le,max_eq_right ha'.le]
        omega
      · unfold Bond.tip
        change o + ((a,b) : Site 0 0) =
          o + ((((a-1 : ℤ) : ZMod 0),b) : Site 0 0) + ((1,0) : Site 0 0)
        rw [add_assoc]
        congr 1
        apply Prod.ext
        · change a = a - 1 + 1
          omega
        · change b = b + 0
          omega
    · refine ⟨(o + ((a,b) : Site 0 0),0),?_,Or.inl rfl⟩
      apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      refine ⟨(a,b),?_,rfl⟩
      simp only [Finset.mem_product,Finset.mem_insert,Finset.mem_singleton,
        Finset.mem_Ico,coordInt]
      simp [min_eq_right (show a ≤ 0 by omega),max_eq_left (show a ≤ 0 by omega)]
      omega

include h

theorem polyGeom {k : ℕ} (r : Fin k → Site 0 0 × Site 0 0) {x : G} {P : Finset G'}
    (hP : P ⊆ U) (he : blocksOf X.g X.T X.T' (X.T.sites (X.polyEdges r x)) = P) :
    X.polyEdges r x ⊆ X.edges U := by
  classical
  intro e he'
  have hm (z : G) (hz : z ∈ X.T.sites (X.polyEdges r x)) : z ∈ X.sites U := by
    apply (sites_mem X h.grid h.coarse _ _).mpr
    apply hP
    rw [← he]
    exact Finset.mem_image.mpr ⟨z,hz,rfl⟩
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hm e.1 (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨e,he',rfl⟩)),Finset.mem_univ _⟩,
      hm (X.T.tip e) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,he',rfl⟩))⟩

theorem polyTerm_eq {k : ℕ} (r : Fin k → Site 0 0 × Site 0 0) {x : G}
    (hx : x ∈ X.sites U) (hE : X.polyEdges r x ⊆ X.edges U) :
    polyTermOn X.sym r (toPlane (X.T.lift x)) (X.T.extend q) =
      polyTermOn X.sym r (toPlane (X.T.lift x)) (X.T.extend q') := by
  classical
  let o := toPlane (X.T.lift x)
  have ho : X.T.extend q o = X.T.extend q' o := by
    simp [o,Periods.extend,LocSiteSums.toLattice_toPlane,X.T.proj_lift,h.localQ x hx]
  have hAt (d : Site 0 0) (hd : pathBonds o d ⊆ polyGraphOn X.sym r o) :
      X.T.extend q (o+d) = X.T.extend q' (o+d) := by
    rcases path_endpoint o d with he | ⟨e,he,hed⟩
    · rw [he,ho]
    · have hr := hE (Finset.mem_image.mpr ⟨e,hd he,rfl⟩)
      rcases hed with hed | hed
      · rw [hed]
        exact h.localQ _ (Finset.mem_product.mp (Finset.mem_filter.mp hr).1).1
      · rw [hed]
        unfold Periods.extend
        rw [LocSiteSums.planeTip_proj]
        exact h.localQ _ (Finset.mem_filter.mp hr).2
  have hunit (i : Fin 2) :
      X.T.extend q (o+step 0 0 i) = X.T.extend q' (o+step 0 0 i) ∧
      X.T.extend q (o-step 0 0 i) = X.T.extend q' (o-step 0 0 i) := by
    constructor
    · apply hAt
      intro e he
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨i,Finset.mem_univ _,Finset.mem_union_left _ he⟩)
    · rw [sub_eq_add_neg]
      apply hAt
      intro e he
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨i,Finset.mem_univ _,Finset.mem_union_right _ he⟩)
  unfold polyTermOn
  change (∑ g ∈ X.sym, _) / _ - _ = _
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro g hg
    apply Finset.prod_congr rfl
    intro i _
    have hp : pathBonds o (sqMap g (r i).1) ∪ pathBonds o (sqMap g (r i).2) ⊆
        polyGraphOn X.sym r o := fun e he => Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨g,hg,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,he⟩⟩)
    have h₁ := hAt _ (fun e he => hp (Finset.mem_union_left _ he))
    have h₂ := hAt _ (fun e he => hp (Finset.mem_union_right _ he))
    change inner ℝ (tangAt (X.T.extend q) o (o + sqMap g (r i).1))
      (tangAt (X.T.extend q) o (o + sqMap g (r i).2)) =
        inner ℝ (tangAt (X.T.extend q') o (o + sqMap g (r i).1))
          (tangAt (X.T.extend q') o (o + sqMap g (r i).2))
    simp only [tangAt,ho,h₁,h₂]
  · split
    · congr 1
      unfold unitSquare
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      change ‖tangAt (X.T.extend q) o (o+step 0 0 i)‖ ^ 2 +
        ‖tangAt (X.T.extend q) o (o-step 0 0 i)‖ ^ 2 =
        ‖tangAt (X.T.extend q') o (o+step 0 0 i)‖ ^ 2 +
        ‖tangAt (X.T.extend q') o (o-step 0 0 i)‖ ^ 2
      simp only [tangAt,ho,(hunit i).1,(hunit i).2]
    · rfl

theorem polyExp_eq {o : G'} {P : Finset G'} {r : Fin 3} {j : Fin 2}
    (hl : StepLabel.term (.poly j) o P r ∈ C) :
    X.polyExp sB (j+1) o P = X.polyExp sS (j+1) o P := by
  classical
  have hP : P ⊆ U := fun Y hY => h.place_read hl (by simp [StepOn.place,hY])
  have ho : o ∈ U := h.place_read hl (by simp [StepOn.place])
  unfold StepOn.polyExp
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro k hk
  apply congrArg (_ * ·)
  apply Finset.sum_congr rfl
  intro x hx
  have hx' := sites_mono X (Finset.singleton_subset_iff.mpr ho) hx
  apply tsum_congr
  intro r
  split
  · rename_i hr
    have hE := h.polyGeom r hP hr
    rw [h.graphMask_eq hE,h.polyTerm_eq r hx' hE]
  · rfl

end SigmaModel.ExpRegion.ReadContext


