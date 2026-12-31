module

public import SigmaModel.Proofs.Exp.Region.Read

/-!
# Old smooth factors for RegionFree (L1467, L1471, L1501–L1505)

The raw blocks contain the graph and support of each retained incoming term.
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

include h

theorem graphMask_eq {E : Finset (EdgeOf G)} (hE : E ⊆ X.edges U) :
    X.graphMask sB E = X.graphMask sS E := by
  classical
  unfold StepOn.graphMask
  split
  · apply Finset.prod_congr rfl
    intro e he
    rw [h.diff_eq (hE he)]
  · have he : X.T.Short X.u E q ↔ X.T.Short X.u E q' := by
      unfold Periods.Short
      exact forall_congr' fun e => imp_congr_right fun he => by rw [h.diff_eq (hE he)]
    simp only [he]

theorem smoothExp_eq {o : G'} {P : Finset G'} {r : Fin 3} {δ : ℝ} {k : ℕ}
    (hl : StepLabel.term .smooth o P r ∈ C) (hF : X.F.IsRegular X.T k X.M X.u 32 δ) :
    X.smoothExp sB o P = X.smoothExp sS o P := by
  classical
  have hP : P ⊆ U := fun Y hY => h.place_read hl (by simp [StepOn.place,hY])
  unfold StepOn.smoothExp
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro Q hQ
  apply Finset.sum_congr rfl
  intro E hE
  have he := (Finset.mem_powerset.mp hE).trans (edges_mono X hP)
  have heq : X.F x Q E q = X.F x Q E q' := by
    apply hF.isLocal
    intro z hz
    apply h.localQ
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨e,he',rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_product.mp (Finset.mem_filter.mp (he he')).1).1
    · obtain ⟨e,he',rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_filter.mp (he he')).2
  rw [h.graphMask_eq he,heq]

end SigmaModel.ExpRegion.ReadContext
