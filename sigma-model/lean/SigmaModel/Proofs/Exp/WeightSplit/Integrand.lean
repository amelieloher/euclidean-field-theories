module

public import SigmaModel.Proofs.Exp.WeightSplit.Assigned
public import SigmaModel.Proofs.Exp.WeightSplit.LocalFactors
public import SigmaModel.Proofs.Exp.WeightSplit.Normalization
public import SigmaModel.Proofs.Exp.WeightSplit.Walks

/-!
# Pointwise integrand separation for WeightSplit (L1485–L1487, L1505)

The compulsory and optional factors of two tested disjoint selections
multiply in their common region.
-/

public section

namespace SigmaModel.ExpWeightSplit

open Classical Bg.Polymer ExpMarginals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

variable {X} {C D : Finset (StepLabel G G')} {V : Config G' n}
  {A AC AD : G' → Option Lattice}

local notation "B" => supportUnion X.supp C ∪ supportUnion X.supp D
local notation "m" => StepOn.patternOf C
local notation "m'" => StepOn.patternOf D
local notation "mU" => StepOn.patternOf (C ∪ D)
local notation "sU" => StepState.mk B mU
local notation "sC" => StepState.mk B m
local notation "sD" => StepState.mk B m'

private theorem placement_read (h : LocalData X C D (readBlocks X C))
    {l : StepLabel G G'} (hl : l ∈ C) :
    X.place l ⊆ readBlocks X C := by
  intro Y hY
  apply block_read X h.grid h.coarse (core_place X hl hY)
  exact ⟨0,map_zero _,by simp [euclNorm]⟩

private theorem expo_same (h : AssignedContext X C D V A AC)
    (q : Config G n) {κ : TermKind} {o : G'} {P : Finset G'} {r : Fin 3}
    (hl : StepLabel.term κ o P r ∈ C) :
    X.expo (sU V q) κ o P = X.expo (sC V q) κ o P := by
  have hp : P ⊆ readBlocks X C := fun x hx =>
    placement_read h.localData hl (by
      change x ∈ insert o P
      exact Finset.mem_insert_of_mem hx)
  cases κ with
  | loc =>
    by_cases he : P = ∅
    · subst P
      simp only [StepOn.expo, loc_union_eq h.localData hl V q]
    · simp [StepOn.expo, he]
  | mat j =>
    simp only [StepOn.expo, mat_union_eq h.localData V q hp j o]
  | res =>
    simp only [StepOn.expo, res_union_eq h.localData V q hp o]
  | tail =>
    simp only [StepOn.expo, tail_union_eq X h.localData.grid h.localData.coarse
      h.localData.scale h.radius h.threshold h.maskRange h.output hl B q]
    rfl
  | poly j =>
    simp only [StepOn.expo,
      poly_union_eq X h.localData.grid h.localData.coarse h.localData.scale
        h.localData.disj hl B V q]
  | smooth =>
    exact smooth_union_eq X h.localData.grid h.localData.coarse h.localData.scale
      h.localData.disj hl B V q

private theorem factor_same (h : AssignedContext X C D V A AC)
    (q : Config G n) {l : StepLabel G G'} (hl : l ∈ C) :
    X.factor (sU V q) l = X.factor (sC V q) l := by
  cases l with
  | fineMark | blockMark | outMark => rfl
  | old P J =>
    exact old_union_eq X h.localData.grid h.localData.coarse h.localData.scale
      h.localData.disj hl B V q
  | prof a =>
    exact prof_union_eq X h.localData.grid h.localData.coarse h.localData.scale
      h.localData.disj hl B V q
  | chart o =>
    exact chart_union_eq X h.localData.grid h.localData.coarse h.localData.scale
      h.localData.disj hl B V q
  | term κ o P r =>
    simp only [StepOn.factor,
      att_union_eq X h.localData.grid h.localData.coarse h.localData.scale
        h.localData.disj hl B V q, expo_same h q hl]

theorem integrand_split (h : AssignedContext X C D V A AC)
    (h' : AssignedContext X D C V A AD) (q : Config G n) :
    X.integrand B (C ∪ D) V A q =
      X.integrand B C V AC q * X.integrand B D V AD q := by
  have hAD : ∀ Y ∈ B, X.Near m' 14 (X.g.blockPlace (X.T'.lift Y)) → A Y = AD Y := by
    intro Y hY hn
    apply h'.choices Y _ hn
    simpa only [Finset.union_comm (supportUnion X.supp D) (supportUnion X.supp C)] using hY
  have hmarked := marked_split h.localData h'.localData V q h.output h'.output
    A AC AD h.choices hAD (assigned_split h h' q)
  have hprod : (∏ l ∈ C ∪ D, X.factor (sU V q) l) =
      (∏ l ∈ C, X.factor (sC V q) l) * ∏ l ∈ D, X.factor (sD V q) l := by
    rw [Finset.prod_union (labels_disjoint X h.localData.disj)]
    congr 1
    · exact Finset.prod_congr rfl fun l hl => factor_same h q hl
    · apply Finset.prod_congr rfl
      intro l hl
      have he := factor_same h' q hl
      simpa only [Finset.union_comm D C,
        Finset.union_comm (supportUnion X.supp D) (supportUnion X.supp C)] using he
  unfold StepOn.integrand
  dsimp only
  change ((X.marked (sU V q) (activeBonds X B (C ∪ D)) A : ℝ) : 𝕜) *
      (∏ l ∈ C ∪ D, X.factor (sU V q) l) =
    (((X.marked (sC V q) (activeBonds X B C) AC : ℝ) : 𝕜) *
      ∏ l ∈ C, X.factor (sC V q) l) *
    (((X.marked (sD V q) (activeBonds X B D) AD : ℝ) : 𝕜) *
      ∏ l ∈ D, X.factor (sD V q) l)
  rw [hmarked, hprod]
  push_cast
  ring

end SigmaModel.ExpWeightSplit
