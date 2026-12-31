module

public import SigmaModel.Proofs.Exp.WeightSplit.ReadGeometry

/-!
# Auxiliary draws for WeightSplit (L1485, L1505)

The draw choices of a component are precisely the restrictions of the
draw choices for the joined pattern.
-/

public section

namespace SigmaModel.ExpWeightSplit

open Classical Bg.Polymer ExpMarginals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

/-- Restrict choices to the first part of a partition. -/
@[expose] noncomputable def drawRead {E S T : Finset G'} (he : E = S ∪ T)
    (σ : E → Option X.g.block) : S → Option X.g.block :=
  fun Y => σ ⟨Y.val, he.symm ▸ Finset.mem_union_left T Y.property⟩

theorem choice_mem (B : Finset G') (m : Finset (Mark G G'))
    (σ : X.drawn B m → Option X.g.block) (Y : G') (k : Lattice)
    (h : X.choice B m σ Y = some k) : k ∈ X.g.block := by
  unfold StepOn.choice at h
  split at h
  · rename_i hY
    cases hs : σ ⟨Y,hY⟩ with
    | none => simp [hs] at h
    | some a =>
      simp only [hs,Option.map_some,Option.some.injEq] at h
      exact h ▸ a.property
  · simp at h

theorem choice_restrict (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 100 * (X.g.side : ℝ) ≤ X.M) {C D : Finset (StepLabel G G')}
    {B : Finset G'} {m : Finset (Mark G G')}
    (he : X.drawn B m = X.drawn (supportUnion X.supp C) (StepOn.patternOf C) ∪
      X.drawn (supportUnion X.supp D) (StepOn.patternOf D))
    (σ : X.drawn B m → Option X.g.block)
    {Y : G'} (hnear : X.Near (StepOn.patternOf C) 14 (X.g.blockPlace (X.T'.lift Y))) :
    X.choice B m σ Y =
      X.choice (supportUnion X.supp C) (StepOn.patternOf C) (drawRead X he σ) Y := by
  have hClose : Close X.T (X.g.blockPlace (X.T'.lift Y)) (X.g.blockPlace (X.T'.lift Y)) X.M :=
    ⟨0,map_zero _,by simp [euclNorm]⟩
  have hY := mem_support_of_near X hg hc hM (t := 14) (by norm_num) hnear hClose
  have hd : Y ∈ X.drawn (supportUnion X.supp C) (StepOn.patternOf C) :=
    Finset.mem_filter.mpr ⟨hY,hnear⟩
  have hd' : Y ∈ X.drawn B m := he.symm ▸ Finset.mem_union_left _ hd
  simp [StepOn.choice, hd, hd', drawRead]

end SigmaModel.ExpWeightSplit
