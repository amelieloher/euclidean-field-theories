module

public import SigmaModel.Proofs.Exp.Region.Compulsory
public import SigmaModel.Proofs.Exp.Region.Walks

/-!
# The compulsory factor for RegionFree (L1437–L1444, L1501–L1505)

The mark tests, the fixed normalizations, the changed window diagonals and
the compulsory cutoffs use the common read set.
-/

public section

namespace SigmaModel.ExpRegion.ReadContext

open ExpMarginals Bg.Polymer Classical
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

theorem active_same :
    (X.edges B).filter (fun e => StepLabel.fineMark e true ∈ C) =
      (X.edges S).filter (fun e => StepLabel.fineMark e true ∈ C) := by
  classical
  apply Finset.Subset.antisymm
  · intro e he
    have hc := (Finset.mem_filter.mp he).2
    have h₁ : e.1 ∈ X.sites U := h.site_read hc (by simp [StepOn.place])
    have h₂ : X.T.tip e ∈ X.sites U := h.site_read hc (by simp [StepOn.place])
    have hE : e ∈ X.edges U := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨h₁,Finset.mem_univ _⟩,h₂⟩
    exact Finset.mem_filter.mpr ⟨edges_mono X h.read_subset hE,hc⟩
  · exact Finset.filter_subset_filter _ (edges_mono X h.region)

private theorem output_mark_read (f : EdgeOf G') (hm : Sum.inr (Sum.inr f) ∈ m) :
    f ∈ X.T'.bondsIn U := by
  classical
  obtain ⟨l,hl,hm⟩ := Finset.mem_biUnion.mp hm
  have he : l = StepLabel.outMark f := by
    cases l <;> simp_all [StepLabel.marks]
  subst l
  have h₁ : f.1 ∈ U := h.place_read hl (by simp [StepOn.place])
  have h₂ : X.T'.tip f ∈ U := h.place_read hl (by simp [StepOn.place])
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h₁,Finset.mem_univ _⟩,h₂⟩

private theorem output_tests_eq :
    (∏ f ∈ X.T'.bondsIn B, if Sum.inr (Sum.inr f) ∈ m ∧
        ‖X.T'.diff V f‖ ≤ X.u' then (0 : ℝ) else 1) =
      ∏ f ∈ X.T'.bondsIn S, if Sum.inr (Sum.inr f) ∈ m ∧
        ‖X.T'.diff V f‖ ≤ X.u' then (0 : ℝ) else 1 := by
  classical
  symm
  apply Finset.prod_subset (coarse_edges_mono X h.region)
  intro f hf hfs
  have hn : Sum.inr (Sum.inr f) ∉ m :=
    fun hm => hfs (coarse_edges_mono X h.read_subset (h.output_mark_read f hm))
  simp [hn]

theorem mean_block_eq {Y : G'} (hY : Y ∈ U) :
    X.g.mean (fun k => (q (X.T.siteOf X.g X.T' Y k) : Amb n)) =
      X.g.mean (fun k => (q' (X.T.siteOf X.g X.T' Y k) : Amb n)) := by
  unfold StepGrid.mean
  apply Finset.sum_congr rfl
  intro k hk
  have he := h.localQ (X.T.siteOf X.g X.T' Y k)
    (Finset.mem_biUnion.mpr ⟨Y,hY,Finset.mem_image.mpr ⟨k,hk,rfl⟩⟩)
  simp only [he]

theorem choiceWeight_eq (A : G' → Option Lattice) {Y : G'} (hY : Y ∈ U) :
    X.choiceWeight A q Y = X.choiceWeight A q' Y := by
  unfold StepOn.choiceWeight
  dsimp only
  rw [h.mean_block_eq hY]

theorem markTests_eq (act : Finset (EdgeOf G)) (A : G' → Option Lattice)
    (hA : ∀ Y k, A Y = some k → k ∈ X.g.block) :
    X.markTests sB act A = X.markTests sS act A := by
  classical
  have heq :
      (X.edges B).filter (fun e => X.Near m 14 (X.T.bondPlace e)) =
        (X.edges S).filter (fun e => X.Near m 14 (X.T.bondPlace e)) := by
    ext e
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨_,hn⟩ => ⟨edges_mono X h.read_subset
        (h.near_edge (by norm_num) hn),hn⟩,
      fun ⟨he,hn⟩ => ⟨edges_mono X h.region he,hn⟩⟩
  have hd : X.drawn B m = X.drawn S m :=
    drawn_eq X h.grid h.coarse h.scale h.region
  unfold StepOn.markTests
  dsimp only
  apply congrArg₂ (· * ·)
  · apply congrArg₂ (· * ·)
    · apply Finset.prod_congr heq
      intro e he
      have hread := h.near_edge (by norm_num) (Finset.mem_filter.mp he).2
      simp only [StepOn.profile,Sum.elim_inl,h.diff_eq hread]
    · change (∏ Y ∈ X.drawn B m, _) = ∏ Y ∈ X.drawn S m, _
      apply Finset.prod_congr hd
      intro Y hY
      have hy := h.near_Y (by norm_num) (Finset.mem_filter.mp hY).2
      simp only [StepOn.profile,Sum.elim_inr,h.chosen_eq A hy (hA Y),h.choiceWeight_eq A hy]
  · exact h.output_tests_eq

private theorem nu_sum_eq :
    (∑ x ∈ X.free B m, X.within m 4 (X.T.sitePlace x)
      (X.nu B m x - X.nuFree n (X.T.lift x))) =
      ∑ x ∈ X.free S m, X.within m 4 (X.T.sitePlace x)
        (X.nu S m x - X.nuFree n (X.T.lift x)) := by
  classical
  calc
    _ = ∑ x ∈ X.free S m, X.within m 4 (X.T.sitePlace x)
        (X.nu B m x - X.nuFree n (X.T.lift x)) := by
      symm
      apply Finset.sum_subset (free_mono X h.region m)
      intro x hx hxs
      have hn : ¬ X.Near m 4 (X.T.sitePlace x) := fun hn =>
        hxs ((h.free_iff (h.near_x (by norm_num) hn)).mp hx)
      simp [StepOn.within,hn]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hn : X.Near m 4 (X.T.sitePlace x)
      · rw [h.nu_same (h.near_x (by norm_num) hn)]
      · simp [StepOn.within,hn]

private theorem first_cutoffs_eq :
    (∏ x ∈ (X.free B m).filter (fun x => X.Near m 14 (X.T.sitePlace x)),
      X.cutA (X.turnSq V q x) * (inner ℝ (X.parent V x : Amb n) (q x))⁻¹) =
    ∏ x ∈ (X.free S m).filter (fun x => X.Near m 14 (X.T.sitePlace x)),
      X.cutA (X.turnSq V q' x) * (inner ℝ (X.parent V x : Amb n) (q' x))⁻¹ := by
  classical
  have hp (x : G) (hx : X.Near m 14 (X.T.sitePlace x)) := h.near_x (by norm_num) hx
  apply Finset.prod_congr (h.free_filter_eq hp)
  intro x hx
  have hr := hp x (Finset.mem_filter.mp hx).2
  rw [h.turn_eq hr,h.localQ _ hr]

private theorem second_cutoffs_eq :
    (∏ x ∈ (X.free B m).filter (fun x => X.Near m 20 (X.T.sitePlace x)),
      X.cutB (X.turnSq V q x)) =
    ∏ x ∈ (X.free S m).filter (fun x => X.Near m 20 (X.T.sitePlace x)),
      X.cutB (X.turnSq V q' x) := by
  classical
  have hp (x : G) (hx : X.Near m 20 (X.T.sitePlace x)) := h.near_x (by norm_num) hx
  apply Finset.prod_congr (h.free_filter_eq hp)
  intro x hx
  rw [h.turn_eq (hp x (Finset.mem_filter.mp hx).2)]

theorem marked_eq (act : Finset (EdgeOf G)) (A : G' → Option Lattice)
    (hA : ∀ Y k, A Y = some k → k ∈ X.g.block)
    (hu : 0 < X.u) (hR : 0 < X.S.rStar)
    (hradius : X.S.rStar * Real.log (2 / X.u) ≤ X.M / 8) :
    X.marked sB act A = X.marked sS act A := by
  unfold StepOn.marked
  dsimp only
  rw [h.fixed_same,h.assigned_eq A hA hu hR hradius,h.nu_sum_eq,
    h.markTests_eq act A hA,h.first_cutoffs_eq,h.second_cutoffs_eq]

end SigmaModel.ExpRegion.ReadContext


