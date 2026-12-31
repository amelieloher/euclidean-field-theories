module

public import SigmaModel.Proofs.Exp.TorusWeights.MarkedState

/-! The compulsory fine, block and output tests on the common lift (paper L1501–L1505, L2112). -/

public section

open scoped Matrix Classical

namespace SigmaModel.TorusWeightsProof

open Bg.Polymer

noncomputable local instance decEqMarkedTests : DecidableEq Lattice :=
  fun a b => Classical.propDecidable (a = b)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']
variable {X : StepOn 𝕜 n G G'} {Y : StepOn 𝕜 n Lattice Lattice}
    {C : Finset (StepLabel Lattice Lattice)} {w₀ w : ℝ}
    {V : Config G' n} {q : Config Lattice n} {q' : Config G n}
    {A₀ : Lattice → Option Lattice} {A : G' → Option Lattice}
    (h : MatchedState (X := X) (Y := Y) (C := C) (w₀ := w₀) (w := w) V q q' A₀ A)

local notation "f" => projLabel X.T X.T'
local notation "P" => supportUnion Y.supp C
local notation "P'" => supportUnion X.supp (C.image f)
local notation "m" => StepOn.patternOf C
local notation "m'" => StepOn.patternOf (C.image f)
local notation "V₀" V => (fun o => V (X.T'.proj o))
local notation "s" => StepState.mk P m (V₀ V) q
local notation "s'" => StepState.mk P' m' V q'
local notation "act" => Finset.filter (fun e => StepLabel.fineMark e true ∈ C) (Y.edges P)
local notation "act'" => Finset.filter (fun e => StepLabel.fineMark e true ∈ C.image f) (X.edges P')

include h

theorem MatchedState.fine_profile_eq {e : EdgeOf Lattice} (he : e ∈ Y.edges P) :
    X.profile q' V (X.chosen A q') (.inl (X.T.projEdge e)) =
      Y.profile q (V₀ V) (Y.chosen A₀ q) (.inl e) := by
  have hu : Y.u = X.u := congrArg StepData.u h.region.folded.data
  simp only [StepOn.profile, Sum.elim_inl, hu, h.region.diff_eq h.spin.toSpinAgreement he]

theorem MatchedState.block_profile_eq {o : Lattice} (ho : o ∈ P) :
    X.profile q' V (X.chosen A q') (.inr (X.T'.proj o)) =
      Y.profile q (V₀ V) (Y.chosen A₀ q) (.inr o) := by
  have hu : Y.u = X.u := congrArg StepData.u h.region.folded.data
  have hw : Y.W = X.W := congrArg StepData.W h.region.folded.data
  have hc := h.region.chosen_eq h.spin.toSpinAgreement ho (h.choice o ho) (h.offset o)
  simp only [StepOn.profile, Sum.elim_inr, hu, hw, hc]

theorem MatchedState.choiceWeight_eq {o : Lattice} (ho : o ∈ P) :
    X.choiceWeight A q' (X.T'.proj o) = Y.choiceWeight A₀ q o := by
  unfold StepOn.choiceWeight
  rw [h.choice o ho, h.region.mean_eq h.spin.toSpinAgreement ho, h.region.geometry.grid_eq]

theorem MatchedState.active_mem_iff {e : EdgeOf Lattice} (he : e ∈ Y.edges P) :
    X.T.projEdge e ∈ act' ↔ e ∈ act := by
  have hbase := he
  simp only [StepOn.edges, Periods.bondsIn, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, and_true] at hbase
  have he' : X.T.projEdge e ∈ X.edges P' :=
    h.region.edges_image ▸ Finset.mem_image_of_mem _ he
  simp only [Finset.mem_filter, he, he', true_and, h.region.active_iff hbase.1]

/-- The product of compulsory tests transports term by term. -/
theorem MatchedState.markTests_eq : X.markTests s' act' A = Y.markTests s act A₀ := by
  classical
  unfold StepOn.markTests
  dsimp only
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · simp only [Finset.prod_filter]
    rw [← Finset.prod_attach (X.edges P'), ← Finset.prod_attach (Y.edges P)]
    symm
    apply Fintype.prod_equiv h.region.edgesEquiv
    intro e
    have he := e.property
    have hb := he
    simp only [StepOn.edges, Periods.bondsIn, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, and_true] at hb
    have ht : X.Near m' 14 (X.T.bondPlace (h.region.edgesEquiv e)) ↔
        Y.Near m 14 (Y.T.bondPlace e.val) :=
      h.region.near_bond hb.1 (by norm_num)
    by_cases hn : Y.Near m 14 (Y.T.bondPlace e.val)
    · rw [ite_eq_left hn, ite_eq_left (ht.mpr hn)]
      have hm : Sum.inl (h.region.edgesEquiv e).val ∈ m' ↔ Sum.inl e.val ∈ m :=
        h.region.fine_mark_iff hb.1
      have hd := h.region.diff_eq h.spin.toSpinAgreement he
      have hpr := h.fine_profile_eq he
      have hu : Y.u = X.u := congrArg StepData.u h.region.folded.data
      by_cases hmark : Sum.inl e.val ∈ m
      · rw [ite_eq_left hmark, ite_eq_left (hm.mpr hmark)]
        change (1 - Y.profile q (V₀ V) (Y.chosen A₀ q) (.inl e.val)) *
          (if (e.val ∈ act ↔ Y.u < ‖Y.T.diff q e.val‖) then 1 else 0) =
          (1 - X.profile q' V (X.chosen A q') (.inl (X.T.projEdge e))) *
          (if (X.T.projEdge e.val ∈ act' ↔ X.u < ‖X.T.diff q' (X.T.projEdge e)‖) then 1 else 0)
        rw [hpr, hd, hu]
        congr 1
        exact if_congr (iff_congr (h.active_mem_iff he).symm Iff.rfl) rfl rfl
      · rw [ite_eq_right hmark, ite_eq_right (mt hm.mp hmark)]
        exact hpr.symm
    · rw [ite_eq_right hn, ite_eq_right (mt ht.mp hn)]
  · simp only [Finset.prod_filter]
    rw [← Finset.prod_attach P', ← Finset.prod_attach P]
    symm
    apply Fintype.prod_equiv h.region.blocksEquiv
    intro o
    have ht : X.Near m' 14 (X.g.blockPlace (X.T'.lift (h.region.blocksEquiv o))) ↔
        Y.Near m 14 (Y.g.blockPlace (Y.T'.lift o)) :=
      h.region.near_block o.property (by norm_num)
    by_cases hn : Y.Near m 14 (Y.g.blockPlace (Y.T'.lift o))
    · rw [ite_eq_left hn, ite_eq_left (ht.mpr hn)]
      have hm : Sum.inr (Sum.inl (h.region.blocksEquiv o).val) ∈ m' ↔
          Sum.inr (Sum.inl o.val) ∈ m := h.region.block_mark_iff o.property
      change (if Sum.inr (Sum.inl o.val) ∈ m then
        1 - Y.profile q (V₀ V) (Y.chosen A₀ q) (.inr o) else
          Y.profile q (V₀ V) (Y.chosen A₀ q) (.inr o)) * Y.choiceWeight A₀ q o =
        (if Sum.inr (Sum.inl (X.T'.proj o)) ∈ m' then
          1 - X.profile q' V (X.chosen A q') (.inr (X.T'.proj o)) else
            X.profile q' V (X.chosen A q') (.inr (X.T'.proj o))) *
          X.choiceWeight A q' (X.T'.proj o)
      rw [h.choiceWeight_eq o.property, h.block_profile_eq o.property]
      congr 1
      exact if_congr hm.symm rfl rfl
    · rw [ite_eq_right hn, ite_eq_right (mt ht.mp hn)]
  · rw [← Finset.prod_attach (X.T'.bondsIn P'), ← Finset.prod_attach (Y.T'.bondsIn P)]
    symm
    apply Fintype.prod_equiv h.region.coarseEdgesEquiv
    intro e
    have hm := h.region.output_mark_iff (coarse_place_mem e.property)
    have hdiff (t : EdgeOf Lattice) : X.T'.diff V (X.T'.projEdge t) =
        Y.T'.diff (V₀ V) t := by rw [h.region.folded.plane.2, Periods.diff_periodic]
    have hu : Y.u' = X.u' := congrArg StepData.u' h.region.folded.data
    change (if Sum.inr (Sum.inr e.val) ∈ m ∧ ‖Y.T'.diff (V₀ V) e.val‖ ≤ Y.u' then
        (0 : ℝ) else 1) =
      if Sum.inr (Sum.inr (X.T'.projEdge e.val)) ∈ m' ∧
        ‖X.T'.diff V (X.T'.projEdge e.val)‖ ≤ X.u' then 0 else 1
    rw [hdiff, hu]
    exact if_congr (and_congr hm.symm Iff.rfl) rfl rfl

end SigmaModel.TorusWeightsProof
