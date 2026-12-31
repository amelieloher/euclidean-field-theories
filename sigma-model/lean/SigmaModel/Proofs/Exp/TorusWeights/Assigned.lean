module

public import SigmaModel.Proofs.Exp.TorusWeights.MarkedState

/-! Transport of the compulsory assigned exponent (paper L1499–L1505, L2112). -/

public section

open scoped Matrix Classical

namespace SigmaModel.TorusWeightsProof

open Bg.Polymer ExpTranslation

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

include h

theorem MatchedState.selectedNear_iff {t : ℝ} (ht : t ≤ 50) (r : Y.rows P m) :
    X.Near m' t (rowPlace X.g X.T X.T' (Sum.map Prod.snd id (h.region.rowsEquiv r).val)) ↔
      Y.Near m t (rowPlace Y.g Y.T Y.T' (Sum.map Prod.snd id r.val)) := by
  change X.Near m' t
      (rowPlace X.g X.T X.T' (Sum.map Prod.snd id (projRow X.T X.T' r.val))) ↔ _
  cases he : r.val with
  | inl a =>
    have hr := r.property
    rw [he] at hr
    have hb := (mem_rows_fine Y P m a).mp hr |>.1
    simp only [StepOn.edges, Periods.bondsIn, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, and_true] at hb
    simp only [projRow, Sum.map_inl, rowPlace, Sum.elim_inl, Prod.map_snd]
    exact h.region.near_bond hb.1 ht
  | inr o =>
    have hr := r.property
    rw [he] at hr
    have hb := (mem_rows_block Y P m o).mp hr |>.1
    simp only [projRow, Sum.map_inr, rowPlace, Sum.elim_inr, id_eq]
    exact h.region.near_block hb ht

/-- The entire assigned exponent agrees after the change of finite coordinates. -/
theorem MatchedState.assigned_eq : X.assigned s' A = Y.assigned s A₀ := by
  classical
  let _ : DecidableEq Lattice := fun a b => Classical.propDecidable (a = b)
  unfold StepOn.assigned
  dsimp only
  rw [← h.energy_eq]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) ?_ ?_) ?_) ?_) ?_
  · symm
    apply Fintype.sum_equiv h.region.edgesEquiv
    intro e
    have hb := e.property
    simp only [StepOn.edges, Periods.bondsIn, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, and_true] at hb
    unfold StepOn.within
    symm
    apply if_congr (h.region.near_bond hb.1 (by norm_num)) ?_ rfl
    simp only [energyF_reindex]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    refine if_congr (h.selected_iff (.inl (i,e))) ?_ rfl
    exact congrArg (fun z : Amb n => ‖z‖ ^ 2 / 2) (h.affine_coord_eq (.inl (i,e)))
  · symm
    apply Fintype.sum_equiv h.region.blocksEquiv
    intro o
    unfold StepOn.within
    symm
    apply if_congr (h.region.near_block o.property (by norm_num)) ?_ rfl
    simp only [energyB_reindex]
    congr 1
    refine if_congr (h.selected_iff (.inr o)) ?_ rfl
    exact congrArg (fun z : Amb n => ‖z‖ ^ 2 / 2) (h.affine_coord_eq (.inr o))
  · symm
    apply Fintype.sum_equiv h.region.coarseEdgesEquiv
    intro e
    unfold StepOn.within
    symm
    apply if_congr (h.region.near_coarse_bond (coarse_place_mem e.property) (by norm_num)) ?_ rfl
    simp only [energyC_reindex, energyU_reindex, energyZ_reindex, energyN_reindex,
      RegionLift.normalEquiv, Equiv.sumCongr_apply, Equiv.prodCongr_apply]
    rfl
  · symm
    apply Fintype.sum_equiv h.region.plaquetteEquiv
    intro o
    have ho := o.property
    simp only [Periods.plaquettesIn, Finset.mem_filter] at ho
    unfold StepOn.within
    symm
    apply if_congr (h.region.near_plaquette ho.1 (by norm_num)) ?_ rfl
    simp only [energyN_reindex, RegionLift.normalEquiv, Equiv.sumCongr_apply]
    rfl
  · rw [← Finset.sum_attach (X.rows P' m'), ← Finset.sum_attach (Y.rows P m)]
    symm
    apply Fintype.sum_equiv h.region.rowsEquiv
    intro r
    unfold StepOn.within
    symm
    apply if_congr (h.selectedNear_iff (by norm_num) r) ?_ rfl
    have he := h.region.rowStat_eq h.integration V q q' h.spin.toSpinAgreement (selectedRaw r)
    rw [selectedRaw_val] at he
    exact he

end SigmaModel.TorusWeightsProof
