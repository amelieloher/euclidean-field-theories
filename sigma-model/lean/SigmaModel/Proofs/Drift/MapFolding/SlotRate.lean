module

public import SigmaModel.Proofs.Drift.MapFolding.AnchoredEdges
public import SigmaModel.Statements.Drift.FiniteParts2
import SigmaModel.Proofs.Obs.Energy.Geometry
import SigmaModel.Proofs.Obs.Fold.SquareAverage
import SigmaModel.Defs.Step.Prefix
import SigmaModel.Proofs.Obs.TorusStep.Distance

/-!
# Coarse lengths of anchored slots

L2343–2347 and L2435. Fine offsets cost their length divided by the
block side, up to a bounded shift from the block digit.
-/

public section

open scoped Matrix

namespace SigmaModel.DriftMapFold

theorem index_norm_le {g : StepGrid} (hg : g.IsLawful) (x : Lattice) :
    euclNorm (g.index x) ≤ euclNorm x / g.side + 2 := by
  let k := slotBlockOffset hg x
  have hk := ObsEnergy.block_diameter hg ((ObsFold.mem_block hg _).mp k.property)
  have hs : 0 < (g.side : ℝ) := by exact_mod_cast hg.side_pos
  have he : g.mat *ᵥ g.index x = x - k.val := by
    unfold k slotBlockOffset
    simp only [sub_sub_cancel]
  have h : (g.side : ℝ) * euclNorm (g.index x) ≤ euclNorm x + 2 * g.side := by
    rw [← hg.euclNorm_mat, he, sub_eq_add_neg]
    have hu := ObsTorus.euclNorm_add_le x (-k.val)
    rw [ObsTorus.euclNorm_neg] at hu
    exact hu.trans (add_le_add_right hk _)
  have h' := div_le_div_of_nonneg_right h hs.le
  rw [mul_comm (g.side : ℝ), mul_div_cancel_right₀ _ hs.ne', add_div,
    mul_div_cancel_right₀ _ hs.ne'] at h'
  exact h'

@[expose] def coarseSlotOffset {d : ℕ} (g : StepGrid) : DriftVertexSlot d → Lattice :=
  Sum.elim (fun x => g.index x.1) Prod.fst

theorem coarse_slot_weight_le_fine {d n : ℕ} {g : StepGrid} (hg : g.IsLawful)
    (J : Fin n → DriftVertexSlot d) (hJ : ∀ i, (J i).isLeft) {r : ℝ} (hr : 0 ≤ r) :
    Real.exp (r * ∑ i, euclNorm (coarseSlotOffset g (J i))) ≤
      Real.exp (2 * r * n) * Real.exp (r / g.side * ∑ i, euclNorm (driftVertexOffset (J i))) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have h (i : Fin n) :
      euclNorm (coarseSlotOffset g (J i)) ≤ euclNorm (driftVertexOffset (J i)) / g.side + 2 := by
    specialize hJ i
    cases hi : J i with
    | inl x => exact index_norm_le hg x.1
    | inr x => simp [hi] at hJ
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h i)
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hs
  have hm := mul_le_mul_of_nonneg_left hs hr
  linarith only [hm, show r * ((∑ i, euclNorm (driftVertexOffset (J i))) / g.side) =
    r / g.side * ∑ i, euclNorm (driftVertexOffset (J i)) by ring]

end SigmaModel.DriftMapFold
