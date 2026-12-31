module

public import SigmaModel.Proofs.Drift.MapFolding.CoarseVertexFamilies
public import SigmaModel.Proofs.Drift.MapFolding.MomentEdges
public import SigmaModel.Proofs.Drift.MapFolding.KernelMajorants

/-!
# Majorants in the coarse coordinates of diagram slots

L2435–L2438. A noise endpoint costs at most its coarse length plus
two units, also on a label that will be killed by a noise mask.
-/

public section

open Finset

namespace SigmaModel.DriftMapFold

theorem slot_noise_offset_le {d : ℕ} {g : StepGrid} (hg : g.IsLawful)
    (s : DriftVertexSlot d) (second : Bool) :
    euclNorm ((slotEndpoint second s).blockLocation g).offset ≤
      euclNorm (coarseSlotOffset g s) + 2 := by
  cases s with
  | inl x =>
    simp only [slotEndpoint, DiagramEndpoint.blockLocation, driftVertexOffset,
      coarseSlotOffset, Sum.elim_inl]
    linarith
  | inr x =>
    simp only [slotEndpoint, DiagramEndpoint.blockLocation, driftVertexOffset,
      coarseSlotOffset, Sum.elim_inr]
    have hs : (1 : ℝ) ≤ g.side := by exact_mod_cast hg.side_pos
    exact (index_norm_le hg _).trans
      (add_le_add_left (div_le_self (ObsTorus.euclNorm_nonneg _) hs) _)

theorem slot_outer_offset_eq {d : ℕ} (g : StepGrid)
    (s : DriftVertexSlot d) (second : Bool) (w : Amb d) :
    ((slotExternal second s w).blockLocation g).offset = coarseSlotOffset g s := by
  cases s <;> simp [slotExternal, DiagramExternalEndpoint.blockLocation, slotEndpoint,
    driftVertexOffset, coarseSlotOffset]

theorem slot_outer_value_bound {d : ℕ} {g : StepGrid} (hg : g.IsLawful)
    {A c M : ℝ} (hA : 0 ≤ A) (hM : max A 1 ≤ M) (C : Lattice → Lattice → ℝ)
    (hP : ∀ x Y, |g.pred C x Y| +
      (g.side : ℝ) * (∑ a, |g.pred C (x + unitStep a) Y - g.pred C x Y|) ≤
        A * Real.exp (-c * euclNorm (g.index x - Y)))
    (s : DriftVertexSlot d) (second : Bool) (w : Amb d) (z : Lattice) :
    |planeExternalEdge hg (g.pred C) (slotExternal second s w) z| ≤
      M * max 1 ‖w‖ * Real.exp (-c * euclNorm z) := by
  have h := outer_edge_bound_scaled hg hA C hP (slotExternal second s w) z
  have hn : |(slotExternal second s w).weight| ≤ ‖w‖ := by
    simpa only [slotExternal, ← Real.norm_eq_abs] using
      PiLp.norm_apply_le w (slotCoordinate s)
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  exact mul_le_mul hM (hn.trans (le_max_right _ _)) (abs_nonneg _)
    ((zero_le_one.trans (le_max_right A 1)).trans hM)

theorem single_slot_sum_bound {d n : ℕ} (g : StepGrid)
    (J : Fin n → DriftVertexSlot d) (i : Fin n) :
    euclNorm (coarseSlotOffset g (J i)) ≤ ∑ j, euclNorm (coarseSlotOffset g (J j)) :=
  Finset.single_le_sum (f := fun j => euclNorm (coarseSlotOffset g (J j)))
    (fun _ _ => ObsTorus.euclNorm_nonneg _) (mem_univ i)

end SigmaModel.DriftMapFold

