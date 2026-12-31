module

public import SigmaModel.Proofs.Drift.MapFolding.FoldEstimate
public import SigmaModel.Proofs.Drift.MapFolding.TensorFoldEstimate
import SigmaModel.Proofs.Drift.MapFolding.FoldEntries
import SigmaModel.Proofs.Drift.MapRegularity.TensorLineInputs

/-!
# Periodization of the time remainder

L2432–L2438. The plane remainder costs a fixed part of its rate when
summed over outer lifts, and the winding error is added to it.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapFold

theorem period_fold_combine {d q : ℕ} {a c b : ℝ} (hq : q = 1 ∨ q = 3 ∨ q = 5)
    (hc : 0 ≤ c) (hca : c < a) (hcb : c ≤ b) :
    ∃ D : ℝ, 0 < D ∧
      ∀ (F : ∀ s : ℕ, [NeZero s] → DriftTensor d (Site s s) (q+1))
        (U : DriftTensor d Lattice (q+1)) (V : DriftTensors d Lattice)
        (r H E : ℝ), 0 ≤ H → 0 ≤ E →
        TensorFoldEstimate b H F U →
        driftTensorNorm (fun x y => euclNorm (x-y)) a
          (fun I w => U I w - r * V.entry (q+1) I w) ≤ ENNReal.ofReal E →
        ∀ (s : ℕ) [NeZero s],
          let P := Periods.square s s
          driftTensorNorm P.dist c (fun I w => F s I w - r * (V.fold P).entry (q+1) I w) ≤
            ENNReal.ofReal (D * E + H * Real.exp (-c * s)) := by
  obtain ⟨D, hD, hfold⟩ := tensor_fold_bound q hc hca
  refine ⟨D, hD, ?_⟩
  intro F U V r H E hH hE hU hrem s _ P
  let R : DriftTensor d Lattice (q+1) := fun I w => U I w - r * V.entry (q+1) I w
  let W (I : Fin (q+1) → Site s s) := Real.exp (c * ⨆ i, ⨆ l, P.dist (I i) (I l))
  have hb : driftTensorNorm P.dist c (driftFoldTensor P R) ≤ ENNReal.ofReal (D * E) :=
    hfold P hE hrem
  obtain ⟨_, _, hm⟩ := TorusSiteDist.proof
  have hwnd := (DriftMapRegularity.tensor_norm_rate_mono P.dist
    (hm _ P).nonneg hcb _).trans (hU.bound s)
  have hV : driftFoldTensor P (V.entry (q+1)) = (V.fold P).entry (q+1) := by
    rcases hq with rfl | rfl | rfl
    · funext I w; exact fold_quadratic_entry P V I w
    · rfl
    · rfl
  refine iSup_le fun I => iSup_le fun w => iSup_le fun hw => ENNReal.ofReal_le_ofReal ?_
  have hR : Summable (fun z : (i : Fin q) → {z : Lattice // P.proj z = I i.succ} =>
      R (Fin.cons (P.lift (I 0)) (fun i => (z i).val)) w) :=
    (weighted_fold_summable P (hc.trans_lt hca) hE hrem I w hw).of_abs
  have hUs := (hU.absolute s I w).of_abs
  have hVs : Summable (fun z : (i : Fin q) → {z : Lattice // P.proj z = I i.succ} =>
      r * V.entry (q+1) (Fin.cons (P.lift (I 0)) (fun i => (z i).val)) w) := by
    apply (hUs.sub hR).congr
    intro z
    dsimp only [R]
    ring
  have hEq : driftFoldTensor P R I w =
      driftFoldTensor P U I w - r * (V.fold P).entry (q+1) I w := by
    rw [← hV]
    unfold driftFoldTensor
    change (∑' z : (i : Fin q) → {z : Lattice // P.proj z = I i.succ},
      (U (Fin.cons (P.lift (I 0)) (fun i => (z i).val)) w -
        r * V.entry (q+1) (Fin.cons (P.lift (I 0)) (fun i => (z i).val)) w)) = _
    rw [hUs.tsum_sub hVs, tsum_mul_left]
  have hB₁ := DriftMapRegularity.weighted_entry_le
    (mul_nonneg hD.le hE) hb I w hw
  have hB₂ := DriftMapRegularity.weighted_entry_le
    (mul_nonneg hH (Real.exp_nonneg _)) hwnd I w hw
  have hExp : Real.exp (-b * (s : ℝ)) ≤ Real.exp (-c * (s : ℝ)) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg hcb) (Nat.cast_nonneg _)
  change W I * |F s I w - r * (V.fold P).entry (q+1) I w| ≤ _
  rw [show F s I w - r * (V.fold P).entry (q+1) I w =
    (F s I w - driftFoldTensor P U I w) + driftFoldTensor P R I w by rw [hEq]; ring]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.exp_nonneg _)).trans ?_
  rw [mul_add]
  exact (add_le_add hB₂ hB₁).trans (by linarith [mul_le_mul_of_nonneg_left hExp hH])

end SigmaModel.DriftMapFold

