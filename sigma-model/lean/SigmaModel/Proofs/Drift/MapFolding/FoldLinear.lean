module

public import SigmaModel.Proofs.Drift.MapFolding.TensorFoldEstimate

/-!
# Combining folding estimates at the map's time powers

L2435–L2438. The scalar factors of the corrections give a factor t,
and the leading tree terms have a zero folding error.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapFold

variable {d n : ℕ} {c H K : ℝ}
    {F G : ∀ s : ℕ, [NeZero s] → DriftTensor d (Site s s) (n + 1)}
    {T U : DriftTensor d Lattice (n + 1)}

theorem TensorFoldEstimate.add (hF : TensorFoldEstimate c H F T)
    (hG : TensorFoldEstimate c K G U) (hH : 0 ≤ H) (hK : 0 ≤ K) :
    TensorFoldEstimate c (H + K) (fun s _ I w => F s I w + G s I w)
      (fun I w => T I w + U I w) := by
  let F' (b : Bool) (s : ℕ) [NeZero s] : DriftTensor d (Site s s) (n + 1) :=
    if b then F s else G s
  let T' (b : Bool) := if b then T else U
  let H' (b : Bool) := if b then H else K
  have h₀ (b : Bool) : 0 ≤ H' b := by cases b <;> simpa [H']
  have hh (b : Bool) : TensorFoldEstimate c (H' b) (F' b) (T' b) := by
    cases b
    · exact hG
    · exact hF
  have h := tensor_fold_linear_combination c H' (fun _ => 1) h₀ F' T' hh
  simpa only [Fintype.sum_bool, F', T', H', Bool.true_eq, Bool.false_eq_true,
    ite_true, ite_false, abs_one, one_mul] using h

theorem TensorFoldEstimate.scale (hF : TensorFoldEstimate c H F T) (hH : 0 ≤ H)
    (a : ℝ) :
    TensorFoldEstimate c (|a| * H) (fun s _ I w => a * F s I w) (fun I w => a * T I w) := by
  have h := tensor_fold_linear_combination (Z := Unit) c (fun _ => H) (fun _ => a)
    (fun _ => hH) (fun _ => F) (fun _ => T) (fun _ => hF)
  simpa only [Fintype.sum_unique] using h

theorem TensorFoldEstimate.enlarge (hF : TensorFoldEstimate c H F T) (hHK : H ≤ K) :
    TensorFoldEstimate c K F T :=
  ⟨hF.limit, hF.absolute, fun s _ => (hF.bound s).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hHK (Real.exp_pos _).le))⟩

theorem tensor_fold_zero (d n : ℕ) (c : ℝ) :
    TensorFoldEstimate c 0 (fun _ _ _ _ => 0 : ∀ s : ℕ, [NeZero s] →
      DriftTensor d (Site s s) (n + 1)) 0 := by
  constructor
  · intro I w
    exact tendsto_const_nhds
  · intro s _ P I w
    simp
  · intro s _ P
    unfold driftTensorNorm
    refine iSup_le fun I => iSup_le fun w => iSup_le fun _ => ?_
    simp [driftFoldTensor]

end SigmaModel.DriftMapFold
