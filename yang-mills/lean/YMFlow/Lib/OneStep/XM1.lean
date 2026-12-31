module

public import YMFlow.M1.Defs.FlowData

/-!
# YMFlow.Lib.OneStep.XM1

Library subject `OneStep`: one declaration for each group of copies
found in the M2 proofs. Sources:

- `YMFlow.M2.Proofs.Start.βs_succ_le` (Start/KDiff), `BackstepM.beta_le_of_le` (BackstepM/Beta), `OneStep.beta_le_succ` (OneStep/Summ);
- `beta_anti` (groups TheoremB/TheoremC/TheoremF): proved from `beta_le_of_le`.
-/

public section

namespace YMFlow.Lib.OneStep

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- `β_{m+1} ≤ β_m` when `U_{m+1}` is defined ((e.rough), `ε ≤ 1`). -/
theorem beta_succ_le (F : Flow K) {m : ℕ} (hm1 : F.Def (m + 1)) : F.βs (m + 1) ≤ F.βs m := by
  have h := (abs_le.1 (F.rough m hm1)).2
  have hk : 0 ≤ kappa N := by unfold kappa; positivity
  have hl : 0 ≤ Real.log K.b :=
    Real.log_nonneg (by have := K.three_le_b; exact_mod_cast (by omega : 1 ≤ K.b))
  have := K.ε_le
  nlinarith [mul_nonneg hk hl]

/-- `β_k ≤ β_m` for `m ≤ k` when `U_k` is defined. -/
theorem beta_le_of_le (F : Flow K) {m k : ℕ} (hmk : m ≤ k) (hk : F.Def k) : F.βs k ≤ F.βs m := by
  induction k, hmk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hmk ih => exact (beta_succ_le F hk).trans (ih hk.prev)

/-- `β_M ≤ β_m` for `m ≤ M` when the levels up to `M` are defined. -/
theorem beta_anti (F : Flow K) {M : ℕ} (hdef : ∀ m, m ≤ M → F.Def m) {m : ℕ} (hm : m ≤ M) :
    F.βs M ≤ F.βs m :=
  beta_le_of_le F hm (hdef M le_rfl)

/-- `β_m ≤ β_{m+1} + 2κ log b` ((e.rough)). -/
theorem beta_le_succ (F : Flow K) {m : ℕ} (hm1 : F.Def (m + 1)) :
    F.βs m ≤ F.βs (m + 1) + 2 * (kappa N * Real.log K.b) := by
  have h := (abs_le.1 (F.rough m hm1)).1
  have hk : 0 ≤ kappa N := by unfold kappa; positivity
  have hl : 0 ≤ Real.log K.b :=
    Real.log_nonneg (by have := K.three_le_b; exact_mod_cast (by omega : 1 ≤ K.b))
  nlinarith [mul_le_mul_of_nonneg_right K.ε_le (mul_nonneg hk hl)]

end YMFlow.Lib.OneStep
