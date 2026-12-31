module

public import YMFlow.M2.Statements.Heat
import YMFlow.Lib.Misc.Misc05
import YMFlow.Lib.Ward.Ward01

/-!
# x.formaltorus, helper: the degree of the recursion with two covariances

Copied from the M2 proof of x.formalz (`FormalZ/Alg.lean`), for `formalAvgZPer` (two covariances `Γ`, `Γe`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.FormalTorus.FZ

open YMFlow YMFlow.M2

variable {N : ℕ} {Fi Co : Type}

variable [DecidableEq Fi] [DecidableEq Co]

theorem MG_zero_of (Γ Γe : Fi → Fi → ℝ) (J : Fi → Co → ℝ) (G f : MFam Fi Co N) (d : ℕ)
    (h : ∀ a : Fin (d + 1), (∀ x α, MFam.bracket Γe J f x α a = 0) ∨ ∀ y α, MFam.dfine G y α (d - a) = 0) :
    mgPer Γ Γe J G f d = 0 := by
  have h0 : (fun s : Fin d → MSlot Fi Co N => ∑ a : Fin (d + 1), ∑' t : Fi × Fi × LieIdx N,
      Γ t.1 t.2.1 * MFam.bracket Γe J f t.1 t.2.2 a (splitL (p := a) (p' := d - a) (by omega) s) *
        MFam.dfine G t.2.1 t.2.2 (d - a) (splitR (p := a) (p' := d - a) (by omega) s)) = 0 := by
    funext s
    refine Finset.sum_eq_zero fun a _ => ?_
    rcases h a with h1 | h1
    · simp [h1]
    · simp [h1]
  show MKern.sym _ = 0
  rw [h0, Lib.Misc.sym_zero]

theorem avgPer_zero (Γ Γe : Fi → Fi → ℝ) (J : Fi → Co → ℝ) (Y : ℕ → MFam Fi Co N) (f : MFam Fi Co N) :
    formalAvgZPer Γ Γe J Y 0 f = MFam.gaussAvg Γe J f := by
  rw [formalAvgZPer]

theorem avgPer_succ (Γ Γe : Fi → Fi → ℝ) (J : Fi → Co → ℝ) (Y : ℕ → MFam Fi Co N) (j : ℕ) (f : MFam Fi Co N)
    (d : ℕ) (s : Fin d → Co × LieIdx N) :
    formalAvgZPer Γ Γe J Y (j + 1) f d s =
      -∑ i : Fin (j + 1), formalAvgZPer Γ Γe J Y (j - i) (mgPer Γ Γe J (Y (i + 1)) f) d s := by
  rw [formalAvgZPer]

/-- For `Γe = Γ` the recursion with two covariances is `formalAvgZ`. -/
theorem avgPer_self (Γ : Fi → Fi → ℝ) (J : Fi → Co → ℝ) (Y : ℕ → MFam Fi Co N) :
    ∀ j (f : MFam Fi Co N), formalAvgZPer Γ Γ J Y j f = formalAvgZ Γ J Y j f := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro f
  rcases j with _ | j
  · rw [formalAvgZPer, formalAvgZ]
  · funext d s
    rw [formalAvgZPer, formalAvgZ]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [ih (j - i) (by omega)]
    rfl

/-! ## Degree -/

theorem avg_deg (Γ Γe : Fi → Fi → ℝ) (J : Fi → Co → ℝ) (Y : ℕ → MFam Fi Co N)
    (hY : ∀ (i : ℕ) d, i + 3 < d → Y (i + 1) d = 0) :
    ∀ j (f : MFam Fi Co N) (D : ℕ), f.DegLE D → ∀ d, D + j < d → formalAvgZPer Γ Γe J Y j f d = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro f D hf d hd
  rcases j with _ | j
  · rw [avgPer_zero]
    exact Lib.Ward.gaussAvg_zero_of Γe J f (fun d => D < d) (fun d h => by omega) hf d hd
  · funext s
    rw [avgPer_succ]
    simp only [Pi.zero_apply, neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hMG : (mgPer Γ Γe J (Y (i + 1)) f).DegLE (D + i + 1) := by
      intro e he
      refine MG_zero_of Γ Γe J _ f e fun a => ?_
      by_cases ha : D ≤ (a : ℕ)
      · left
        intro x α
        refine Lib.Ward.bracket_zero_of Γe J f x α (fun d => D ≤ d) (fun d h => by omega) ?_ a ha
        intro d' hd'
        exact Lib.Ward.dfine_zero_of f x α d' (hf _ (by omega))
      · right
        intro y α
        exact Lib.Ward.dfine_zero_of _ y α _ (hY i _ (by omega))
    have h := ih (j - i) (by omega) _ (D + i + 1) hMG d (by omega)
    rw [h]
    rfl

end YMFlow.M2.Proofs.FormalTorus.FZ
