module

public import SigmaModel.Proofs.Count.TransferCover.RowBudget
public import SigmaModel.Proofs.Count.TransferCover.FoldDifference
public import SigmaModel.Proofs.Count.TransferCover.ChangeOnDifference
public import SigmaModel.Proofs.Tools.Place.Place

/-! The retained support mask differences, L7023–L7028 and L7071. -/

public section

namespace SigmaModel.CountTransferCover

variable {n : ℕ} {G : Type} [AddCommGroup G]

private theorem ball_card_le (T : Periods G) (M : ℕ) (Y : G) :
    (T.ball M Y).card ≤ (2 * M + 1) ^ 2 := by
  simpa [Periods.ball] using Tools.projected_ball_card T (T.lift Y) (M : ℝ)

private theorem bonds_card_le (T : Periods G) (P : Finset G) :
    (T.bondsIn P).card ≤ P.card * 2 := by
  classical
  unfold Periods.bondsIn
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- Bound the mask coefficient difference on all supports of bounded size. -/
theorem RestorationRowDifferences.changeOn_budget {R S : Restoration ℂ n} {B t : ℝ}
    (hR : RestorationRows R B) (hS : RestorationRows S B)
    (h : RestorationRowDifferences R S t) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hsym : R.sym = S.sym) (hu : R.u = S.u) (hM : R.M = S.M)
    (T : Periods G) (F H : TermFamily ℂ n G) (N : ℕ)
    (hF : ∀ Y Q E V, T.Short R.u E V → ‖F Y Q E V - H Y Q E V‖ ≤ t)
    (P : Finset G) (hP : P.card ≤ N) (V : Config G n) :
    let A : ℝ := 2 ^ (3 * (2 * R.M + 1) ^ 2 : ℕ)
    ‖R.changeOn T F P V - S.changeOn T H P V‖ ≤ N * (2 * A + 1) * ((6 + 10 * B) * t) := by
  intro A
  let η := (6 + 10 * B) * t
  have hη : 0 ≤ η := by positivity
  have htη : t ≤ η := by dsimp [η]; nlinarith
  have hc (Y : G) (Q : Finset G) (E : Finset (EdgeOf G)) :
      ‖T.foldTerms R.counter Y Q E V - T.foldTerms S.counter Y Q E V‖ ≤ η :=
    (T.foldTerms_sub_le _ _ Y Q E V (hR.counter_summable _ _)
      (hS.counter_summable _ _)).trans (h.counter_budget hR hS hB ht _ _).2
  have hr (Y : G) :
      ‖T.foldChanges R.restChange Y P V - T.foldChanges S.restChange Y P V‖ ≤ η :=
    (T.foldChanges_sub_le _ _ Y P V (hR.restChange_summable _ _)
      (hS.restChange_summable _ _)).trans (h.restChange_budget hR hS hB ht hsym hu _ _).2
  refine (R.changeOn_sub_le S hM hu T F H P V η hη
    (fun Y Q E he => (hF Y Q E V he).trans htη)
    (fun Y Q E _ => hc Y Q E) (fun Y _ => hr Y)).trans ?_
  have hcard (Y : G) : ((T.ball R.M Y).powerset.card : ℝ) *
      (T.bondsIn (T.ball R.M Y)).powerset.card ≤ A := by
    rw [Finset.card_powerset, Finset.card_powerset, ← Nat.cast_mul, ← pow_add]
    unfold A
    have h₁ := ball_card_le T R.M Y
    have h₂ := bonds_card_le T (T.ball R.M Y)
    push_cast
    exact pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (by omega)
  calc
    _ ≤ ∑ Y ∈ P, (A * (2 * η) + η) :=
      Finset.sum_le_sum fun Y _ => add_le_add
        (mul_le_mul_of_nonneg_right (hcard Y) (show 0 ≤ 2 * η by positivity)) le_rfl
    _ = P.card * ((2 * A + 1) * η) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ N * ((2 * A + 1) * η) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hP) (by dsimp [A]; positivity)
    _ = _ := by ring

end SigmaModel.CountTransferCover


