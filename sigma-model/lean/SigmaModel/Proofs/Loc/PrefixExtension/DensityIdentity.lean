module

public import SigmaModel.Statements.Loc.Density
public import SigmaModel.Proofs.Reflection.Periods.Gibbs
import Mathlib.Tactic.Ring

/-! `LocDensityIdentity`. The pointwise identity in L2785–L2788 uses the normalized action. -/

public section

namespace SigmaModel

private theorem densityForm_eq_exponent {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
    (T : Periods G) (K : StepRules) (i : ℕ) (b u v : ℝ) (F : TermFamily ℝ n G)
    (V : WeightFamily ℝ n G) (q : Config G n) :
    T.densityForm K.geom i K.sym b u (K.poly i) v F V q =
      Real.exp (v * Fintype.card G + locExponent T K i b u F false 0 q q) *
        T.coverSum V u q := by
  classical
  have hpoly : T.polySum K.sym (K.poly i) b u q =
      ∑ p ∈ polyOrders, b ^ ((p.2 : ℤ) - p.1) * ∑ o : G,
        ∑' r : Fin p.2 → Site 0 0 × Site 0 0,
          if IsShort u (polyGraphOn K.sym r (toPlane (T.lift o))) (T.extend q) then
            K.poly i p.1 p.2 r * polyTermOn K.sym r (toPlane (T.lift o)) (T.extend q)
          else 0 := by
    unfold Periods.polySum
    simp only [mul_ite, mul_zero]
  unfold Periods.densityForm
  rw [RCLike.ofReal_real_eq_id, id_eq, ← Real.exp_eq_exp_ℝ, ← Real.exp_add]
  congr 2
  unfold locExponent
  simp only [Bool.false_or, decide_eq_true_eq, Bool.false_eq_true, ite_false,
    false_implies, and_true]
  rw [← hpoly]
  unfold Periods.energy surrogate
  ring

theorem LocDensityIdentity.proof_of (marginals : LocHistoryMarginals.Stmt) :
    LocDensityIdentity.Stmt := by
  intro n hn K s A β b Y J X hX hreg hav i hi _ w hw
  obtain ⟨F, V, hF, hV, hbulk, _, hform⟩ := hav i hi w hw
  refine ⟨F, V, hF, hV, hbulk, fun q => ?_⟩
  have hρ := ((marginals n hn K.grid A b β J X hX hreg).2
    ⟨i, Nat.lt_succ_of_le hi⟩).2.1 q
  have hZ : 0 < periodPartition (X.per 0).proj n β := by
    exact (PeriodNormalisation.proof n (by omega) β (X.per 0).proj).2.1
  have hf := hform q
  rw [densityForm_eq_exponent] at hf
  change 0 < _ ∧ _ = _
  rw [← hf]
  simp only [TorusChain.locAction, neg_neg]
  change 0 < X.locDensity K.grid b β i q at hρ
  rw [Real.exp_log hρ]
  unfold TorusChain.locDensity at hρ ⊢
  exact ⟨(div_pos_iff.mp hρ).elim And.left (fun h => (not_lt_of_gt hZ h.2).elim),
    (mul_div_cancel₀ _ hZ.ne').symm⟩

end SigmaModel
