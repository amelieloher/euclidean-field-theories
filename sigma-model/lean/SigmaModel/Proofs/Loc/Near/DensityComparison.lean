module

public import SigmaModel.Statements.Loc.Differences
import Mathlib.Tactic.Ring

/-! Pointwise comparison of the regular exponent and the cover in `LocDerivativeNear`
(L2785–L2788, L2884, L2892, and L3004). The density-form identity follows
`SigmaModel/Proofs/Loc/PrefixExtension/DensityIdentity.lean` in sigma-model.
-/

public section

namespace SigmaModel.LocNear

private theorem densityForm_eq {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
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

theorem cover_eq_exp {n i : ℕ} (X : TorusChain) (K : StepRules) (β u v : ℝ)
    (b : ℕ → ℝ) (F : TermFamily ℝ n (X.Grp i)) (V : WeightFamily ℝ n (X.Grp i))
    (hZ : 0 < periodPartition (X.per 0).proj n β)
    (hρ : ∀ q : Config (X.Grp i) n, 0 < X.locDensity K.grid b β i q)
    (hdensity : ∀ q : Config (X.Grp i) n, X.observed K.grid b (X.gibbs β) i q =
      (X.per i).densityForm K.geom i K.sym (b i) u (K.poly i) v F V q) :
    ∃ c : ℝ, ∀ q, (X.per i).coverSum V u q =
      Real.exp (c - X.locAction K.grid b β i q -
        locExponent (X.per i) K i (b i) u F false 0 q q) := by
  let Z := periodPartition (X.per 0).proj n β
  refine ⟨Real.log Z - v * Fintype.card (X.Grp i), fun q => ?_⟩
  have h := hdensity q
  rw [densityForm_eq] at h
  have hzq : X.observed K.grid b (X.gibbs β) i q =
      Z * Real.exp (-X.locAction K.grid b β i q) := by
    rw [TorusChain.locAction, neg_neg, Real.exp_log (hρ q), TorusChain.locDensity]
    exact (mul_div_cancel₀ _ hZ.ne').symm
  rw [hzq] at h
  apply mul_left_cancel₀ (Real.exp_pos (v * Fintype.card (X.Grp i) +
    locExponent (X.per i) K i (b i) u F false 0 q q)).ne'
  rw [← h, ← Real.exp_add, ← Real.exp_log (show 0 < Z from hZ), ← Real.exp_add]
  congr 1
  simp only [Real.log_exp]
  ring

end SigmaModel.LocNear
