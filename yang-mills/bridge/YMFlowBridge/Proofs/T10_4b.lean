import YMFlowBridge.Statements.Admissible
import YMFlowBridge.Statements.Group

/-!
# Proof of T10.4b

Below half the native threshold, the path action and the regular activities
agree with the terms of the comparison action, and the gas equals one.
-/

namespace Bridge.T10_4b

open YM YM.RG YM.RG.Supply YM.Lattice YM.Wilson YMFlow

variable {s : Side} {Gg : YM.Gauge}

private theorem face_read {n : ℕ} (U : Field (Torus s) (SU (n + 2))) (q : Face (Per s)) :
    faceValue (read U) q = toEl (hol U q) := by
  have he (x : Lattice.Site s) (i j : Axis) : x + step i + step j - step i = x + step j := by abel
  have he' (x : Lattice.Site s) (j : Axis) : x + step j - step j = x := add_sub_cancel_right _ _
  simp only [faceValue, square, travel, Step.pos_read, Step.neg_read, Step.vec_pos,
    Step.vec_neg, ← sub_eq_add_neg, he, he', mul_one, read, hol, toEl_mul, toEl_inv]
  simp only [← mul_assoc, show (YMFlow.unit : Axis → Lattice.Site s) = step from rfl]

private theorem flags_empty (p : BudgetPoint) (U : Config Gg s)
    (h : ∀ q, Gg.chord (faceValue U q) ≤ p.threshold / 2) :
    flags p.threshold U = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨q, _, hq⟩ := (flags_spec p.threshold U x).mp hx
  linarith [h q, p.threshold_pos]

private theorem principal_eq (R : PathData Gg) (c : Clip) (p : BudgetPoint) (β : ℝ)
    (U : Config Gg s) (h : ∀ q, Gg.chord (faceValue U q) ≤ p.threshold / 2) :
    R.principal c p β U = principalRaw R c β U := by
  classical
  have ht (q : Face (Per s)) : Gg.chord (faceValue U q) ≤ p.threshold := by
    linarith [h q, p.threshold_pos]
  have hk (x : Lattice.Site s) : PathData.kept c p.threshold x U := by
    intro q
    exact (ht q).trans (le_mul_of_one_le_right p.threshold_pos.le
      (Real.one_le_exp (div_nonneg (by positivity) c.radius_pos.le)))
  have hh (X : Support s) : Healthy p.threshold X U := by
    simp [Healthy, flags_empty p U h]
  have ha {k : ℕ} (a : Atom Gg k) (x : Lattice.Site s) :
      a.placed p U x = a.unmasked U x := masked_eq _ _ _ _ (hh _)
  simp only [PathData.principal, principalRaw, PathData.baseTerm, PathData.clipped,
    PathData.atomSeries, ha, hk, ht, if_pos]

private theorem regular_eq (A : Activities Gg s) (p : BudgetPoint) (U : Config Gg s)
    (h : ∀ q, Gg.chord (faceValue U q) ≤ p.threshold / 2) (i : ℕ) :
    A.regularOccurrence p i U = ETerm A p.threshold i U := by
  classical
  have hh : Healthy p.threshold (A.reg i).support U := by
    simp [Healthy, flags_empty p U h]
  unfold Activities.regularOccurrence ETerm
  rw [masked_eq _ _ _ _ hh]
  suffices hc : ∀ q : Face (Per s), chi (Gg.chord (faceValue U q) ^ 2 / p.threshold ^ 2) = 1 by
    simp only [hc, Finset.prod_const_one, mul_one]
  intro q
  apply chi_of_le
  rw [div_le_iff₀ (sq_pos_of_pos p.threshold_pos)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr (h q))
    (add_nonneg (half_pos p.threshold_pos).le (Gg.chord_nonneg (faceValue U q)))]

theorem proof (n : ℕ) (h0d : T0d.Stmt) (h4r : T10_4r.Stmt n) : T10_4b.Stmt n := by
  intro p hp b
  obtain ⟨hr, hdecomp⟩ := h4r p hp b
  refine ⟨hr, ?_⟩
  intro F hF nn v i u w hu
  refine ⟨-(u.v * (Fintype.card (Lattice.Site ((F.levels nn).S.side i v)) : ℝ)), ?_⟩
  intro U hU
  have hsmall (q : Face (Per ((F.levels nn).S.side i v))) :
      (G n).chord (faceValue (read U) q) ≤ u.p.threshold / 2 := by
    rw [face_read, (h0d n (hol U q)).2]
    exact hU q
  have hpath (a : Signed) :
      u.path.principal u.clip u.p u.beta (pull a 0 (read U)) =
        principalRaw u.path u.clip u.beta (pull a 0 (read U)) := by
    apply principal_eq
    intro q
    have he := Face.send_price (read U) q a 0 (G n).chord (G n).chord_inv
      (fun k g => (G n).chord_conj g k)
    exact he.symm ▸ hsmall (Face.send a 0 q)
  rw [(hdecomp F hF nn v i u w hu U).2.2.2]
  simp only [hpath, regular_eq u.activities u.p (read U) hsmall,
    Activities.gas_one _ _ (flags_empty u.p (read U) hsmall), Real.log_one,
    sub_self, Finset.sum_const_zero, tsum_zero, mul_zero, add_zero, sub_zero]

end Bridge.T10_4b
