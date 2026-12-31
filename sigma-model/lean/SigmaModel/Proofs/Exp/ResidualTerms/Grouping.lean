module

public import SigmaModel.Statements.Exp.Terms
import Mathlib.Data.Nat.Choose.Sum

/-!
# Grouping residual walks by their visited blocks (L1616–L1629)

The finite inclusion-exclusion in `walkSum` retains exactly the set of visited blocks.
-/

@[expose] public section

namespace SigmaModel.ResidualWalks

open Classical

/-- The indicator of a prescribed set has Möbius coefficient one at that set. -/
theorem subset_coefficient {I : Type*} [DecidableEq I] (P Q : Finset I) :
    (∑ R ∈ P.powerset, if Q ⊆ R then (-1 : ℝ) ^ (P \ R).card else 0) =
      if Q = P then 1 else 0 := by
  classical
  by_cases hQP : Q ⊆ P
  · rw [← Finset.sum_filter]
    calc
      _ = ∑ S ∈ (P \ Q).powerset, (-1 : ℝ) ^ S.card := by
        refine Finset.sum_nbij' (fun R => P \ R) (fun S => P \ S) ?_ ?_ ?_ ?_ ?_
        · intro R hR
          simp only [Finset.mem_filter, Finset.mem_powerset] at hR ⊢
          exact Finset.sdiff_subset_sdiff le_rfl hR.2
        · intro S hS
          simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
          refine ⟨Finset.sdiff_subset, ?_⟩
          intro x hx
          exact Finset.mem_sdiff.mpr ⟨hQP hx, fun h => (Finset.mem_sdiff.mp (hS h)).2 hx⟩
        · intro R hR
          rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp (Finset.mem_filter.mp hR).1)]
        · intro S hS
          rw [Finset.sdiff_sdiff_eq_self ((Finset.mem_powerset.mp hS).trans Finset.sdiff_subset)]
        · intro R _
          rfl
      _ = if P \ Q = ∅ then 1 else 0 := by
        have h := congrArg (fun z : ℤ => (z : ℝ))
          (Finset.sum_powerset_neg_one_pow_card (x := P \ Q))
        simpa only [Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_zero,
          Int.cast_ite] using h
      _ = _ := by
        rw [if_congr (show P \ Q = ∅ ↔ Q = P from
          ⟨fun h => hQP.antisymm (Finset.sdiff_eq_empty_iff_subset.mp h),
            fun h => by rw [h, Finset.sdiff_self]⟩)] <;> rfl
  · have hne : Q ≠ P := fun h => hQP (h.le)
    simp only [hne, ite_false]
    apply Finset.sum_eq_zero
    intro R hR
    have h : ¬ Q ⊆ R := fun h => hQP (h.trans (Finset.mem_powerset.mp hR))
    simp [h]

/-- The same coefficient for an absolutely summable family with finite visited sets. -/
theorem regroup {I W : Type*} [DecidableEq I] (P : Finset I) (vis : W → Finset I) (f : W → ℝ)
    (hf : Summable f) :
    (∑ R ∈ P.powerset, (-1 : ℝ) ^ (P \ R).card *
        ∑' w, if vis w ⊆ R then f w else 0) =
      ∑' w, if vis w = P then f w else 0 := by
  classical
  have hmask (R : Finset I) : Summable (fun w => if vis w ⊆ R then f w else 0) := by
    apply Summable.of_norm_bounded (g := fun w => ‖f w‖) hf.norm
    intro w
    split <;> simp
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum]
  · apply tsum_congr
    intro w
    have he (R : Finset I) :
        (-1 : ℝ) ^ (P \ R).card * (if vis w ⊆ R then f w else 0) =
          (if vis w ⊆ R then (-1 : ℝ) ^ (P \ R).card else 0) * f w := by
      split <;> simp_all
    simp_rw [he, ← Finset.sum_mul, subset_coefficient]
    split <;> simp_all
  · intro R _
    exact (hmask R).mul_left _

section Finite

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem powerset_filter (R : Finset I) :
    R.powerset = Finset.univ.filter (fun Q => Q ⊆ R) := by
  ext Q
  simp

/-- Evaluate support coefficients on the retained blocks. -/
noncomputable def evaluate (a : Finset I → ℝ) (R : Finset I) : ℝ :=
  ∑ Q ∈ R.powerset, a Q

/-- Extract the coefficient whose support is exactly the indicated set. -/
noncomputable def coefficient (f : Finset I → ℝ) (P : Finset I) : ℝ :=
  ∑ R ∈ P.powerset, (-1 : ℝ) ^ (P \ R).card * f R

/-- The support in a product is the union of its factors' supports. -/
theorem coefficient_mul (a b : Finset I → ℝ) (P : Finset I) :
    coefficient (fun R => evaluate a R * evaluate b R) P =
      ∑ Q : Finset I, ∑ S : Finset I, if Q ∪ S = P then a Q * b S else 0 := by
  have he (R : Finset I) : evaluate a R * evaluate b R =
      ∑' w : Finset I × Finset I, if w.1 ∪ w.2 ⊆ R then a w.1 * b w.2 else 0 := by
    rw [tsum_fintype, Fintype.sum_prod_type]
    unfold evaluate
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, powerset_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro Q _
    split_ifs with h
    · apply Finset.sum_congr rfl
      intro S _
      simp [Finset.union_subset_iff, h]
    · exact (Finset.sum_eq_zero fun S _ => by simp [Finset.union_subset_iff, h]).symm
  simp only [coefficient, he]
  rw [regroup P (fun w : Finset I × Finset I => w.1 ∪ w.2)
    (fun w => a w.1 * b w.2) Summable.of_finite, tsum_fintype, Fintype.sum_prod_type]

omit [Fintype I] in
/-- Recover a function from its coefficients. -/
theorem evaluate_coefficient (f : Finset I → ℝ) (R : Finset I) :
    evaluate (coefficient f) R = f R := by
  unfold evaluate coefficient
  rw [Finset.sum_comm' (t' := R.powerset)
    (s' := fun Q => R.powerset.filter (fun S => Q ⊆ S))]
  · have h (Q : Finset I) (hQ : Q ∈ R.powerset) :
        (∑ S ∈ R.powerset.filter (fun S => Q ⊆ S), (-1 : ℝ) ^ (S \ Q).card * f Q) =
          if Q = R then f Q else 0 := by
      rw [← Finset.sum_mul]
      have hsum : ∑ S ∈ R.powerset.filter (fun S => Q ⊆ S), (-1 : ℝ) ^ (S \ Q).card =
          ∑ S ∈ R.powerset.filter (fun S => Q ⊆ S), (-1 : ℝ) ^ (R \ S).card := by
        refine Finset.sum_nbij' (fun S => (R \ S) ∪ Q) (fun S => (R \ S) ∪ Q) ?_ ?_ ?_ ?_ ?_
        · intro S hS
          simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
          exact ⟨Finset.union_subset Finset.sdiff_subset (Finset.mem_powerset.mp hQ),
            Finset.subset_union_right⟩
        · intro S hS
          simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
          exact ⟨Finset.union_subset Finset.sdiff_subset (Finset.mem_powerset.mp hQ),
            Finset.subset_union_right⟩
        · intro S hS
          have hS' := Finset.mem_filter.mp hS
          ext x
          simp only [Finset.mem_union, Finset.mem_sdiff]
          have hsub := Finset.mem_powerset.mp hS'.1
          by_cases hx : x ∈ Q <;> by_cases hy : x ∈ S <;> simp_all
          · exact hy (hS' hx)
          · exact hsub hy
        · intro S hS
          have hS' := Finset.mem_filter.mp hS
          ext x
          simp only [Finset.mem_union, Finset.mem_sdiff]
          have hsub := Finset.mem_powerset.mp hS'.1
          by_cases hx : x ∈ Q <;> by_cases hy : x ∈ S <;> simp_all
          · exact hy (hS' hx)
          · exact hsub hy
        · intro S hS
          have hS' := Finset.mem_filter.mp hS
          congr 2
          ext x
          simp only [Finset.mem_union, Finset.mem_sdiff, not_or]
          have hsub := Finset.mem_powerset.mp hS'.1
          by_cases hx : x ∈ Q <;> by_cases hy : x ∈ S <;> simp_all
          exact hsub hy
      rw [hsum, Finset.sum_filter, subset_coefficient]
      split <;> simp_all
    rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']
    simp
  · intro S Q
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun ⟨hS, hQ⟩ => ⟨⟨hS, hQ⟩, hQ.trans hS⟩, fun ⟨h, _⟩ => h⟩

/-- Weighted absolute mass of all support coefficients. -/
noncomputable def mass (q : ℝ) (f : Finset I → ℝ) : ℝ :=
  ∑ P : Finset I, q ^ P.card * |coefficient f P|

theorem mass_nonneg (q : ℝ) (hq : 0 ≤ q) (f : Finset I → ℝ) :
    0 ≤ mass q f := by
  unfold mass
  positivity

/-- Each coefficient in the product pays for all blocks visited in its two factors. -/
theorem mass_mul (q : ℝ) (hq : 1 ≤ q) (f g : Finset I → ℝ) :
    mass q (fun R => f R * g R) ≤ mass q f * mass q g := by
  have hq₀ : 0 ≤ q := le_trans zero_le_one hq
  let a := coefficient f
  let b := coefficient g
  have hc (P : Finset I) :
      coefficient (fun R => f R * g R) P =
        ∑ Q : Finset I, ∑ S : Finset I, if Q ∪ S = P then a Q * b S else 0 := by
    have he := coefficient_mul a b P
    simp only [a, b, evaluate_coefficient] at he
    exact he
  unfold mass
  simp_rw [hc]
  calc
    _ ≤ ∑ P : Finset I, ∑ Q : Finset I, ∑ S : Finset I,
        if Q ∪ S = P then q ^ (Q.card + S.card) * |a Q| * |b S| else 0 := by
      apply Finset.sum_le_sum
      intro P _
      refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro Q _
      refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro S _
      split_ifs with h
      · rw [abs_mul, mul_assoc]
        have hp : q ^ P.card ≤ q ^ (Q.card + S.card) := by
          apply pow_le_pow_right₀ hq
          rw [← h]
          exact Finset.card_union_le Q S
        calc
          _ ≤ q ^ (Q.card + S.card) * (|a Q| * |b S|) :=
            mul_le_mul_of_nonneg_right hp (by positivity)
          _ = _ := by ring
      · simp
    _ = _ := by
      rw [Finset.sum_comm, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro Q _
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      simp only [eq_comm (a := Q ∪ S), Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [pow_add]
      dsimp [a, b]
      ring

omit [Fintype I] in
theorem coefficient_add (f g : Finset I → ℝ) (P : Finset I) :
    coefficient (fun R => f R + g R) P = coefficient f P + coefficient g P := by
  unfold coefficient
  simp_rw [mul_add, Finset.sum_add_distrib]

omit [Fintype I] in
theorem coefficient_smul (a : ℝ) (f : Finset I → ℝ) (P : Finset I) :
    coefficient (fun R => a * f R) P = a * coefficient f P := by
  unfold coefficient
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro R _
  ring

theorem mass_add (q : ℝ) (hq : 0 ≤ q) (f g : Finset I → ℝ) :
    mass q (fun R => f R + g R) ≤ mass q f + mass q g := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro P _
  rw [coefficient_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)

theorem mass_smul (q a : ℝ) (f : Finset I → ℝ) :
    mass q (fun R => a * f R) = |a| * mass q f := by
  unfold mass
  simp_rw [coefficient_smul, abs_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro P _
  ring

theorem mass_zero (q : ℝ) : mass (I := I) q (fun _ => 0) = 0 := by
  simp [mass, coefficient]

theorem mass_sum {J : Type*} (q : ℝ) (hq : 0 ≤ q) (S : Finset J)
    (f : J → Finset I → ℝ) : mass q (fun R => ∑ j ∈ S, f j R) ≤ ∑ j ∈ S, mass q (f j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [mass_zero]
  | insert j S hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (mass_add q hq (f j) _).trans (add_le_add_right ih _)

omit [Fintype I] in
theorem coefficient_mask (a : ℝ) (Q P : Finset I) :
    coefficient (fun R => if Q ⊆ R then a else 0) P = if Q = P then a else 0 := by
  unfold coefficient
  have he (R : Finset I) : (-1 : ℝ) ^ (P \ R).card * (if Q ⊆ R then a else 0) =
      (if Q ⊆ R then (-1 : ℝ) ^ (P \ R).card else 0) * a := by
    split <;> simp_all
  simp_rw [he, ← Finset.sum_mul, subset_coefficient]
  split <;> simp_all

theorem mass_mask (q a : ℝ) (Q : Finset I) :
    mass q (fun R => if Q ⊆ R then a else 0) = q ^ Q.card * |a| := by
  unfold mass
  simp_rw [coefficient_mask]
  rw [Finset.sum_eq_single Q]
  · simp
  · intro P _ hp
    have h : Q ≠ P := Ne.symm hp
    simp [h]
  · simp

end Finite

end SigmaModel.ResidualWalks
