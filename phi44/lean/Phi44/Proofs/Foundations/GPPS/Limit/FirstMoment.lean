module

public import Phi44.Statements.Foundations.Fnd.GPPS.Currents

/-! # A one-bond first moment of the finite current

Deleting one copy of the selected bond ties the expected endpoint count
to a two-spin moment. This is the bound needed for the truncation in
GPPS Lemma 5.3 and Proposition 5.2.
-/

open scoped ENNReal NNReal

namespace Phi44.Proofs.GPPSLimit

open Phi44.GPPS

private theorem degree_add {V : Type} (n m : Current (Option V)) (x : Option V) :
    degree (n + m) x = degree n x + degree m x := by
  classical
  unfold degree
  exact Finsupp.sum_add_index' (fun a => by split <;> rfl) (fun a b c => by split <;> simp)

private theorem bondWeight_succ {V : Type} (K : Edge V → ℝ≥0) (e : Edge V)
    (he : ¬ e.IsDiag) (m : Current V) :
    ((m e + 1 : ℕ) : ℝ≥0∞) * bondWeight K (m + Finsupp.single e 1) =
      (K e : ℝ≥0∞) * bondWeight K m := by
  classical
  let w (e : Edge V) (k : ℕ) : ℝ≥0∞ :=
    if k = 0 then 1 else if e.IsDiag then 0 else (K e : ℝ≥0∞) ^ k / (k.factorial : ℝ≥0∞)
  have hw (m : Current V) : bondWeight K m = m.prod w := by
    unfold bondWeight Finsupp.prod
    exact Finset.prod_congr rfl fun e he => by simp only [w, Finsupp.mem_support_iff.mp he, ite_false]
  have herase : (m + Finsupp.single e 1).erase e = m.erase e := by
    ext f
    by_cases h : f = e
    · subst f
      simp only [Finsupp.erase_same]
    · simp [Finsupp.erase_ne h]
  have hval : (m + Finsupp.single e 1 : Current V) e = m e + 1 := by simp
  rw [hw, hw, ← Finsupp.mul_prod_erase' (m + Finsupp.single e 1) e w (by simp [w]),
    ← Finsupp.mul_prod_erase' m e w (by simp [w]), hval, herase, ← mul_assoc, ← mul_assoc]
  congr 1
  have hw' (k : ℕ) : w e k = (K e : ℝ≥0∞) ^ k / (k.factorial : ℝ≥0∞) := by
    by_cases hk : k = 0 <;> simp [w, he, hk]
  rw [hw', hw', Nat.factorial_succ, Nat.cast_mul, pow_succ, ← mul_div_assoc,
    ENNReal.mul_div_mul_left _ _ (by simp) (ENNReal.natCast_ne_top _),
    mul_comm ((K e : ℝ≥0∞) ^ m e), mul_div_assoc]

private theorem weighted_successor {V : Type} (g lam : ℝ) (U : Finset V) (ghost : Bool)
    (K : Edge (Option V) → ℝ≥0) (e : Edge (Option V)) (he : ¬ e.IsDiag)
    (m : Current (Option V)) :
    ((m e + 1 : ℕ) : ℝ≥0∞) * currentWeight g lam U ghost K 0 (m + Finsupp.single e 1) =
      (cutCoupling K U ghost e : ℝ≥0∞) *
        currentWeight g lam U ghost K (fun x => degree (Finsupp.single e 1) (some x)) m := by
  classical
  let A (x : V) := degree (Finsupp.single e 1) (some x)
  have hsrc : HasSources U 0 (m + Finsupp.single e 1) ↔ HasSources U A m := by
    simp only [HasSources, Pi.zero_apply, Nat.zero_mod, degree_add, A]
    refine forall_congr' fun x => forall_congr' fun _ => ?_
    omega
  unfold currentWeight
  rw [hsrc]
  split
  · simp only [degree_add, Pi.zero_apply, add_zero, ← mul_assoc]
    rw [bondWeight_succ _ _ he]
  · simp only [mul_zero]

/-- Summing the multiplicity at a fixed ordinary non-diagonal bond in the
unnormalized sourceless current is a current mass with its endpoints
inserted as sources. -/
public theorem edge_current_first_moment {V : Type} (g lam : ℝ) (U : Finset V) (ghost : Bool)
    (K : Edge (Option V) → ℝ≥0) (e : Edge (Option V)) (he : ¬ e.IsDiag) :
    (∑' m, (m e : ℝ≥0∞) * currentWeight g lam U ghost K 0 m) =
      (cutCoupling K U ghost e : ℝ≥0∞) *
        currentMass g lam U ghost K (fun x => degree (Finsupp.single e 1) (some x)) := by
  classical
  let T := {m : Current (Option V) | m e ≠ 0}
  let f (m : Current (Option V)) := (m e : ℝ≥0∞) * currentWeight g lam U ghost K 0 m
  have hT : (∑' m : T, f m.val) = ∑' m, f m := by
    rw [tsum_subtype]
    apply tsum_congr fun m => ?_
    by_cases h : m ∈ T
    · exact Set.indicator_of_mem h _
    · rw [Set.indicator_of_notMem h]
      have h' : m e = 0 := not_not.mp h
      simp [f, h']
  let B : Current (Option V) ≃ T :=
    { toFun := fun m => ⟨m + Finsupp.single e 1, by simp [T]⟩
      invFun := fun m => m.val.update e (m.val e - 1)
      left_inv := fun m => by
        ext a
        by_cases h : a = e
        · subst a
          simp [Finsupp.update_apply]
        · simp [Finsupp.update_apply, Finsupp.single_eq_of_ne h, h]
      right_inv := fun m => by
        apply Subtype.ext
        ext a
        by_cases h : a = e
        · subst a
          have hm : m.val e ≠ 0 := m.property
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.update_apply, ite_true, Finsupp.single_eq_same]
          omega
        · simp [Finsupp.single_eq_of_ne h, h] }
  change (∑' m, f m) = _
  rw [← hT, ← B.tsum_eq]
  have hB (m : Current (Option V)) : f (B m).val = (cutCoupling K U ghost e : ℝ≥0∞) *
      currentWeight g lam U ghost K (fun x => degree (Finsupp.single e 1) (some x)) m := by
    unfold f
    change (((m + Finsupp.single e 1 : Current (Option V)) e : ℕ) : ℝ≥0∞) *
      currentWeight g lam U ghost K 0 (m + Finsupp.single e 1) = _
    simpa only [Finsupp.add_apply, Finsupp.single_eq_same] using weighted_successor g lam U ghost K e he m
  simp only [hB, ENNReal.tsum_mul_left, currentMass]

end Phi44.Proofs.GPPSLimit
