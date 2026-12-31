module

public import Phi44.Statements.Foundations.Fnd.GPPS.Currents

/-! # Removing the bonds of an exact finite assignment -/

open scoped ENNReal

namespace Phi44.Proofs.GPPSLimit

open Phi44.GPPS

/-- Set the coupling to zero at each selected edge. -/
@[expose] public noncomputable def removeCouplings {V : Type}
    (F : Finset (Edge (Option V))) (K : Edge (Option V) → NNReal) (e : Edge (Option V)) :
    NNReal := by
  classical
  exact if e ∈ F then 0 else K e

/-- Restrict a current to the selected edge coordinates. -/
@[expose] public noncomputable def selectCurrent {V : Type}
    (F : Finset (Edge (Option V))) (n : Current (Option V)) : Current (Option V) := by
  classical
  exact n.filter (· ∈ F)

private theorem current_degree_add {V : Type} (n m : Current (Option V)) (x : Option V) :
    degree (n + m) x = degree n x + degree m x := by
  classical
  unfold degree
  exact Finsupp.sum_add_index' (fun a => by split <;> rfl) (fun a b c => by split <;> simp)

private theorem sources_add {V : Type} (U : Finset V) (n m : Current (Option V)) :
    HasSources U 0 (n + m) ↔ HasSources U (fun x => degree n (some x)) m := by
  unfold HasSources
  simp only [current_degree_add, Pi.zero_apply, Nat.zero_mod]
  refine forall_congr' fun x => forall_congr' fun _ => ?_
  omega

private theorem cut_removed_on {V : Type} (U : Finset V) (ghost : Bool)
    {F : Finset (Edge (Option V))} (K : Edge (Option V) → NNReal)
    {e : Edge (Option V)} (he : e ∈ F) :
    cutCoupling (removeCouplings F K) U ghost e = 0 := by
  classical
  simp [cutCoupling, removeCouplings, he]

private theorem cut_removed_off {V : Type} (U : Finset V) (ghost : Bool)
    {F : Finset (Edge (Option V))} (K : Edge (Option V) → NNReal)
    {e : Edge (Option V)} (he : e ∉ F) :
    cutCoupling (removeCouplings F K) U ghost e = cutCoupling K U ghost e := by
  classical
  simp [cutCoupling, removeCouplings, he]

private theorem residual_weight_zero {V : Type} (g lam : ℝ) (U : Finset V) (ghost : Bool)
    (F : Finset (Edge (Option V))) (K : Edge (Option V) → NNReal)
    (A : Moment V) (m : Current (Option V)) {e : Edge (Option V)} (he : e ∈ F) (hm : m e ≠ 0) :
    currentWeight g lam U ghost (removeCouplings F K) A m = 0 := by
  classical
  have hb : bondWeight (cutCoupling (removeCouplings F K) U ghost) m = 0 := by
    refine Finsupp.prod_eq_zero_iff.mpr ⟨e, Finsupp.mem_support_iff.mpr hm, ?_⟩
    by_cases hd : e.IsDiag <;> simp [hd, cut_removed_on U ghost K he, zero_pow hm]
  simp [currentWeight, hb]

private theorem currentWeight_split {V : Type} (g lam : ℝ) (U : Finset V) (ghost : Bool)
    (F : Finset (Edge (Option V))) (K : Edge (Option V) → NNReal)
    (n m : Current (Option V)) (hn : ∀ e, n e ≠ 0 → e ∈ F) (hm : ∀ e ∈ F, m e = 0) :
    currentWeight g lam U ghost K 0 (n + m) =
      bondWeight (cutCoupling K U ghost) n *
        currentWeight g lam U ghost (removeCouplings F K) (fun x => degree n (some x)) m := by
  classical
  have hd : Disjoint n.support m.support :=
    Finset.disjoint_left.mpr fun e hn' hm' => (Finsupp.mem_support_iff.mp hm')
      (hm e (hn e (Finsupp.mem_support_iff.mp hn')))
  have hb :
      bondWeight (cutCoupling K U ghost) (n + m) =
        bondWeight (cutCoupling K U ghost) n *
          bondWeight (cutCoupling (removeCouplings F K) U ghost) m := by
    unfold bondWeight
    rw [Finsupp.prod_add_index_of_disjoint hd]
    congr 1
    apply Finset.prod_congr rfl
    intro e he
    dsimp only
    rw [cut_removed_off U ghost K (fun he' => (Finsupp.mem_support_iff.mp he) (hm e he'))]
  unfold currentWeight
  rw [sources_add]
  split
  · simp only [hb, current_degree_add, Pi.zero_apply, add_zero, mul_assoc]
    simp_rw [add_comm (degree n (some _))]
  · rw [mul_zero]

/-- The sum over an exact assignment equals the selected bond factors
times the current mass with the selected bonds removed. The insertion at
each site is the full assigned degree, including odd values. -/
public theorem exact_assignment_weight {V : Type} (g lam : ℝ) (U : Finset V) (ghost : Bool)
    (F : Finset (Edge (Option V))) (K : Edge (Option V) → NNReal)
    (n : Current (Option V)) (hn : ∀ e, n e ≠ 0 → e ∈ F) :
    (∑' m : {m : Current (Option V) // selectCurrent F m = n},
      currentWeight g lam U ghost K 0 m.val) =
      bondWeight (cutCoupling K U ghost) n *
        currentMass g lam U ghost (removeCouplings F K) (fun x => degree n (some x)) := by
  classical
  let T := {m : Current (Option V) | ∀ e ∈ F, m e = 0}
  let R := {m : Current (Option V) | selectCurrent F m = n}
  have hn0 (e : Edge (Option V)) (h : e ∉ F) : n e = 0 := by
    by_contra hn'
    exact h (hn e hn')
  let B : T ≃ R :=
    { toFun := fun m => ⟨n + m.val, by
        ext e
        change (n + m.val).filter (· ∈ F) e = n e
        by_cases he : e ∈ F
        · rw [Finsupp.filter_apply_pos _ _ he, Finsupp.add_apply, m.property e he, add_zero]
        · rw [Finsupp.filter_apply_neg _ _ he, hn0 e he]⟩
      invFun := fun m => ⟨m.val.filter (· ∉ F), fun e he => Finsupp.filter_apply_neg _ _ (not_not.mpr he)⟩
      left_inv := fun m => by
        apply Subtype.ext
        ext e
        change (n + m.val).filter (· ∉ F) e = m.val e
        by_cases he : e ∈ F
        · rw [Finsupp.filter_apply, ite_eq_right (not_not.mpr he), m.property e he]
        · rw [Finsupp.filter_apply, ite_eq_left he, Finsupp.add_apply, hn0 e he, zero_add]
      right_inv := fun m => by
        apply Subtype.ext
        change n + m.val.filter (· ∉ F) = m.val
        rw [← m.property]
        exact Finsupp.filter_add_filter_not m.val (· ∈ F) }
  change (∑' m : R, currentWeight g lam U ghost K 0 m.val) = _
  rw [← B.tsum_eq]
  have hsplit (m : T) : currentWeight g lam U ghost K 0 (B m).val =
      bondWeight (cutCoupling K U ghost) n *
        currentWeight g lam U ghost (removeCouplings F K) (fun x => degree n (some x)) m.val :=
    currentWeight_split g lam U ghost F K n m.val hn m.property
  simp_rw [hsplit, ENNReal.tsum_mul_left]
  congr 1
  unfold currentMass
  rw [tsum_subtype]
  apply tsum_congr
  intro m
  by_cases h : m ∈ T
  · exact Set.indicator_of_mem h _
  · rw [Set.indicator_of_notMem h]
    have hn' : ¬ ∀ e ∈ F, m e = 0 := h
    obtain ⟨e, he, hm⟩ := not_forall.mp hn' |>.imp fun _ h' => not_imp.mp h'
    exact (residual_weight_zero g lam U ghost F K _ m he hm).symm

end Phi44.Proofs.GPPSLimit
