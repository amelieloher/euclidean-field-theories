module

public import Phi44.Proofs.Foundations.GPPS.Switch.PlacedGraph
public import Phi44.Proofs.Foundations.GPPS.Switch.PlacementCount
import all Phi44.Proofs.Foundations.GPPS.Switch.PortPlacement
import all Phi44.Proofs.Foundations.GPPS.Switch.Marks
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # The collision-free proportion among exterior words -/

open Filter
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.GPPS.Switch

open Phi44.GPPS Phi44.Proofs.GPPS.Lifts

variable {V : Type} [Encodable V] {U : Finset V} {ghost : Bool} {N : ℕ}
    {n m : Current (Option V)} {A B : Moment V}

private def markShift (N o k : ℕ) (h : o + k ≤ N) : Fin k ↪ Fin N :=
  ⟨fun i => ⟨o + i.val, by have := i.isLt; omega⟩,
    fun _ _ he => Fin.ext (Nat.add_left_cancel (congrArg (fun (i : Fin N) => i.val) he))⟩

private theorem markShift_range {N o k : ℕ} (h : o + k ≤ N) (i : Fin N) :
    i ∈ blockMarks N o k ↔ ∃ j, markShift N o k h j = i := by
  simp only [blockMarks, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hi
    exact ⟨⟨i.val - o, by omega⟩, Fin.ext (Nat.add_sub_of_le hi.1)⟩
  · rintro ⟨j, rfl⟩
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt _⟩

private noncomputable def siteEquiv {n' : Current (Option V)}
    (hn' : Supported U ghost n') (D : Moment V) (x : U) :
    {a // a ∈ portList U n' D x} ≃ Fin (degree n' (some x.val)) ⊕ Fin (D x) :=
  (endpointPortEquiv hn' D x).trans (Equiv.sumCongr (portsEquiv hn' x.val) (Equiv.refl _))

private theorem placedPort_eq {n' : Current (Option V)} (hn' : Supported U ghost n')
    (O D : Moment V) (hN : ∀ x ∈ U, O x + D x ≤ N) (w : Words N n') (x : U) :
    placedPort hn' O D hN w x =
      (Sum.elim (wordEquiv hn' w x) (markShift N (O x) (D x) (hN x x.property))) ∘
        siteEquiv hn' D x := by
  funext a
  obtain ⟨b | i, rfl⟩ := (endpointPortEquiv hn' D x).symm.surjective a
  · rw [placedPort_on_endpoint]
    simp [siteEquiv, wordEquiv_ports]
  · unfold placedPort
    rw [Equiv.apply_symm_apply]
    change (markShift N _ _ (hN x x.property)) i = _
    simp [siteEquiv]

/-- Good exterior words are exactly the injective labellings of each colour's
ports. -/
public theorem good_assignment_iff_placed {n' : Current (Option V)}
    (hn' : Supported U ghost n') (O D : Moment V) (hN : ∀ x ∈ U, O x + D x ≤ N) (w : Words N n')
    (x : U) :
    GoodAssignment (blockMarks N (O x) (D x)) (wordEquiv hn' w x) ↔
      Function.Injective (placedPort hn' O D hN w x) := by
  rw [placedPort_eq, (siteEquiv hn' D x).injective_comp]
  exact (injective_sum_good_iff _ _ _ (markShift_range (hN x x.property))).symm

/-- Safe exterior words give disjoint microscopic placements for all the
ports of the two colours. -/
public theorem safe_assignment_iff_placed (hn : Supported U ghost n) (hm : Supported U ghost m)
    (hN : ∀ x ∈ U, A x + B x ≤ N) (w : Words N n) (z : Words N m) (x : U)
    (hA : ∀ x ∈ U, (0 : Moment V) x + A x ≤ N) :
    SafeAssignment (blockMarks N 0 (A x)) (blockMarks N (A x) (B x))
      (wordEquiv hn w x) (wordEquiv hm z x) ↔
      Function.Injective (Sum.elim (placedPort hn 0 A hA w x) (placedPort hm A B hN z x)) := by
  rw [placedPort_eq, placedPort_eq]
  let e := Equiv.sumCongr (siteEquiv hn A x) (siteEquiv hm B x)
  have he : Sum.elim
        (Sum.elim (wordEquiv hn w x) (markShift N 0 (A x) (hA x x.property)) ∘ siteEquiv hn A x)
        (Sum.elim (wordEquiv hm z x) (markShift N (A x) (B x) (hN x x.property)) ∘ siteEquiv hm B x) =
      (Sum.elim (Sum.elim (wordEquiv hn w x) (markShift N 0 (A x) (hA x x.property)))
        (Sum.elim (wordEquiv hm z x) (markShift N (A x) (B x) (hN x x.property)))) ∘ e := by
    funext a
    cases a <;> rfl
  simp only [Pi.zero_apply] at *
  rw [he, e.injective_comp]
  refine (injective_double_sum_iff _ _ _ _ _ _ (fun i j hh => ?_)
    (markShift_range _) (markShift_range _)).symm
  have hh' := congrArg Fin.val hh
  change 0 + i.val = A x + j.val at hh'
  omega

private noncomputable def safeWordsEquiv (hn : Supported U ghost n) (hm : Supported U ghost m) :
    {p : Words N n × Words N m // ∀ x : U,
      SafeAssignment (blockMarks N 0 (A x)) (blockMarks N (A x) (B x))
        (wordEquiv hn p.1 x) (wordEquiv hm p.2 x)} ≃
      ((x : U) → {p : (Fin (degree n (some x.val)) → Fin N) × (Fin (degree m (some x.val)) → Fin N) //
        SafeAssignment (blockMarks N 0 (A x)) (blockMarks N (A x) (B x)) p.1 p.2}) := by
  let e : (((x : U) → Fin (degree n (some x.val)) → Fin N) ×
      ((x : U) → Fin (degree m (some x.val)) → Fin N)) ≃
      ((x : U) → (Fin (degree n (some x.val)) → Fin N) × (Fin (degree m (some x.val)) → Fin N)) :=
    ⟨fun p x => (p.1 x, p.2 x), fun p => (fun x => (p x).1, fun x => (p x).2),
      fun _ => rfl, fun _ => rfl⟩
  let h (x : U) (p : (Fin (degree n (some x.val)) → Fin N) × (Fin (degree m (some x.val)) → Fin N)) :=
    SafeAssignment (blockMarks N 0 (A x)) (blockMarks N (A x) (B x)) p.1 p.2
  exact (((Equiv.prodCongr (wordEquiv hn) (wordEquiv hm)).trans e).subtypeEquiv
    (q := fun p => ∀ x, h x (p x)) (fun _ => Iff.rfl)).trans Equiv.subtypePiEquivPi

private noncomputable def goodWordsEquiv {n' : Current (Option V)} (hn' : Supported U ghost n')
    (O D : Moment V) :
    {w : Words N n' // ∀ x : U,
      GoodAssignment (blockMarks N (O x) (D x)) (wordEquiv hn' w x)} ≃
      ((x : U) → {p : Fin (degree n' (some x.val)) → Fin N //
        GoodAssignment (blockMarks N (O x) (D x)) p}) :=
  ((wordEquiv hn').subtypeEquiv (fun _ => Iff.rfl)).trans Equiv.subtypePiEquivPi

omit [Encodable V] in
/-- The good word count separates across sites. -/
public theorem card_good_words {n' : Current (Option V)} (hn' : Supported U ghost n')
    (O D : Moment V) (hN : ∀ x ∈ U, O x + D x ≤ N) :
    Nat.card {w : Words N n' // ∀ x : U,
      GoodAssignment (blockMarks N (O x) (D x)) (wordEquiv hn' w x)} =
      ∏ x : U, (N - D x).descFactorial (degree n' (some x.val)) := by
  classical
  rw [Nat.card_congr (goodWordsEquiv hn' O D)]
  rw [Nat.card_eq_fintype_card, Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro x _
  rw [← Nat.card_eq_fintype_card, card_good_assignment, card_blockMarks (hN x x.property)]
  simp

omit [Encodable V] in
/-- The safe word count uses the combined number of endpoints and marks
at every block. -/
public theorem card_safe_words (hn : Supported U ghost n) (hm : Supported U ghost m)
    (hN : ∀ x ∈ U, A x + B x ≤ N) :
    Nat.card {p : Words N n × Words N m // ∀ x : U,
      SafeAssignment (blockMarks N 0 (A x)) (blockMarks N (A x) (B x))
        (wordEquiv hn p.1 x) (wordEquiv hm p.2 x)} =
      ∏ x : U, (N - (A x + B x)).descFactorial (degree n (some x.val) + degree m (some x.val)) := by
  classical
  rw [Nat.card_congr (safeWordsEquiv (A := A) (B := B) hn hm)]
  rw [Nat.card_eq_fintype_card, Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro x _
  have hdis : Disjoint (blockMarks N 0 (A x)) (blockMarks N (A x) (B x)) := by
    refine Finset.disjoint_left.mpr fun i hi hj => ?_
    have hi' := (Finset.mem_filter.mp hi).2.2
    have hj' := (Finset.mem_filter.mp hj).2.1
    omega
  have hx : 0 + A x ≤ N := by have := hN x x.property; omega
  rw [← Nat.card_eq_fintype_card, card_safe_assignment _ _ hdis, card_blockMarks hx,
    card_blockMarks (hN x x.property)]
  simp

end Phi44.Proofs.GPPS.Switch
