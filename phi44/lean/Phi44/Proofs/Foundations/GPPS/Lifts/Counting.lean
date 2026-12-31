module

public import Phi44.Statements.Foundations.Fnd.GPPS.Ising
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Labeling the parallel copies of an exterior bond -/

open Finset
open scoped ENNReal

namespace Phi44.Proofs.GPPS.Lifts

variable {X : Type} [Fintype X]

/-- The histogram of a word records the number of copies of each edge. -/
@[expose] public noncomputable def histogram {k : ℕ} (f : Fin k → X) (x : X) : ℕ := by
  classical
  exact (univ.filter fun j => f j = x).card

public theorem histogram_total {k : ℕ} (f : Fin k → X) : ∑ x, histogram f x = k := by
  classical
  have h := (card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ)
    fun _ _ => mem_univ _).symm
  simpa only [card_univ, Fintype.card_fin, histogram] using h

/-- All assignments of multiplicities in a fiber of a projected current. -/
public abbrev Allocation (X : Type) [Fintype X] (k : ℕ) :=
  {q : X → ℕ // ∑ x, q x = k}

@[expose] public noncomputable def allocation {k : ℕ} (f : Fin k → X) : Allocation X k :=
  ⟨histogram f, histogram_total f⟩

public theorem allocation_finite (k : ℕ) : Finite (Allocation X k) := by
  classical
  have hb (q : Allocation X k) (x : X) : q.val x ≤ k := by
    exact (single_le_sum (f := q.val) (fun _ _ => Nat.zero_le _) (mem_univ x)).trans_eq q.property
  exact Finite.of_injective (fun q : Allocation X k => fun x : X =>
    (⟨q.val x, Nat.lt_succ_of_le (hb q x)⟩ : Fin (k + 1))) (by
      intro q r he
      apply Subtype.ext
      funext x
      exact congrArg Fin.val (congrFun he x))

private noncomputable def fiberLabel {k : ℕ} {q : Allocation X k}
    (f : {f : Fin k → X // allocation f = q}) (x : X) :
    {j : Fin k // f.val j = x} ≃ Fin (q.val x) := by
  classical
  apply Fintype.equivFinOfCardEq
  rw [Fintype.card_subtype]
  exact congrArg (fun q : Allocation X k => q.val x) f.property

private noncomputable def labelEquiv {k : ℕ} (q : Allocation X k) :
    (Σ f : {f : Fin k → X // allocation f = q},
      (x : X) → ({j : Fin k // f.val j = x} ≃ Fin (q.val x))) ≃
      (Fin k ≃ Σ x : X, Fin (q.val x)) := by
  classical
  let atSite (x : X) : {s : (Σ x : X, Fin (q.val x)) // s.1 = x} ≃ Fin (q.val x) :=
    { toFun := fun ⟨⟨y, i⟩, h⟩ => h ▸ i
      invFun := fun i => ⟨⟨x, i⟩, rfl⟩
      left_inv := by rintro ⟨⟨y, i⟩, rfl⟩; rfl
      right_inv := fun _ => rfl }
  let pull (e : Fin k ≃ Σ x : X, Fin (q.val x)) (x : X) :
      {j : Fin k // (e j).1 = x} ≃ Fin (q.val x) :=
    (Equiv.subtypeEquiv e fun _ => Iff.rfl).trans (atSite x)
  let word (e : Fin k ≃ Σ x : X, Fin (q.val x)) :
      {f : Fin k → X // allocation f = q} :=
    ⟨fun j => (e j).1, by
      apply Subtype.ext
      funext x
      simpa only [Fintype.card_subtype, Fintype.card_fin, allocation, histogram] using
        Fintype.card_congr (pull e x)⟩
  refine
    { toFun := fun ⟨f, L⟩ => (Equiv.sigmaFiberEquiv f.val).symm.trans (Equiv.sigmaCongrRight L)
      invFun := fun e => ⟨word e, pull e⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨⟨f, hf⟩, L⟩
    refine Sigma.ext ?_ ?_
    · apply Subtype.ext
      funext j
      rfl
    apply heq_of_eq
    funext x
    apply Equiv.ext
    rintro ⟨j, hj⟩
    change f j = x at hj
    subst x
    rfl
  · intro e
    apply Equiv.ext
    intro j
    change ⟨(e j).1, (atSite (e j).1) ⟨e j, rfl⟩⟩ = e j
    cases e j
    rfl

private theorem fiber_card_mul {k : ℕ} (q : Allocation X k) :
    (Nat.card {f : Fin k → X // allocation f = q}) *
      ∏ x, (q.val x).factorial = k.factorial := by
  classical
  let E := labelEquiv q
  let T := {f : Fin k → X // allocation f = q}
  let P (f : T) := (x : X) → ({j : Fin k // f.val j = x} ≃ Fin (q.val x))
  have hc : Fintype.card (Σ x : X, Fin (q.val x)) = k := by
    simp [Fintype.card_sigma, q.property]
  let e := (Fintype.equivFinOfCardEq hc).symm
  have hcard := Fintype.card_congr E
  rw [Fintype.card_equiv e, Fintype.card_fin, Fintype.card_sigma] at hcard
  have hf (f : T) : Fintype.card (P f) = ∏ x, (q.val x).factorial := by
    rw [Fintype.card_pi]
    apply Finset.prod_congr rfl
    intro x _
    rw [Fintype.card_equiv (fiberLabel f x)]
    congr 1
    exact (Fintype.card_congr (fiberLabel f x)).trans (Fintype.card_fin _)
  change Nat.card T * _ = _
  rw [Nat.card_eq_fintype_card]
  simpa [hf, nsmul_eq_mul] using
    (show (∑ f : T, Fintype.card (P f)) = _ from hcard)

private theorem histogram_factor {k : ℕ} (q : Allocation X k) (c : ℝ≥0∞) :
    (Nat.card {f : Fin k → X // allocation f = q} : ℝ≥0∞) *
      (c ^ k / (k.factorial : ℝ≥0∞)) =
      ∏ x, c ^ q.val x / ((q.val x).factorial : ℝ≥0∞) := by
  let D : ℝ≥0∞ := ∏ x, ((q.val x).factorial : ℝ≥0∞)
  let L : ℝ≥0∞ := (Nat.card {f : Fin k → X // allocation f = q} : ℝ≥0∞)
  have he : L * D = (k.factorial : ℝ≥0∞) := by
    simpa only [Nat.cast_mul, Nat.cast_prod, L, D] using
      congrArg (fun n : ℕ => (n : ℝ≥0∞)) (fiber_card_mul q)
  have hL₀ : L ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at he
    exact (Nat.factorial_ne_zero _) (by exact_mod_cast he.symm)
  have hLfin : L ≠ ⊤ := by simp [L]
  have hprod : (∏ x, c ^ q.val x / ((q.val x).factorial : ℝ≥0∞)) = c ^ k / D := by
    rw [div_eq_mul_inv, ENNReal.prod_inv_distrib (fun _ _ _ _ _ => Or.inr (by simp))]
    simp only [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, q.property]
  rw [hprod, ← he]
  change L * (c ^ k / (L * D)) = _
  rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hL₀) (Or.inl hLfin), ← mul_assoc,
    mul_right_comm L, ENNReal.mul_inv_cancel_left hL₀ hLfin]
  rw [div_eq_mul_inv, mul_comm]

/-- A bundle of k labeled copies carries the factor c^k/k!, even when several
copies choose the same microscopic bond. -/
public theorem sum_labeled_bond {k : ℕ} (c : ℝ≥0∞) (F : Allocation X k → ℝ≥0∞) :
    (∑' q : Allocation X k,
      (∏ x, c ^ q.val x / ((q.val x).factorial : ℝ≥0∞)) * F q) =
      (c ^ k / (k.factorial : ℝ≥0∞)) * ∑ f : Fin k → X, F (allocation f) := by
  classical
  let : Finite (Allocation X k) := allocation_finite k
  let : Fintype (Allocation X k) := Fintype.ofFinite _
  rw [tsum_fintype, ← Fintype.sum_fiberwise allocation (fun f => F (allocation f))]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [← histogram_factor q c]
  have hs : (∑ f : {f : Fin k → X // allocation f = q}, F (allocation f.val)) =
      (Nat.card {f : Fin k → X // allocation f = q} : ℝ≥0∞) * F q := by
    simp only [show ∀ f : {f : Fin k → X // allocation f = q}, allocation f.val = q from fun f => f.property, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Nat.card_eq_fintype_card]
  rw [hs]
  ring

end Phi44.Proofs.GPPS.Lifts
