module

public import SigmaModel.Defs.Stiff.Expansion
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Polynomial bookkeeping for `GaussianFreeEnergy` (P2:L2714–2735)

Coefficient sums, the substitution of parameter zero, iterated partial derivatives and their
Leibniz rule.
-/

public section

open Finset MvPolynomial SigmaModel.Stiff

namespace SigmaModel.GaussianFreeEnergy

variable {σ κ E : Type}

theorem csum_nonneg (P : MvPolynomial σ ℝ) : 0 ≤ coefficientSum P :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem csum_eq_sum {P : MvPolynomial σ ℝ} {s : Finset (σ →₀ ℕ)} (hs : P.support ⊆ s) :
    coefficientSum P = ∑ a ∈ s, |P.coeff a| :=
  sum_subset hs fun a _ ha => by simp [notMem_support_iff.mp ha]

theorem csum_add_le (P Q : MvPolynomial σ ℝ) :
    coefficientSum (P + Q) ≤ coefficientSum P + coefficientSum Q := by
  classical
  rw [csum_eq_sum (s := P.support ∪ Q.support) support_add,
    csum_eq_sum (P := P) subset_union_left, csum_eq_sum (P := Q) subset_union_right,
    ← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  change |P.coeff a + Q.coeff a| ≤ _
  exact abs_add_le _ _

theorem csum_sum_le {β : Type*} (s : Finset β) (P : β → MvPolynomial σ ℝ) :
    coefficientSum (∑ i ∈ s, P i) ≤ ∑ i ∈ s, coefficientSum (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coefficientSum]
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (csum_add_le _ _).trans (add_le_add le_rfl ih)

theorem csum_monomial (a : σ →₀ ℕ) (c : ℝ) : coefficientSum (monomial a c) = |c| := by
  classical
  rw [csum_eq_sum (s := {a}) support_monomial_subset, sum_singleton, coeff_monomial,
    ite_eq_left rfl]

theorem csum_monomial_mul_le (a : σ →₀ ℕ) (c : ℝ) (Q : MvPolynomial σ ℝ) :
    coefficientSum (monomial a c * Q) ≤ |c| * coefficientSum Q := by
  classical
  have h : monomial a c * Q = ∑ b ∈ Q.support, monomial (a + b) (c * Q.coeff b) := by
    conv_lhs => rw [Q.as_sum]
    rw [mul_sum]
    simp only [monomial_mul_monomial]
  rw [h, coefficientSum.eq_def Q, mul_sum]
  refine (csum_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
  rw [csum_monomial, abs_mul]

theorem csum_mul_le (P Q : MvPolynomial σ ℝ) :
    coefficientSum (P * Q) ≤ coefficientSum P * coefficientSum Q := by
  have h : P * Q = ∑ a ∈ P.support, monomial a (P.coeff a) * Q := by
    conv_lhs => rw [P.as_sum]
    rw [sum_mul]
  rw [h, coefficientSum.eq_def P, sum_mul]
  exact (csum_sum_le _ _).trans (sum_le_sum fun a _ => csum_monomial_mul_le _ _ _)

/-- Iterated partial derivative; the head of the list acts last. -/
@[expose] noncomputable def dl (l : List σ) (P : MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  l.foldr (fun i R => pderiv i R) P

@[simp] theorem dl_nil (P : MvPolynomial σ ℝ) : dl [] P = P := rfl

@[simp] theorem dl_cons (i : σ) (l : List σ) (P : MvPolynomial σ ℝ) :
    dl (i :: l) P = pderiv i (dl l P) := rfl

theorem pderiv_comm' (i j : σ) (P : MvPolynomial σ ℝ) :
    pderiv i (pderiv j P) = pderiv j (pderiv i P) := by
  classical
  have h0 (a b c : σ) : pderiv a (pderiv b (X c : MvPolynomial σ ℝ)) = 0 := by
    rw [pderiv_X]
    rcases eq_or_ne c b with h | h
    · subst h
      simp
    · simp [h]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
    simp only [pderiv_mul, map_add, h0, mul_zero, add_zero, hp]
    ring

theorem dl_perm {l l' : List σ} (h : l.Perm l') (P : MvPolynomial σ ℝ) : dl l P = dl l' P := by
  have : LeftCommutative (fun (i : σ) (R : MvPolynomial σ ℝ) => pderiv i R) :=
    ⟨fun i j R => pderiv_comm' i j R⟩
  exact h.foldr_eq P

theorem dl_add (l : List σ) (P Q : MvPolynomial σ ℝ) : dl l (P + Q) = dl l P + dl l Q := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [dl_cons, ih, map_add]

theorem totalDegree_pderiv_le' (i : σ) (P : MvPolynomial σ ℝ) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  have h : pderiv i P = ∑ a ∈ P.support, pderiv i (monomial a (P.coeff a)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  rw [h]
  refine totalDegree_finsetSum_le fun a ha => ?_
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans ?_
  refine le_trans ?_ (le_totalDegree ha)
  exact Finsupp.sum_le_sum_index (h := fun _ n => n)
    (tsub_le_self : a - Finsupp.single i 1 ≤ a) (fun _ _ _ _ h => h) (fun _ _ => rfl)

theorem totalDegree_dl_le (l : List σ) (P : MvPolynomial σ ℝ) :
    (dl l P).totalDegree ≤ P.totalDegree := by
  induction l with
  | nil => rfl
  | cons i l ih => exact (totalDegree_pderiv_le' _ _).trans ih

section Leibniz

variable {m : ℕ}

/-- Derivative in the occurrences `s` of the labels `v`. -/
@[expose] noncomputable def dS (v : Fin m → σ) (s : Finset (Fin m)) (P : MvPolynomial σ ℝ) :
    MvPolynomial σ ℝ :=
  dl (s.toList.map v) P

theorem dS_empty (v : Fin m → σ) (P : MvPolynomial σ ℝ) : dS v ∅ P = P := by
  simp [dS]

theorem dS_insert (v : Fin m → σ) {a : Fin m} {s : Finset (Fin m)} (ha : a ∉ s)
    (P : MvPolynomial σ ℝ) : dS v (insert a s) P = pderiv (v a) (dS v s P) := by
  classical
  exact dl_perm ((toList_insert ha).map v) P

theorem dS_mul (v : Fin m → σ) (s : Finset (Fin m)) (P Q : MvPolynomial σ ℝ) :
    dS v s (P * Q) = ∑ u ∈ s.powerset, dS v u P * dS v (s \ u) Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dS_empty]
  | insert a s ha ih =>
    rw [dS_insert v ha, ih, map_sum, sum_powerset_insert ha, ← sum_add_distrib]
    refine sum_congr rfl fun u hu => ?_
    have hu' : u ⊆ s := mem_powerset.mp hu
    have hau : a ∉ u := fun h => ha (hu' h)
    have had : a ∉ s \ u := fun h => ha (mem_sdiff.mp h).1
    rw [insert_sdiff_of_notMem _ hau, insert_sdiff_insert,
      sdiff_insert_of_notMem ha, dS_insert v hau, dS_insert v had, pderiv_mul, add_comm]

theorem dl_ofFn (v : Fin m → σ) (P : MvPolynomial σ ℝ) :
    dl (List.ofFn v) P = dS v univ P := by
  classical
  refine dl_perm ?_ P
  rw [List.ofFn_eq_map]
  refine List.Perm.map v ?_
  refine (List.perm_ext_iff_of_nodup (List.nodup_finRange m) (nodup_toList _)).mpr ?_
  simp

end Leibniz

/-- Substitution of parameter zero. -/
@[expose] noncomputable def sub0 : MvPolynomial (κ ⊕ E) ℝ →ₐ[ℝ] MvPolynomial E ℝ :=
  aeval (Sum.elim (fun _ => 0) X)

@[simp] theorem sub0_X_inl (k : κ) : sub0 (E := E) (X (Sum.inl k)) = 0 := by simp [sub0]

@[simp] theorem sub0_X_inr (i : E) : sub0 (κ := κ) (X (Sum.inr i)) = X i := by simp [sub0]

theorem pderiv_sub0 (i : E) (P : MvPolynomial (κ ⊕ E) ℝ) :
    pderiv i (sub0 P) = sub0 (pderiv (Sum.inr i) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [sub0]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
    rcases k with k | k
    · simp [map_mul]
    · have h : sub0 (κ := κ) (E := E) (pderiv (Sum.inr i) (X (Sum.inr k))) =
          pderiv i (X k) := by
        rcases eq_or_ne k i with h | h
        · subst h
          simp
        · rw [pderiv_X_of_ne (by simpa using h), pderiv_X_of_ne h, map_zero]
      simp only [map_mul, sub0_X_inr, pderiv_mul, map_add, hp, h]

theorem totalDegree_sub0_le (P : MvPolynomial (κ ⊕ E) ℝ) :
    (sub0 P).totalDegree ≤ P.totalDegree := by
  classical
  have h : sub0 P = ∑ a ∈ P.support, sub0 (monomial a (P.coeff a)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  rw [h]
  refine totalDegree_finsetSum_le fun a ha => ?_
  refine le_trans ?_ (le_totalDegree ha)
  rw [sub0, aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_eq, totalDegree_C, zero_add, Finsupp.prod, Finsupp.sum]
  refine (totalDegree_finsetProd _ _).trans (sum_le_sum fun i _ => ?_)
  refine (totalDegree_pow _ _).trans ?_
  have h1 : (Sum.elim (fun _ : κ => (0 : MvPolynomial E ℝ)) X i).totalDegree ≤ 1 := by
    rcases i with i | i <;> simp
  simpa using Nat.mul_le_mul_left (a i) h1

theorem polynomialJet_param (P : MvPolynomial (κ ⊕ E) ℝ) (J : List κ) :
    polynomialJet P J [] = sub0 (dl (J.map Sum.inl) P) := by
  simp only [polynomialJet, List.map_nil, List.append_nil]
  rfl

theorem polynomialJet_coord (P : MvPolynomial (κ ⊕ E) ℝ) (i : E) :
    polynomialJet P [] [i] = pderiv i (sub0 P) := by
  rw [pderiv_sub0]
  rfl

end SigmaModel.GaussianFreeEnergy
