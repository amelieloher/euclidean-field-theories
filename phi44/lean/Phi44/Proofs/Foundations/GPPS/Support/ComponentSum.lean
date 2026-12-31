module

public import Phi44.Proofs.Foundations.GPPS.Support.ComplementLaw
public import Phi44.Proofs.Foundations.GPPS.Support.CompactComparison
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Summing the explored-component identity over good cuts

The component of the first mark determines the unique contributing cut.
A test of the complement law can therefore be integrated separately for
every good cut.
-/

open scoped ENNReal NNReal

namespace Phi44.Proofs.GPPSSupport

open GPPS

public theorem sum_componentEventMass_eq {g lam : ℝ} {N : ℕ}
    (J : Finset (Finset (Fin N))) (x : Fin N) (S : Finset (Fin N)) :
    (∑ A ∈ J, componentEventMass A x S ∅ (blockCoupling g lam N) (fun _ => 1)) =
      doubleEventMass g lam N S ∅ (fun q => component (q.1 + q.2) x ∈ J) := by
  classical
  let w := pairWeight S ∅ (blockCoupling g lam N)
  let f (A : Finset (Fin N)) (q : CurrentPair (Fin N)) :=
    if component (q.1 + q.2) x = A then w q else 0
  have hsum (I : Finset (Finset (Fin N))) :
      (∑ A ∈ I, componentEventMass A x S ∅ (blockCoupling g lam N) (fun _ => 1)) =
        ∑' q, ∑ A ∈ I, f A q := by
    induction I using Finset.induction_on with
    | empty => simp
    | insert A I hA ih =>
      simp only [Finset.sum_insert hA, ENNReal.tsum_add, ih]
      congr 1
      unfold componentEventMass
      refine tsum_congr fun q => ?_
      by_cases h : component (q.1 + q.2) x = A <;> simp [h, f, w]
  rw [hsum, doubleEventMass]
  apply tsum_congr
  intro q
  let A := component (q.1 + q.2) x
  by_cases hA : A ∈ J
  · rw [Finset.sum_eq_single A (fun B _ hB => ite_eq_right (Ne.symm hB))
      (fun he => (he hA).elim)]
    simp [A, w, pairWeight, hA]
  · have hz : (∑ B ∈ J, f B q) = 0 := by
      exact Finset.sum_eq_zero fun B hB =>
        show f B q = 0 from ite_eq_right (fun (he : A = B) => hA (he.symm ▸ hB))
    rw [hz]
    simp [A, hA]

public theorem sum_componentEventMass_le {g lam : ℝ} {N : ℕ}
    (J : Finset (Finset (Fin N))) (x : Fin N) (S : Finset (Fin N))
    (F : (A : Finset (Fin N)) → CurrentPair (Fin (Fintype.card (Fin N) - A.card)) → ℝ≥0∞)
    (E : CurrentPair (Fin N) → Prop)
    (hF : ∀ A ∈ J, ∀ q, F A q ≤ 1)
    (hE : ∀ A ∈ J, ∀ q : CurrentPair (Fin N), component (q.1 + q.2) x = A →
      F A (restrictPair (complementEmbedding A) q) ≠ 0 → E q) :
    (∑ A ∈ J, componentEventMass A x S ∅ (blockCoupling g lam N) (F A)) ≤
      doubleEventMass g lam N S ∅ E := by
  classical
  let w := pairWeight S ∅ (blockCoupling g lam N)
  let f (A : Finset (Fin N)) (q : CurrentPair (Fin N)) :=
    if component (q.1 + q.2) x = A then w q * F A (restrictPair (complementEmbedding A) q) else 0
  have hsum (I : Finset (Finset (Fin N))) :
      (∑ A ∈ I, componentEventMass A x S ∅ (blockCoupling g lam N) (F A)) =
        ∑' q, ∑ A ∈ I, f A q := by
    induction I using Finset.induction_on with
    | empty => simp
    | insert A I hA ih =>
      simp only [Finset.sum_insert hA, ENNReal.tsum_add, ih]
      congr 1

  rw [hsum, doubleEventMass]
  apply ENNReal.tsum_le_tsum
  intro q
  let A := component (q.1 + q.2) x
  by_cases hA : A ∈ J
  · rw [Finset.sum_eq_single A (fun B _ hB => ite_eq_right (Ne.symm hB))
      (fun he => (he hA).elim)]
    change f A q ≤ (if E q then w q else 0)
    rw [show f A q = w q * F A (restrictPair (complementEmbedding A) q) from ite_eq_left rfl]
    by_cases hq : E q
    · rw [ite_eq_left hq]
      exact mul_le_of_le_one_right' (hF A hA (restrictPair (complementEmbedding A) q))
    · have h : F A (restrictPair (complementEmbedding A) q) = 0 := by
        by_contra hn
        exact hq (hE A hA q rfl hn)
      rw [h, mul_zero, ite_eq_right hq]
  · have hz : (∑ B ∈ J, f B q) = 0 := by
      exact Finset.sum_eq_zero fun B hB =>
        show f B q = 0 from ite_eq_right (fun (he : A = B) => hA (he.symm ▸ hB))
    rw [hz]
    exact zero_le

end Phi44.Proofs.GPPSSupport
