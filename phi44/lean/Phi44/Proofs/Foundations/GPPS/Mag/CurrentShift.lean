module

public import Phi44.Statements.Foundations.Fnd.GPPS.Currents
import all Phi44.Proofs.Foundations.GPPS.Cluster.Weight
import Phi44.Proofs.Foundations.GPPS.Limit.FiniteLaw

/-! # A comparison for absorbing the source parity along a fixed walk -/

open MeasureTheory
open scoped ENNReal NNReal

namespace Phi44.Proofs.GPPSMag

open Phi44.GPPS

private noncomputable def factor {V : Type} (K : Edge V → ℝ≥0)
    (e : Edge V) (k : ℕ) : ℝ≥0∞ := by
  classical
  exact if k = 0 then 1 else if e.IsDiag then 0 else (K e : ℝ≥0∞) ^ k / k.factorial

private theorem bondWeight_as_prod {V : Type} (K : Edge V → ℝ≥0)
    (n : Current V) {F : Finset (Edge V)} (hn : n.support ⊆ F) :
    bondWeight K n = ∏ e ∈ F, factor K e (n e) := by
  classical
  rw [← Finsupp.prod_of_support_subset n hn (factor K) (by simp [factor])]
  unfold bondWeight Finsupp.prod
  exact Finset.prod_congr rfl fun e he => by simp [factor, Finsupp.mem_support_iff.mp he]

private theorem factor_lower {V : Type} (K : Edge V → ℝ≥0)
    (e : Edge V) (hd : ¬ e.IsDiag) (hK : 1 ≤ K e)
    (j k M : ℕ) (hjk : j + k ≤ M) :
    ((M.factorial : ℝ≥0∞)⁻¹) * factor K e j ≤ factor K e (j + k) := by
  classical
  have he (t : ℕ) : factor K e t = (K e : ℝ≥0∞) ^ t / (t.factorial : ℝ≥0∞) := by
    cases t <;> simp [factor, hd]
  rw [he, he, pow_add, div_eq_mul_inv, div_eq_mul_inv]
  calc
    _ = (K e : ℝ≥0∞) ^ j * ((j.factorial : ℝ≥0∞)⁻¹ * (M.factorial : ℝ≥0∞)⁻¹) := by simp only [mul_assoc, mul_comm]
    _ ≤ (K e : ℝ≥0∞) ^ j * ((K e : ℝ≥0∞) ^ k * (((j + k).factorial : ℝ≥0∞)⁻¹)) := by
      apply mul_le_mul_right
      apply mul_le_mul'
      · have hk : (1 : ℝ≥0∞) ≤ K e := by exact_mod_cast hK
        exact (ENNReal.inv_le_one.mpr (by exact_mod_cast Nat.factorial_pos j)).trans (one_le_pow₀ hk)
      · exact ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.factorial_le hjk)
    _ = _ := by simp only [mul_assoc]

private theorem bondWeight_shift_lower {V : Type} (K : Edge V → ℝ≥0)
    (n d : Current V) (M : ℕ)
    (hd : ∀ e ∈ d.support, ¬ e.IsDiag ∧ 1 ≤ K e ∧ n e + d e ≤ M) :
    ((M.factorial : ℝ≥0∞)⁻¹) ^ d.support.card * bondWeight K n ≤ bondWeight K (n + d) := by
  classical
  let F := n.support ∪ d.support
  let a := (M.factorial : ℝ≥0∞)⁻¹
  have hp : ∏ e ∈ F, (if e ∈ d.support then a else 1) = a ^ d.support.card := by
    rw [← Finset.prod_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr Finset.subset_union_right, Finset.prod_const]
  rw [bondWeight_as_prod K n (F := F) Finset.subset_union_left,
    bondWeight_as_prod K (n + d) (F := F) Finsupp.support_add, ← hp, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun e _ => ?_
  by_cases he : e ∈ d.support
  · rw [ite_eq_left he, Finsupp.add_apply]
    exact factor_lower K e (hd e he).1 (hd e he).2.1 _ _ _ (hd e he).2.2
  · rw [ite_eq_right he, one_mul, Finsupp.add_apply]
    simp [Finsupp.notMem_support_iff.mp he]

/-- A fixed current increment removes the prescribed sources. Its weight
cost is uniform when the old counts on the increment's support are bounded. -/
public theorem currentWeight_shift_lower {g lam : ℝ} [IsProbabilityMeasure (singleLaw g lam)]
    (hm : ∀ k : ℕ, Integrable (fun s => s ^ k) (singleLaw g lam))
    {c : ℝ≥0} (hc : (c : ℝ) ≤ singleMoment g lam 2) (hc₁ : c ≤ 1)
    {V : Type} {S U : Finset V} (hSU : S ⊆ U)
    (ghost : Bool) (K : Edge (Option V) → ℝ≥0) (A : Moment V)
    (n d : Current (Option V)) (M L : ℕ)
    (hd : ∀ e ∈ d.support, ¬ e.IsDiag ∧ 1 ≤ cutCoupling K U ghost e ∧ n e + d e ≤ M)
    (hdeg : ∀ x : V, A x ≤ degree d (some x) ∧ degree d (some x) % 2 = A x % 2 ∧
      degree d (some x) - A x ≤ 2 * (@ite ℕ (x ∈ S) (Classical.propDecidable _) L 0)) :
    (((M.factorial : ℝ≥0∞)⁻¹) ^ d.support.card * (c : ℝ≥0∞) ^ (L * S.card)) *
      currentWeight g lam U ghost K A n ≤ currentWeight g lam U ghost K 0 (n + d) := by
  classical
  by_cases hsrc : HasSources U A n
  · have hsrc' : HasSources U 0 (n + d) := by
      intro x hx
      rw [Phi44.Proofs.GPPSCluster.degree_add]
      have h := hsrc x hx
      have hh := (hdeg x).2.1
      simp only [Pi.zero_apply, Nat.zero_mod]
      omega
    rw [currentWeight, currentWeight, ite_eq_left hsrc, ite_eq_left hsrc']
    simp only [Pi.zero_apply, add_zero]
    let a (x : V) : ℝ≥0∞ := (c : ℝ≥0∞) ^ (if x ∈ S then L else 0)
    have ha : ∏ x ∈ U, a x = (c : ℝ≥0∞) ^ (L * S.card) := by
      have he (x : V) : a x = if x ∈ S then (c : ℝ≥0∞) ^ L else 1 := by
        by_cases hx : x ∈ S <;> simp [a, hx]
      simp_rw [he]
      rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSU,
        Finset.prod_const, ← pow_mul]
    have hl (x : V) (hx : x ∈ U) :
        a x * ENNReal.ofReal (singleMoment g lam (degree n (some x) + A x)) ≤
          ENNReal.ofReal (singleMoment g lam (degree (n + d) (some x))) := by
      obtain ⟨hle, hpar, hL⟩ := hdeg x
      have hs := hsrc x hx
      have hk : Even (degree d (some x) - A x) := Nat.even_iff.mpr (by omega)
      have hj : Even (degree n (some x) + A x) := Nat.even_iff.mpr (by omega)
      obtain ⟨k, hk⟩ := hk
      obtain ⟨j, hj⟩ := hj
      have hh : degree (n + d) (some x) = 2 * j + 2 * k := by
        rw [Phi44.Proofs.GPPSCluster.degree_add]
        omega
      rw [hh, show degree n (some x) + A x = 2 * j by omega]
      refine (mul_le_mul_left ?_ _).trans (Phi44.Proofs.GPPSCluster.moment_insert_lower hm hc j k)
      by_cases hxS : x ∈ S
      · have hkL : k ≤ L := by simp only [hxS, ite_true] at hL; omega
        simpa only [a, hxS, ite_true] using
          (pow_le_pow_right_of_le_one' (show (c : ℝ≥0∞) ≤ 1 by exact_mod_cast hc₁) hkL)
      · have hk0 : k = 0 := by simp only [hxS, ite_false, mul_zero] at hL; omega
        simp [a, hxS, hk0]
    have hprod := Finset.prod_le_prod hl
    rw [Finset.prod_mul_distrib, ha] at hprod
    convert mul_le_mul' (bondWeight_shift_lower _ n d M hd) hprod using 1
    ac_rfl
  · simp [currentWeight, hsrc]

end Phi44.Proofs.GPPSMag
