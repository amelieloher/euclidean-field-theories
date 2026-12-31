module

public import Phi44.Statements.Foundations.Fnd.GPPS.Currents
import Phi44.Proofs.Foundations.GPPS.Cluster.Moments

/-! # Inserting pairs of copies on vacant bonds

GPPS Proposition 5.9, equations (5.10)–(5.12).
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace Phi44.Proofs.GPPSCluster

open Phi44.GPPS

/-- Two copies of each selected bond. -/
@[expose] public noncomputable def doubleBonds {V : Type} (F : Finset (Edge V)) : Current V := by
  classical
  exact Finsupp.onFinset F (fun e => if e ∈ F then 2 else 0) fun e h => by
    by_contra he
    exact h (ite_eq_right he)

public theorem doubleBonds_mem {V : Type} {F : Finset (Edge V)} {e : Edge V} (he : e ∈ F) :
    doubleBonds F e = 2 := by
  classical
  simp [doubleBonds, he]

public theorem doubleBonds_notMem {V : Type} {F : Finset (Edge V)} {e : Edge V} (he : e ∉ F) :
    doubleBonds F e = 0 := by
  classical
  simp [doubleBonds, he]

private theorem doubleBonds_support {V : Type} (F : Finset (Edge V)) :
    (doubleBonds F).support = F := by
  classical
  ext e
  by_cases he : e ∈ F
  · simp [he, Finsupp.mem_support_iff, doubleBonds_mem he]
  · simp [he, Finsupp.mem_support_iff, doubleBonds_notMem he]

private theorem degree_add {V : Type} (n m : Current V) (x : V) :
    degree (n + m) x = degree n x + degree m x := by
  classical
  unfold degree
  exact Finsupp.sum_add_index' (fun a => by split <;> rfl) (fun a b c => by split <;> simp)

private noncomputable def incidentCount {V : Type} (F : Finset (Edge V)) (x : V) : ℕ := by
  classical
  exact (F.filter fun e => x ∈ e ∧ ¬ e.IsDiag).card

private theorem incidentCount_le {V : Type} (F : Finset (Edge V)) (x : V) :
    incidentCount F x ≤ F.card := by
  classical
  exact Finset.card_filter_le _ _

private theorem incidentCount_zero {V : Type} (F : Finset (Edge V)) (x : V)
    (h : ∀ e ∈ F, x ∉ e) : incidentCount F x = 0 := by
  classical
  unfold incidentCount
  rw [Finset.filter_eq_empty_iff.mpr fun e he hx => h e he hx.1]
  rfl

private theorem doubleBonds_degree {V : Type} (F : Finset (Edge V)) (x : V) :
    degree (doubleBonds F) x = 2 * incidentCount F x := by
  classical
  rw [degree, Finsupp.sum, doubleBonds_support]
  have h : (∑ e ∈ F, if x ∈ e ∧ ¬e.IsDiag then doubleBonds F e else 0) =
      ∑ e ∈ F, if x ∈ e ∧ ¬e.IsDiag then 2 else 0 :=
    Finset.sum_congr rfl fun e he => by rw [doubleBonds_mem he]
  rw [h, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rfl

private theorem sourceless_doubleBonds {V : Type} (U : Finset V)
    (F : Finset (Edge (Option V))) (n : Current (Option V)) :
    HasSources U 0 (n + doubleBonds F) ↔ HasSources U 0 n := by
  unfold HasSources
  simp only [degree_add, doubleBonds_degree, Pi.zero_apply, Nat.zero_mod]
  refine forall_congr' fun x => forall_congr' fun _ => ?_
  omega

private theorem bondWeight_insert_lower {V : Type} {K : Edge V → ℝ≥0}
    {F : Finset (Edge V)} {n : Current V}
    (hdiag : ∀ e ∈ F, ¬ e.IsDiag) (hK : ∀ e ∈ F, 1 ≤ K e)
    (hn : ∀ e ∈ F, n e = 0) :
    bondWeight K n * (1 / 2 : ℝ≥0∞) ^ F.card ≤ bondWeight K (n + doubleBonds F) := by
  classical
  have hd : Disjoint n.support (doubleBonds F).support := by
    rw [doubleBonds_support, Finset.disjoint_left]
    intro e hne he
    exact (Finsupp.mem_support_iff.mp hne) (hn e he)
  simp only [bondWeight]
  rw [Finsupp.prod_add_index_of_disjoint hd]
  simp only [Finsupp.prod, doubleBonds_support]
  gcongr
  rw [← Finset.prod_const]
  refine Finset.prod_le_prod fun e he => ?_
  rw [ite_eq_right (hdiag e he), doubleBonds_mem he]
  norm_num only [Nat.factorial, Nat.cast_ofNat, Nat.mul_one, pow_zero]
  have hk : (1 : ℝ≥0∞) ≤ K e := by exact_mod_cast hK e he
  gcongr
  exact one_le_pow₀ hk

private theorem moment_insert_lower {g lam : ℝ} [IsProbabilityMeasure (singleLaw g lam)]
    (h : ∀ k : ℕ, Integrable (fun s => s ^ k) (singleLaw g lam))
    {c : ℝ≥0} (hc : (c : ℝ) ≤ singleMoment g lam 2) (j k : ℕ) :
    (c : ℝ≥0∞) ^ k * ENNReal.ofReal (singleMoment g lam (2 * j)) ≤
      ENNReal.ofReal (singleMoment g lam (2 * j + 2 * k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    refine (mul_le_mul_right ih (c : ℝ≥0∞)).trans ?_
    have hj : 0 ≤ singleMoment g lam (2 * j + 2 * k) :=
      integral_nonneg fun s => (show Even (2 * j + 2 * k) by exact ⟨j + k, by omega⟩).pow_nonneg s
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hh := even_moment_step h (j + k)
    rw [show 2 * (j + k) = 2 * j + 2 * k by omega,
      show 2 * (j + k + 1) = 2 * j + 2 * (k + 1) by omega] at hh
    exact (mul_le_mul_of_nonneg_right hc hj).trans hh

/-- Uniform finite-volume weight comparison for insertion at vacant bonds.
Every endpoint of an inserted bond lies in the fixed set of affected sites. -/
public theorem currentWeight_doubleBonds_lower {g lam : ℝ} [IsProbabilityMeasure (singleLaw g lam)]
    (h : ∀ k : ℕ, Integrable (fun s => s ^ k) (singleLaw g lam))
    {c : ℝ≥0} (hc : (c : ℝ) ≤ singleMoment g lam 2) (hc₁ : c ≤ 1)
    {V : Type} {S U : Finset V} (hSU : S ⊆ U) {F : Finset (Edge (Option V))}
    (ghost : Bool) (K : Edge (Option V) → ℝ≥0) (n : Current (Option V))
    (hdiag : ∀ e ∈ F, ¬ e.IsDiag) (hK : ∀ e ∈ F, 1 ≤ cutCoupling K U ghost e)
    (hn : ∀ e ∈ F, n e = 0)
    (hS : ∀ e ∈ F, ∀ x : V, some x ∈ e → x ∈ S) :
    ((1 / 2 : ℝ≥0∞) ^ F.card * (c : ℝ≥0∞) ^ (F.card * S.card)) *
      currentWeight g lam U ghost K 0 n ≤ currentWeight g lam U ghost K 0 (n + doubleBonds F) := by
  classical
  simp only [currentWeight, sourceless_doubleBonds, Pi.zero_apply, add_zero]
  split_ifs with hs
  · let d (x : V) : ℝ≥0∞ := (c : ℝ≥0∞) ^ (if x ∈ S then F.card else 0)
    have hprod : ∏ x ∈ U, d x = (c : ℝ≥0∞) ^ (F.card * S.card) := by
      have he (x : V) : d x = if x ∈ S then (c : ℝ≥0∞) ^ F.card else 1 := by
        by_cases hx : x ∈ S <;> simp [d, hx]
      simp_rw [he]
      rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSU,
        Finset.prod_const, ← pow_mul]
    have hl (x : V) (hx : x ∈ U) :
        d x * ENNReal.ofReal (singleMoment g lam (degree n (some x))) ≤
          ENNReal.ofReal (singleMoment g lam (degree (n + doubleBonds F) (some x))) := by
      obtain ⟨j, hj⟩ : Even (degree n (some x)) := Nat.even_iff.mpr (hs x hx)
      have hd : degree n (some x) = 2 * j := by omega
      rw [degree_add, doubleBonds_degree, hd]
      refine (mul_le_mul_left ?_ _).trans (moment_insert_lower h hc j _)
      unfold d
      have hk : incidentCount F (some x) ≤ if x ∈ S then F.card else 0 := by
        split_ifs with hxS
        · exact incidentCount_le F (some x)
        · exact (incidentCount_zero F (some x) fun e he hxe => hxS (hS e he x hxe)).le
      exact pow_le_pow_right_of_le_one' (by exact_mod_cast hc₁) hk
    have hm := Finset.prod_le_prod hl
    rw [Finset.prod_mul_distrib, hprod] at hm
    convert mul_le_mul' (bondWeight_insert_lower hdiag hK hn) hm using 1; ac_rfl
  · simp

end Phi44.Proofs.GPPSCluster
