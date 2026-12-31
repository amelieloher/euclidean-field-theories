module

public import Phi44.Statements.Foundations.Fnd.GPPS.Ising
import Mathlib.Algebra.BigOperators.Sym
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # Products of nonnegative current sums -/

open Phi44.GPPS
open scoped ENNReal NNReal

namespace Phi44.Proofs.GPPS.Lifts

private theorem tsum_prod_fin {Y : Type} {n : ℕ} (f : Fin n → Y → ℝ≥0∞) :
    (∑' a : Fin n → Y, ∏ i, f i (a i)) = ∏ i, ∑' k, f i k := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e : (Y × (Fin n → Y)) ≃ (Fin (n + 1) → Y) :=
      { toFun := fun a => Fin.cons a.1 a.2
        invFun := fun a => (a 0, fun i => a i.succ)
        left_inv := fun a => by simp
        right_inv := fun a => by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp
          · simp }
    rw [← e.tsum_eq, ENNReal.tsum_prod', Fin.prod_univ_succ]
    simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right, ih]

public theorem tsum_prod_fintype {Y ι : Type} [Fintype ι] (f : ι → Y → ℝ≥0∞) :
    (∑' a : ι → Y, ∏ i, f i (a i)) = ∏ i, ∑' k, f i k := by
  classical
  let e := Fintype.equivFin ι
  let E := Equiv.piCongrLeft (fun _ : Fin (Fintype.card ι) => Y) e
  rw [← E.symm.tsum_eq]
  change (∑' a : Fin (Fintype.card ι) → Y, ∏ i, f i (E.symm a i)) = _
  simp only [E, Equiv.piCongrLeft_symm_apply]
  have h (a : Fin (Fintype.card ι) → Y) :
      (∏ i, f i (a (e i))) = ∏ j, f (e.symm j) (a j) := by
    exact Fintype.prod_equiv e _ _ fun i => by rw [e.symm_apply_apply]
  simp_rw [h]
  rw [tsum_prod_fin]
  exact Fintype.prod_equiv e.symm _ _ fun _ => rfl

private theorem tsum_factor (x : ℝ≥0) :
    (∑' k : ℕ, (x : ℝ≥0∞) ^ k / (k.factorial : ℝ≥0∞)) =
      ENNReal.ofReal (Real.exp (x : ℝ)) := by
  have hs : HasSum (fun k : ℕ => (x : ℝ) ^ k / (k.factorial : ℝ)) (Real.exp (x : ℝ)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable]
  congr 1
  funext k
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow x.coe_nonneg]
  simp

private theorem bondWeight_le {V : Type} [Fintype V] (K : Edge V → ℝ≥0) (n : Current V) :
    bondWeight K n ≤ ∏ e, (K e : ℝ≥0∞) ^ n e / ((n e).factorial : ℝ≥0∞) := by
  classical
  rw [← Finsupp.prod_fintype n (fun e k => (K e : ℝ≥0∞) ^ k / (k.factorial : ℝ≥0∞))
    (fun _ => by simp), bondWeight]
  exact Finset.prod_le_prod fun e _ => by dsimp only; split_ifs <;> simp

/-- All source-restricted current sums on a finite complete block are finite. -/
public theorem blockMass_finite (g lam : ℝ) (N : ℕ) (S : Finset (Fin N)) :
    blockMass g lam N S < ⊤ := by
  classical
  let K := blockCoupling g lam N
  let w (e : Edge (Fin N)) (k : ℕ) := (K e : ℝ≥0∞) ^ k / (k.factorial : ℝ≥0∞)
  have hweight (n : Current (Fin N)) :
      isingWeight Finset.univ S K n ≤ ∏ e, w e (n e) := by
    unfold isingWeight
    split_ifs
    · simpa only [Finset.mem_univ, implies_true, ite_true] using bondWeight_le K n
    · exact zero_le
  apply lt_of_le_of_lt (ENNReal.tsum_le_tsum hweight)
  let e : Current (Fin N) ≃ (Edge (Fin N) → ℕ) := Finsupp.equivFunOnFinite
  change (∑' n : Current (Fin N), ∏ i, w i (e n i)) < ⊤
  rw [e.tsum_eq (fun a => ∏ i, w i (a i)), tsum_prod_fintype]
  simp only [w, tsum_factor]
  exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top


end Phi44.Proofs.GPPS.Lifts
