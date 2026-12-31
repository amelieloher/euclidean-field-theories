module

public import Phi44.Statements.Foundations.Fnd.GPPS.Ising
import Mathlib.Algebra.BigOperators.Sym
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # Absolute convergence of the finite-block current expansions -/

open Phi44.GPPS
open scoped ENNReal NNReal

namespace Phi44.Proofs.GPPS.Block

private theorem tsum_prod_fin {n : ℕ} (f : Fin n → ℕ → ℝ≥0∞) :
    (∑' a : Fin n → ℕ, ∏ i, f i (a i)) = ∏ i, ∑' k, f i k := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e : (ℕ × (Fin n → ℕ)) ≃ (Fin (n + 1) → ℕ) :=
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

private theorem tsum_prod_fin_real {n : ℕ} (f : Fin n → ℕ → ℝ)
    (hf : ∀ i, Summable (fun k => ‖f i k‖)) :
    Summable (fun a : Fin n → ℕ => ‖∏ i, f i (a i)‖) ∧
    (∑' a : Fin n → ℕ, ∏ i, f i (a i)) = ∏ i, ∑' k, f i k := by
  induction n with
  | zero =>
    constructor
    · exact summable_of_hasFiniteSupport (Set.toFinite _)
    · simp
  | succ n ih =>
    let e : (ℕ × (Fin n → ℕ)) ≃ (Fin (n + 1) → ℕ) :=
      { toFun := fun a => Fin.cons a.1 a.2
        invFun := fun a => (a 0, fun i => a i.succ)
        left_inv := fun a => by simp
        right_inv := fun a => by
          funext i
          refine Fin.cases ?_ (fun _ => ?_) i <;> simp }
    obtain ⟨hs, he⟩ := ih (fun i => f i.succ) (fun i => hf i.succ)
    have h (a : ℕ × (Fin n → ℕ)) :
        (∏ i, f i (e a i)) = f 0 a.1 * ∏ j : Fin n, f j.succ (a.2 j) := by
      simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    constructor
    · apply (e.summable_iff).1
      change Summable (fun a => ‖∏ i, f i (e a i)‖)
      simpa only [h] using (hf 0).mul_norm hs
    · rw [← e.tsum_eq]
      simp_rw [h]
      rw [← tsum_mul_tsum_of_summable_norm (hf 0) hs, he, Fin.prod_univ_succ]

private theorem tsum_prod_fintype {ι : Type} [Fintype ι] (f : ι → ℕ → ℝ≥0∞) :
    (∑' a : ι → ℕ, ∏ i, f i (a i)) = ∏ i, ∑' k, f i k := by
  classical
  let e := Fintype.equivFin ι
  let E := Equiv.piCongrLeft (fun _ : Fin (Fintype.card ι) => ℕ) e
  rw [← E.symm.tsum_eq]
  change (∑' a : Fin (Fintype.card ι) → ℕ, ∏ i, f i (E.symm a i)) = _
  simp only [E, Equiv.piCongrLeft_symm_apply]
  have h (a : Fin (Fintype.card ι) → ℕ) :
      (∏ i, f i (a (e i))) = ∏ j, f (e.symm j) (a j) := by
    exact Fintype.prod_equiv e _ _ fun i => by rw [e.symm_apply_apply]
  simp_rw [h]
  rw [tsum_prod_fin]
  exact Fintype.prod_equiv e.symm _ _ fun _ => rfl

private theorem tsum_prod_fintype_real {ι : Type} [Fintype ι] (f : ι → ℕ → ℝ)
    (hf : ∀ i, Summable (fun k => ‖f i k‖)) :
    Summable (fun a : ι → ℕ => ‖∏ i, f i (a i)‖) ∧
    (∑' a : ι → ℕ, ∏ i, f i (a i)) = ∏ i, ∑' k, f i k := by
  classical
  let e := Fintype.equivFin ι
  let E := Equiv.piCongrLeft (fun _ : Fin (Fintype.card ι) => ℕ) e
  have h (a : Fin (Fintype.card ι) → ℕ) :
      (∏ i, f i (E.symm a i)) = ∏ j, f (e.symm j) (a j) := by
    exact Fintype.prod_equiv e _ _ fun i => by
      simp only [E, Equiv.piCongrLeft_symm_apply, e.symm_apply_apply]
  obtain ⟨hs, he⟩ := tsum_prod_fin_real (fun j => f (e.symm j)) (fun j => hf (e.symm j))
  constructor
  · apply E.symm.summable_iff.1
    change Summable (fun a => ‖∏ i, f i (E.symm a i)‖)
    simpa only [h] using hs
  · rw [← E.symm.tsum_eq (fun a => ∏ i, f i (a i))]
    simp_rw [h]
    rw [he]
    exact Fintype.prod_equiv e.symm _ _ fun _ => rfl

/-- The absolutely convergent multivariate exponential series indexed by currents. -/
private theorem hasSum_current_exp {V : Type} [Fintype V] (b : Edge V → ℝ) :
    HasSum (fun n : Current V => ∏ e, b e ^ n e / ((n e).factorial : ℝ))
      (Real.exp (∑ e, b e)) := by
  let f (e : Edge V) (k : ℕ) := b e ^ k / (k.factorial : ℝ)
  have he (x : ℝ) : HasSum (fun k : ℕ => x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hn (e : Edge V) : Summable (fun k => ‖f e k‖) := by
    apply (he |b e|).summable.congr
    intro k
    simp only [f, Real.norm_eq_abs, abs_div, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k.factorial)]
  obtain ⟨hs, hsum⟩ := tsum_prod_fintype_real f hn
  have h : HasSum (fun a : Edge V → ℕ => ∏ e, f e (a e)) (Real.exp (∑ e, b e)) := by
    convert hs.of_norm.hasSum using 1
    rw [hsum, Real.exp_sum]
    exact Finset.prod_congr rfl fun e _ => (he (b e)).tsum_eq.symm
  let E : Current V ≃ (Edge V → ℕ) := Finsupp.equivFunOnFinite
  exact E.hasSum_iff.2 h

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
public theorem blockMass_lt_top (g lam : ℝ) (N : ℕ) (S : Finset (Fin N)) :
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

/-- The zero current contributes one to the sourceless block sum. -/
public theorem blockMass_empty_pos (g lam : ℝ) (N : ℕ) :
    0 < blockMass g lam N ∅ := by
  classical
  have hz : isingWeight Finset.univ ∅ (blockCoupling g lam N) 0 = 1 := by
    simp [isingWeight, IsingSources, degree, bondWeight]
  exact lt_of_lt_of_le (by rw [hz]; exact zero_lt_one) (ENNReal.le_tsum (a := 0))

open scoped Classical

@[expose] public noncomputable def sign (a : Bool) : ℝ := if a then -1 else 1

private noncomputable def edgeSign {V : Type} [Fintype V] (a : V → Bool) (e : Edge V) : ℝ :=
  ∏ x, if x ∈ e ∧ ¬ e.IsDiag then sign (a x) else 1

private theorem current_sign {V : Type} [Fintype V] (a : V → Bool) (n : Current V) :
    (∏ e, edgeSign a e ^ n e) = ∏ x, sign (a x) ^ degree n x := by
  classical
  unfold edgeSign
  simp_rw [← Finset.prod_pow]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro x _
  have h (e : Edge V) :
      (if x ∈ e ∧ ¬ e.IsDiag then sign (a x) else 1) ^ n e =
        sign (a x) ^ (if x ∈ e ∧ ¬ e.IsDiag then n e else 0) := by
    split_ifs <;> simp
  simp_rw [h]
  rw [Finset.prod_pow_eq_pow_sum, degree, Finsupp.sum_fintype _ _ (by simp)]

private theorem sum_spin_powers {V : Type} [Fintype V] [DecidableEq V] (n : Current V) (S : Finset V) :
    (∑ a : V → Bool, (∏ x, sign (a x) ^ (degree n x + if x ∈ S then 1 else 0))) =
      if IsingSources S n then (2 : ℝ) ^ Fintype.card V else 0 := by
  classical
  let f (x : V) (b : Bool) := sign b ^ (degree n x + if x ∈ S then 1 else 0)
  change (∑ a : V → Bool, ∏ x, f x (a x)) = _
  rw [← Fintype.prod_sum f]
  dsimp only [f]
  have h (x : V) :
      (∑ b : Bool, sign b ^ (degree n x + if x ∈ S then 1 else 0)) =
        if (Odd (degree n x) ↔ x ∈ S) then 2 else 0 := by
    rw [Fintype.sum_bool]
    by_cases hm : x ∈ S
    · by_cases ho : Odd (degree n x)
      · norm_num [sign, hm, ho, ho.add_one.neg_one_pow]
      · have he := Nat.not_odd_iff_even.mp ho
        simp [sign, hm, ho, he.add_one.neg_one_pow]
    · by_cases ho : Odd (degree n x)
      · simp [sign, hm, ho, ho.neg_one_pow]
      · have he := Nat.not_odd_iff_even.mp ho
        norm_num [sign, hm, ho, he.neg_one_pow]
  simp_rw [h]
  by_cases hs : IsingSources S n
  · rw [ite_eq_left hs, ← Finset.card_univ, ← Finset.prod_const (s := (Finset.univ : Finset V)) (2 : ℝ)]
    apply Finset.prod_congr rfl
    intro x _
    exact ite_eq_left (hs x)
  · have hb : ∃ x, ¬ (Odd (degree n x) ↔ x ∈ S) := by
      simpa only [IsingSources, not_forall] using hs
    obtain ⟨x, hx⟩ := hb
    rw [ite_eq_right hs]
    exact Finset.prod_eq_zero (Finset.mem_univ x) (ite_eq_right hx)

private theorem bondWeight_prod {V : Type} [Fintype V] (K : Edge V → ℝ≥0)
    (hK : ∀ e, e.IsDiag → K e = 0) (n : Current V) :
    bondWeight K n = ∏ e, (K e : ℝ≥0∞) ^ n e / ((n e).factorial : ℝ≥0∞) := by
  classical
  rw [← Finsupp.prod_fintype n (fun e k => (K e : ℝ≥0∞) ^ k / (k.factorial : ℝ≥0∞))
    (fun _ => by simp), bondWeight]
  apply Finset.prod_congr rfl
  intro e he
  dsimp only
  by_cases hd : e.IsDiag
  · rw [ite_eq_left hd, hK e hd]
    simp [Finsupp.mem_support_iff.mp he]
  · rw [ite_eq_right hd]

private theorem ising_partition_hasSum {V : Type} [Fintype V] [DecidableEq V] (K : Edge V → ℝ≥0)
    (hK : ∀ e, e.IsDiag → K e = 0) (S : Finset V) :
    HasSum (fun n : Current V => (2 : ℝ) ^ Fintype.card V *
      (isingWeight Finset.univ S K n).toReal)
      (∑ a : V → Bool, (∏ x ∈ S, sign (a x)) *
        Real.exp (∑ e, (K e : ℝ) * edgeSign a e)) := by
  classical
  let w (n : Current V) := ∏ e, (K e : ℝ) ^ n e / ((n e).factorial : ℝ)
  let m (a : V → Bool) := ∏ x ∈ S, sign (a x)
  have he (a : V → Bool) := (hasSum_current_exp (fun e => (K e : ℝ) * edgeSign a e)).mul_left (m a)
  refine (hasSum_sum fun a (_ : a ∈ Finset.univ) => he a).congr_fun ?_
  intro n
  have hw (a : V → Bool) :
      m a * (∏ e, ((K e : ℝ) * edgeSign a e) ^ n e / ((n e).factorial : ℝ)) =
        w n * ∏ x, sign (a x) ^ (degree n x + if x ∈ S then 1 else 0) := by
    dsimp only [w]
    simp_rw [mul_pow, mul_div_right_comm, Finset.prod_mul_distrib]
    rw [current_sign, mul_left_comm]
    congr 1
    unfold m
    simp_rw [pow_add, Finset.prod_mul_distrib]
    rw [mul_comm]
    congr 1
    simp
  simp_rw [hw]
  rw [← Finset.mul_sum, sum_spin_powers]
  have hbw : (bondWeight K n).toReal = w n := by
    rw [bondWeight_prod K hK, ENNReal.toReal_prod]
    simp [w, ENNReal.toReal_div, ENNReal.toReal_pow]
  unfold isingWeight
  simp only [Finset.mem_univ, implies_true, ite_true]
  by_cases hs : IsingSources S n <;> simp [hs, hbw, mul_comm]

private theorem edgeSign_pair {V : Type} [Fintype V] (a : V → Bool) {x y : V}
    (hxy : x ≠ y) : edgeSign a s(x, y) = sign (a x) * sign (a y) := by
  classical
  unfold edgeSign
  rw [← Finset.prod_filter]
  have h : (Finset.univ.filter fun z => z ∈ s(x, y) ∧ ¬ s(x, y).IsDiag) =
      ({x, y} : Finset V) := by
    ext z
    simp [Sym2.mem_iff, hxy]
  rw [h, Finset.prod_insert (by simpa using hxy), Finset.prod_singleton]

private theorem sum_pair_mul {N : ℕ} (a : Fin N → Bool) :
    (∑ e : Edge (Fin N), if e.IsDiag then 0 else edgeSign a e) =
      ((∑ x, sign (a x)) ^ 2 - (N : ℝ)) / 2 := by
  classical
  let f (z : Fin N × Fin N) := sign (a z.1) * sign (a z.2)
  let L : Finset (Fin N × Fin N) := Finset.univ.filter fun z => z.1 < z.2
  let U : Finset (Fin N × Fin N) := Finset.univ.filter fun z => z.2 < z.1
  let D : Finset (Fin N × Fin N) := Finset.univ.filter fun z => z.1 = z.2
  have hL : (∑ e : Edge (Fin N), if e.IsDiag then 0 else edgeSign a e) = ∑ z ∈ L, f z := by
    have he : (∑ e : Edge (Fin N), if e.IsDiag then 0 else edgeSign a e) =
        ∑ e ∈ (Finset.univ : Finset (Fin N)).sym2 with ¬ e.IsDiag, edgeSign a e := by
      simp only [Finset.sym2_univ, Finset.sum_filter, ite_not]
    rw [he, Finset.sum_sym2_filter_not_isDiag]
    apply Finset.sum_congr
    · ext z
      simpa [L] using (ne_of_lt : z.1 < z.2 → z.1 ≠ z.2)
    · intro z hz
      exact edgeSign_pair a (ne_of_lt ((Finset.mem_filter.mp hz).2))
  have hU : (∑ z ∈ U, f z) = ∑ z ∈ L, f z :=
    Finset.sum_equiv (Equiv.prodComm _ _) (fun z => by simp [U, L])
      (fun z _ => mul_comm _ _)
  have hD : (∑ z ∈ D, f z) = N := by
    dsimp only [D]
    rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
    have h (x : Fin N) : (∑ y : Fin N, if x = y then f (x, y) else 0) = 1 := by
      rw [Finset.sum_ite_eq Finset.univ x]
      cases ha : a x <;> simp [f, sign, ha]
    simp [h]
  have hparts : (∑ z, f z) = (∑ z ∈ L, f z) + (∑ z ∈ U, f z) + (∑ z ∈ D, f z) := by
    rw [← Finset.sum_union, ← Finset.sum_union]
    · congr 1
      ext z
      simp only [L, U, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        true_iff]
      rcases lt_trichotomy z.1 z.2 with hz | hz | hz <;> simp [hz]
    · exact Finset.disjoint_left.mpr fun z hz hd => by
        rcases Finset.mem_union.mp hz with hl | hu
        · exact (ne_of_lt (Finset.mem_filter.mp hl).2) (Finset.mem_filter.mp hd).2
        · exact (ne_of_gt (Finset.mem_filter.mp hu).2) (Finset.mem_filter.mp hd).2
    · exact Finset.disjoint_left.mpr fun _ hl hu =>
        (lt_asymm (Finset.mem_filter.mp hl).2 (Finset.mem_filter.mp hu).2)
  have hall : (∑ z, f z) = (∑ x, sign (a x)) ^ 2 := by
    rw [← Finset.univ_product_univ, Finset.sum_product, sq, Finset.sum_mul]
    simp [f, Finset.mul_sum]
  rw [hL]
  linarith only [hparts, hall, hU, hD]

/-- At positive exchange, the block current ratio is the finite Ising
expectation of the marked monomial, expressed using the squared spin sum. -/
public theorem blockMass_ratio (g lam : ℝ) (N : ℕ) (S : Finset (Fin N))
    (hpos : 0 < blockExchange g lam N) :
    (blockMass g lam N S / blockMass g lam N ∅).toReal =
      (∑ a : Fin N → Bool, (∏ x ∈ S, sign (a x)) *
        Real.exp (blockExchange g lam N * (∑ x, sign (a x)) ^ 2 / 2)) /
        (∑ a : Fin N → Bool,
          Real.exp (blockExchange g lam N * (∑ x, sign (a x)) ^ 2 / 2)) := by
  classical
  let K := blockCoupling g lam N
  let d := blockExchange g lam N
  have hK (e : Edge (Fin N)) (he : e.IsDiag) : K e = 0 := by
    simp [K, blockCoupling, he]
  have hb (a : Fin N → Bool) :
      (∑ e, (K e : ℝ) * edgeSign a e) =
        -(d * N / 2) + d * (∑ x, sign (a x)) ^ 2 / 2 := by
    have h (e : Edge (Fin N)) : (K e : ℝ) * edgeSign a e =
        d * (if e.IsDiag then 0 else edgeSign a e) := by
      by_cases h : e.IsDiag <;> simp [K, d, blockCoupling, h, hpos.le]
    simp_rw [h]
    rw [← Finset.mul_sum, sum_pair_mul]
    ring
  have hmass (T : Finset (Fin N)) : (2 : ℝ) ^ N * (blockMass g lam N T).toReal =
      Real.exp (-(d * N / 2)) * (∑ a : Fin N → Bool, (∏ x ∈ T, sign (a x)) *
        Real.exp (d * (∑ x, sign (a x)) ^ 2 / 2)) := by
    have hw (n : Current (Fin N)) : isingWeight Finset.univ T K n ≠ ⊤ :=
      ENNReal.ne_top_of_tsum_ne_top (blockMass_lt_top g lam N T).ne n
    have h := (ising_partition_hasSum K hK T).tsum_eq
    rw [tsum_mul_left, ← ENNReal.tsum_toReal_eq hw, Fintype.card_fin] at h
    change (2 : ℝ) ^ N * (blockMass g lam N T).toReal = _ at h
    rw [h, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [hb, Real.exp_add]
    ring
  rw [ENNReal.toReal_div]
  have htwo : (2 : ℝ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
  rw [← mul_div_mul_left _ _ htwo, hmass, hmass]
  simp only [Finset.prod_empty, one_mul]
  exact mul_div_mul_left _ _ (Real.exp_pos _).ne'

end Phi44.Proofs.GPPS.Block
