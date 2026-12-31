module

public import Phi44.Proofs.Foundations.GPPS.Block.CurrentSum
public import Phi44.Proofs.Foundations.GPPS.Block.Scale
import Mathlib.Data.Set.PowersetCard
import Mathlib.Logic.Equiv.Fintype

/-! # Finite complete-block spin sums and the repeated-index calculation -/

open Filter Phi44.GPPS
open scoped Topology

namespace Phi44.Proofs.GPPS.Block

private def positiveSpins {V : Type} [Fintype V] (a : V → Bool) : Finset V :=
  Finset.univ.filter fun i => a i = false

private theorem mem_positiveSpins {V : Type} [Fintype V] (a : V → Bool) (x : V) :
    x ∈ positiveSpins a ↔ a x = false := by simp [positiveSpins]

open scoped Classical in
private noncomputable def spinSubsetEquiv (V : Type) [Fintype V] (k : ℕ) :
    {a : V → Bool // (positiveSpins a).card = k} ≃ Set.powersetCard V k where
  toFun a := Set.powersetCard.ofCard a.property
  invFun s := ⟨fun i => !(decide (i ∈ (s : Finset V))), by
    have hs : positiveSpins (fun i => !(decide (i ∈ (s : Finset V)))) = (s : Finset V) := by
      ext i
      simp [mem_positiveSpins]
    rw [hs]
    exact Set.powersetCard.mem_iff.mp s.property⟩
  left_inv a := by
    apply Subtype.ext
    funext i
    cases ha : a.val i <;> simp [mem_positiveSpins, ha]
  right_inv s := by
    apply Subtype.ext
    ext i
    simp [mem_positiveSpins]

private theorem card_spin_fiber {V : Type} [Fintype V] (k : ℕ) :
    Nat.card {a : V → Bool // (positiveSpins a).card = k} = (Fintype.card V).choose k := by
  rw [Nat.card_congr (spinSubsetEquiv V k), Set.powersetCard.card, Nat.card_eq_fintype_card]

private theorem sum_sign {V : Type} [Fintype V] (a : V → Bool) :
    ∑ i, sign (a i) = 2 * ((positiveSpins a).card : ℝ) - Fintype.card V := by
  have h (i : V) : sign (a i) = (if a i = false then (2 : ℝ) else 0) - 1 := by
    cases a i <;> norm_num [sign]
  simp_rw [h]
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
  simp [positiveSpins, mul_comm]

/-- Group a function of the spin sum by the number of plus signs. -/
public theorem sum_spin_sum (N : ℕ) (f : ℝ → ℝ) :
    (∑ a : Fin N → Bool, f (∑ i, sign (a i))) =
      ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * f (2 * (k : ℝ) - N) := by
  classical
  let count (a : Fin N → Bool) := (positiveSpins a).card
  have hm (a : Fin N → Bool) (_ : a ∈ Finset.univ) : count a ∈ Finset.range (N + 1) := by
    simpa [count, Finset.mem_range, Nat.lt_succ_iff] using (positiveSpins a).card_le_univ
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  apply Finset.sum_congr rfl
  intro k _
  have h : (Finset.univ.filter fun a : Fin N → Bool => count a = k).card = N.choose k := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    simpa only [count, Fintype.card_fin] using card_spin_fiber (V := Fin N) k
  rw [← h]
  calc
    _ = ∑ a ∈ Finset.univ with count a = k, f (2 * (k : ℝ) - N) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [sum_sign, Fintype.card_fin, show (positiveSpins a).card = k from
        (Finset.mem_filter.mp ha).2]
    _ = _ := by simp [nsmul_eq_mul]

/-- Curie–Weiss numerator with arbitrary distinct marked sites and a power of the
rescaled spin sum. The marks are a set, while the power can repeat indices. -/
@[expose] public noncomputable def numerator (g lam : ℝ) (N : ℕ) (S : Finset (Fin N))
    (q : ℕ) : ℝ :=
  ∑ a : Fin N → Bool, (∏ x ∈ S, sign (a x)) *
    (spinScale g N * (∑ x, sign (a x))) ^ q *
    Real.exp (blockExchange g lam N * (∑ x, sign (a x)) ^ 2 / 2)

private theorem numerator_eq_of_card (g lam : ℝ) (N q : ℕ) {S T : Finset (Fin N)}
    (h : S.card = T.card) : numerator g lam N S q = numerator g lam N T q := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq S T h
  let E : (Fin N → Bool) ≃ (Fin N → Bool) := Equiv.piCongrLeft' (fun _ => Bool) σ
  unfold numerator
  refine Fintype.sum_equiv E _ _ fun a => ?_
  have hsum : (∑ x, sign (a x)) = ∑ x, sign ((E a) x) :=
    Fintype.sum_equiv σ _ _ fun x => by
      simp [E, Equiv.piCongrLeft'_apply]
  have hprod : (∏ x ∈ S, sign (a x)) = ∏ x ∈ T, sign ((E a) x) := by
    rw [← hσ, Finset.prod_map]
    simp [E, Equiv.piCongrLeft'_apply]
  rw [hsum, hprod]

private theorem sign_mul_self (a : Bool) : sign a * sign a = 1 := by
  cases a <;> norm_num [sign]

private theorem marked_add_site {N : ℕ} (a : Fin N → Bool) (S : Finset (Fin N)) (x : Fin N) :
    sign (a x) * (∏ y ∈ S, sign (a y)) =
      ∏ y ∈ (if x ∈ S then S.erase x else insert x S), sign (a y) := by
  by_cases hx : x ∈ S
  · rw [ite_eq_left hx, ← S.mul_prod_erase _ hx, ← mul_assoc, sign_mul_self, one_mul]
  · rw [ite_eq_right hx, Finset.prod_insert hx]

private theorem card_blockMarks (N p : ℕ) (hp : p ≤ N) : (blockMarks N 0 p).card = p := by
  let f : Fin p ↪ Fin N := ⟨Fin.castLE hp, Fin.castLE_injective hp⟩
  have h : Finset.univ.map f = blockMarks N 0 p := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, blockMarks, Finset.mem_filter,
      zero_le, zero_add]
    constructor
    · rintro ⟨y, rfl⟩
      exact y.isLt
    · intro hx
      exact ⟨⟨x.val, hx⟩, Fin.ext rfl⟩
  rw [← h]
  simp

private theorem numerator_step (g lam : ℝ) (N p q : ℕ) (hp : p < N) :
    numerator g lam N (blockMarks N 0 p) (q + 1) =
      spinScale g N * ((p : ℝ) * numerator g lam N (blockMarks N 0 (p - 1)) q +
        (N - p : ℕ) * numerator g lam N (blockMarks N 0 (p + 1)) q) := by
  let S := blockMarks N 0 p
  let T (x : Fin N) := if x ∈ S then S.erase x else insert x S
  have hsum : numerator g lam N S (q + 1) =
      spinScale g N * ∑ x, numerator g lam N (T x) q := by
    unfold numerator
    conv_rhs =>
      rw [Finset.mul_sum]
      enter [2, x]
      rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    simp only [T, ← marked_add_site]
    rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, pow_succ]
    ring
  have hS : S.card = p := card_blockMarks N p hp.le
  have hT (x : Fin N) :
      numerator g lam N (T x) q =
        if x ∈ S then numerator g lam N (blockMarks N 0 (p - 1)) q
        else numerator g lam N (blockMarks N 0 (p + 1)) q := by
    by_cases hx : x ∈ S
    · rw [ite_eq_left hx]
      apply numerator_eq_of_card
      dsimp only [T]
      rw [ite_eq_left hx, Finset.card_erase_of_mem hx, hS,
        card_blockMarks _ _ (by omega)]
    · rw [ite_eq_right hx]
      apply numerator_eq_of_card
      dsimp only [T]
      rw [ite_eq_right hx, Finset.card_insert_of_notMem hx, hS,
        card_blockMarks _ _ (by omega)]
  rw [hsum]
  simp only [hT, Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul, hS]
  rw [show (Finset.univ.filter fun x => x ∉ S) = Sᶜ by ext x; simp]
  simp [Finset.card_compl, hS]

private theorem denominator_pos (g lam : ℝ) (N : ℕ) :
    0 < numerator g lam N ∅ 0 := by
  unfold numerator
  simp only [Finset.prod_empty, pow_zero, mul_one, one_mul]
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨fun _ => false, Finset.mem_univ _⟩

/-- The normalized, rescaled mixed moment with p prescribed sites and q factors
of the block magnetization. -/
@[expose] public noncomputable def mixedMoment (g lam : ℝ) (N p q : ℕ) : ℝ :=
  (spinScale g N * N) ^ p * numerator g lam N (blockMarks N 0 p) q /
    numerator g lam N ∅ 0

public theorem mixedMoment_zero (g lam : ℝ) (N q : ℕ) :
    mixedMoment g lam N 0 q = numerator g lam N ∅ q / numerator g lam N ∅ 0 := by
  simp [mixedMoment, blockMarks]

public theorem mixedMoment_one (g lam : ℝ) (N q : ℕ) (hN : 0 < N) :
    mixedMoment g lam N 1 q = mixedMoment g lam N 0 (q + 1) := by
  have h := numerator_step g lam N 0 q hN
  simp only [Nat.cast_zero, zero_mul, zero_add, Nat.sub_zero] at h
  rw [mixedMoment, pow_one, mixedMoment_zero]
  have h0 : blockMarks N 0 0 = ∅ := by simp [blockMarks]
  rw [h0] at h
  rw [h]
  ring

/-- The term with coefficient p counts the p possible repeated sites. Its spin
appears twice and cancels, leaving the monomial on p-1 sites. -/
public theorem mixedMoment_step (g lam : ℝ) (N j q : ℕ) (h : j + 1 < N) :
    (1 - ((j + 1 : ℕ) : ℝ) / N) * mixedMoment g lam N (j + 2) q =
      mixedMoment g lam N (j + 1) (q + 1) -
        ((j + 1 : ℕ) : ℝ) * (spinScale g N ^ 2 * N) * mixedMoment g lam N j q := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs := numerator_step g lam N (j + 1) q h
  rw [Nat.add_sub_cancel, Nat.cast_sub h.le] at hs
  unfold mixedMoment
  rw [hs]
  field_simp [hN, (denominator_pos g lam N).ne']
  ring

public theorem mixedMoment_current (g lam : ℝ) (N p : ℕ)
    (hpos : 0 < blockExchange g lam N) :
    mixedMoment g lam N p 0 =
      (spinScale g N * N) ^ p *
        (blockMass g lam N (blockMarks N 0 p) / blockMass g lam N ∅).toReal := by
  unfold mixedMoment
  rw [blockMass_ratio g lam N _ hpos]
  simp only [numerator, pow_zero, mul_one, Finset.prod_empty, one_mul, mul_div_assoc]

private theorem sign_not (a : Bool) : sign (!a) = -sign a := by
  cases a <;> norm_num [sign]

/-- At zero field a monomial on an odd number of distinct sites has zero mean. -/
public theorem mixedMoment_odd_zero (g lam : ℝ) (N p : ℕ) (hp : Odd p) (hN : p ≤ N) :
    mixedMoment g lam N p 0 = 0 := by
  let S := blockMarks N 0 p
  let e : (Fin N → Bool) ≃ (Fin N → Bool) :=
    ⟨fun a x => !a x, fun a x => !a x, fun a => by funext x; simp,
      fun a => by funext x; simp⟩
  let f (a : Fin N → Bool) := (∏ x ∈ S, sign (a x)) *
    Real.exp (blockExchange g lam N * (∑ x, sign (a x)) ^ 2 / 2)
  have hf (a : Fin N → Bool) : f (e a) = - f a := by
    have hm : (∏ x ∈ S, sign ((e a) x)) = -(∏ x ∈ S, sign (a x)) := by
      change (∏ x ∈ S, sign (!a x)) = _
      have hsign (b : Bool) : sign (!b) = (-1 : ℝ) * sign b := by rw [sign_not, neg_one_mul]
      simp_rw [hsign]
      rw [Finset.prod_mul_distrib, Finset.prod_const,
        show S.card = p from card_blockMarks N p hN, hp.neg_one_pow, neg_one_mul]
    have hs : (∑ x, sign ((e a) x)) = -(∑ x, sign (a x)) := by
      change (∑ x, sign (!a x)) = _
      simp_rw [sign_not, Finset.sum_neg_distrib]
    simp only [f, hm, hs, neg_sq, neg_mul]
  have hsum : (∑ a, f a) = -(∑ a, f a) := by
    rw [← Finset.sum_neg_distrib]
    exact Fintype.sum_equiv e _ _ fun a => by rw [hf, neg_neg]
  have hz : numerator g lam N S 0 = 0 := by
    simpa only [numerator, f, pow_zero, mul_one] using (show (∑ a, f a) = 0 by linarith)
  simp [mixedMoment, ← show S = blockMarks N 0 p from rfl, hz]

end Phi44.Proofs.GPPS.Block
