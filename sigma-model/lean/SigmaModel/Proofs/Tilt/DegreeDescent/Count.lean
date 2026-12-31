module

public import SigmaModel.Proofs.Tilt.DegreeDescent.Geometry
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The descendant tuples which violate separation, for `TiltDegreeDescent` (P2:L5418–5420)

For `m` occurrences with descendants `e_i ∈ [0,K)²`, the number of tuples in which two distinct
sites are at distance below `ρ` is at most `m² (3ρ)² K^{2(m-1)}`; and a power of `H + l` divided
by `L^{2(l-j)}` tends to zero.
-/

public section

open Filter Topology

namespace SigmaModel.TiltDegreeDescent

/-- A constraint between two coordinates of a tuple costs the number of admissible values. -/
private theorem card_filter_pair_le {α : Type*} [Fintype α] [DecidableEq α] {m N : ℕ}
    {i k : Fin m} (hik : i ≠ k) (g : α → α → Prop) [DecidableRel g]
    (h : ∀ a, (Finset.univ.filter fun b => g a b).card ≤ N) :
    (Finset.univ.filter fun E : Fin m → α => g (E i) (E k)).card ≤
      Fintype.card α ^ (m - 1) * N := by
  classical
  let S : Finset ({t : Fin m // t ≠ k} → α) := Finset.univ
  let tgt := S.sigma fun f => Finset.univ.filter fun b => g (f ⟨i, hik⟩) b
  have hmap : (Finset.univ.filter fun E : Fin m → α => g (E i) (E k)).card ≤ tgt.card := by
    refine Finset.card_le_card_of_injOn
      (fun E => ⟨fun t : {t : Fin m // t ≠ k} => E t.val, E k⟩) ?_ ?_
    · intro E hE
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hE
      simpa only [tgt, S, Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_univ, Set.mem_univ,
        true_and, Finset.coe_filter, Finset.mem_univ, Set.mem_ofPred_eq] using hE
    · intro E _ E' _ hEE
      simp only [Sigma.mk.injEq, heq_eq_eq] at hEE
      funext t
      by_cases ht : t = k
      · rw [ht]
        exact hEE.2
      · exact congrFun hEE.1 ⟨t, ht⟩
  refine hmap.trans ?_
  rw [Finset.card_sigma]
  refine (Finset.sum_le_sum fun f _ => h (f ⟨i, hik⟩)).trans_eq ?_
  simp only [S, Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fun,
    Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]

/-- The number of descendants of one offset within distance `R` of a given site. -/
private theorem card_near_le (K R : ℕ) (a p : Site 0 0) :
    (Finset.univ.filter fun e : Fin K × Fin K => siteDist p (shift K a e) ≤ R).card ≤
      (2 * R + 1) ^ 2 := by
  let q : ℤ × ℤ := (show ℤ from p.1 - (K : ZMod 0) * a.1, show ℤ from p.2 - (K : ZMod 0) * a.2)
  have htgt : (Finset.Icc (q.1 - R) (q.1 + R) ×ˢ Finset.Icc (q.2 - R) (q.2 + R)).card =
      (2 * R + 1) ^ 2 := by
    rw [Finset.card_product, Int.card_Icc, Int.card_Icc, sq]
    congr 1 <;> omega
  rw [← htgt]
  refine Finset.card_le_card_of_injOn (fun e => ((e.1.val : ℤ), (e.2.val : ℤ))) ?_ ?_
  · intro e he
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he
    have key : ∀ x y : ℤ, ∀ u v : ℤ, (x - (u + e.1.val)).natAbs + (y - (v + e.2.val)).natAbs ≤ R →
        ((x - u - R ≤ (e.1.val : ℤ) ∧ (e.1.val : ℤ) ≤ x - u + R) ∧
          (y - v - R ≤ (e.2.val : ℤ) ∧ (e.2.val : ℤ) ≤ y - v + R)) := by
      intro x y u v h
      omega
    rw [Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Finset.coe_Icc]
    unfold siteDist at he
    rw [ZMod.valMinAbs_def_zero, ZMod.valMinAbs_def_zero] at he
    exact key _ _ _ _ he
  · intro e _ e' _ h
    simp only [Prod.mk.injEq, Nat.cast_inj] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

/-- Separation of the distinct sites of a tuple of offsets at distance `ρ`. -/
@[expose] def Separated {m : ℕ} (ρ : ℝ) (b : Fin m → Site 0 0) : Prop :=
  ∀ i k, b i ≠ b k → ρ ≤ (siteDist (b i) (b k) : ℝ)

/-- The proportion of descendant tuples which are not separated (P2:L5418–5420). -/
theorem card_not_separated_le {m K : ℕ} (hK : 0 < K) (a : Fin m → Site 0 0) {ρ : ℝ}
    (hρ : 1 ≤ ρ) [DecidablePred fun E : Fin m → Fin K × Fin K =>
      ¬ Separated ρ (fun i => shift K (a i) (E i))] :
    ((Finset.univ.filter fun E : Fin m → Fin K × Fin K =>
        ¬ Separated ρ (fun i => shift K (a i) (E i))).card : ℝ) *
          (((K : ℝ) ^ 2)⁻¹) ^ m ≤
      9 * (m : ℝ) ^ 2 * ρ ^ 2 / (K : ℝ) ^ 2 := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h : (Finset.univ.filter fun E : Fin 0 → Fin K × Fin K =>
        ¬ Separated ρ (fun i => shift K (a i) (E i))) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun E _ => not_not.mpr fun i => i.elim0
    rw [h]
    simp
  set R := ⌊ρ⌋₊ with hR
  let B : Fin m → Fin m → Finset (Fin m → Fin K × Fin K) := fun i k =>
    Finset.univ.filter fun E =>
      i ≠ k ∧ siteDist (shift K (a i) (E i)) (shift K (a k) (E k)) ≤ R
  have hsub : (Finset.univ.filter fun E : Fin m → Fin K × Fin K =>
        ¬ Separated ρ (fun i => shift K (a i) (E i))) ⊆
      Finset.univ.biUnion fun i => Finset.univ.biUnion fun k => B i k := by
    intro E hE
    obtain ⟨-, hE⟩ := Finset.mem_filter.mp hE
    unfold Separated at hE
    push Not at hE
    obtain ⟨i, k, hne, hlt⟩ := hE
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨i, k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Nat.le_floor hlt.le⟩⟩
    rintro rfl
    exact hne rfl
  have hB : ∀ i k, (B i k).card ≤ (K * K) ^ (m - 1) * (2 * R + 1) ^ 2 := by
    intro i k
    by_cases hik : i = k
    · have h : B i k = ∅ := Finset.filter_eq_empty_iff.mpr fun E _ h => h.1 hik
      simp [h]
    have h := card_filter_pair_le (N := (2 * R + 1) ^ 2) hik
      (fun e e' : Fin K × Fin K => siteDist (shift K (a i) e) (shift K (a k) e') ≤ R)
      fun e => card_near_le K R (a k) (shift K (a i) e)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    refine le_trans (Finset.card_le_card fun E hE => ?_) h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hE).2.2⟩
  have hcard : (Finset.univ.filter fun E : Fin m → Fin K × Fin K =>
        ¬ Separated ρ (fun i => shift K (a i) (E i))).card ≤
      m * m * ((K * K) ^ (m - 1) * (2 * R + 1) ^ 2) := by
    refine (Finset.card_le_card hsub).trans ?_
    refine (Finset.card_biUnion_le_card_mul _ _ (m * ((K * K) ^ (m - 1) * (2 * R + 1) ^ 2))
      fun i _ => ?_).trans_eq ?_
    · refine (Finset.card_biUnion_le_card_mul _ _ _ fun k _ => hB i k).trans_eq ?_
      rw [Finset.card_univ, Fintype.card_fin]
    · rw [Finset.card_univ, Fintype.card_fin, mul_assoc]
  have hRρ : (2 * (R : ℝ) + 1) ≤ 3 * ρ := by
    have := Nat.floor_le (zero_le_one.trans hρ)
    rw [← hR] at this
    linarith
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hpow : ((K : ℝ) * K) ^ (m - 1) * (((K : ℝ) ^ 2)⁻¹) ^ m = ((K : ℝ) ^ 2)⁻¹ := by
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have hy : (K : ℝ) ^ 2 ≠ 0 := pow_ne_zero _ hK'.ne'
    rw [Nat.add_sub_cancel, show (K : ℝ) * K = (K : ℝ) ^ 2 from (sq _).symm]
    generalize (K : ℝ) ^ 2 = y at hy ⊢
    rw [pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hy, one_pow, one_mul]
  calc _ ≤ ((m * m * ((K * K) ^ (m - 1) * (2 * R + 1) ^ 2) : ℕ) : ℝ) *
          (((K : ℝ) ^ 2)⁻¹) ^ m := by gcongr
    _ = (m : ℝ) ^ 2 * (2 * (R : ℝ) + 1) ^ 2 *
          (((K : ℝ) * K) ^ (m - 1) * (((K : ℝ) ^ 2)⁻¹) ^ m) := by
        push_cast
        ring
    _ ≤ (m : ℝ) ^ 2 * (3 * ρ) ^ 2 * ((K : ℝ) ^ 2)⁻¹ := by
        rw [hpow]
        gcongr
    _ = _ := by ring

/-- A power of `H + l` is beaten by the number of descendants at level `l`. -/
theorem tendsto_descent {L : ℕ} (hL : 1 < L) {H : ℝ} (hH : 0 ≤ H) (N j : ℕ) :
    Tendsto (fun l : ℕ => (H + l) ^ N / ((L : ℝ) ^ (l - j)) ^ 2) atTop (𝓝 0) := by
  have hL' : (1 : ℝ) < (L : ℝ) ^ 2 := one_lt_pow₀ (by exact_mod_cast hL) two_ne_zero
  have hL0 : (0 : ℝ) < L := by exact_mod_cast zero_lt_one.trans hL
  have h := (tendsto_pow_const_div_const_pow_of_one_lt N hL').const_mul
    ((H + 1) ^ N * ((L : ℝ) ^ j) ^ 2)
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun l => by positivity) ?_ h
  filter_upwards [eventually_ge_atTop (max j 1)] with l hl
  have hjl : j ≤ l := (le_max_left _ _).trans hl
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast (le_max_right _ _).trans hl
  have hnum : (H + l) ^ N ≤ (H + 1) ^ N * (l : ℝ) ^ N := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) N
  have hden : ((L : ℝ) ^ (l - j)) ^ 2 = ((L : ℝ) ^ 2) ^ l / ((L : ℝ) ^ j) ^ 2 := by
    rw [eq_div_iff (by positivity), ← mul_pow, ← pow_add, Nat.sub_add_cancel hjl, ← pow_mul,
      ← pow_mul, mul_comm]
  rw [hden, div_div_eq_mul_div]
  calc (H + l) ^ N * ((L : ℝ) ^ j) ^ 2 / ((L : ℝ) ^ 2) ^ l
      ≤ (H + 1) ^ N * (l : ℝ) ^ N * ((L : ℝ) ^ j) ^ 2 / ((L : ℝ) ^ 2) ^ l := by gcongr
    _ = _ := by ring

end SigmaModel.TiltDegreeDescent
