module

public import Phi44Eps.Defs.S5.Moments
import Phi44Eps.Proofs.S5.Signs.SignSum
import Phi44Eps.Proofs.S6.TwoCurrents.PairSum
import Phi44Eps.Proofs.S6.TwoCurrents.Parity
import Phi44Eps.Proofs.S6.TwoCurrents.Regroup
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Two interactions: the bound for signs

Paper `paper/phi44eps.tex`, lines 820–828 (proof of Lemma 5.2). Let `K = J - J'`. A current with the couplings `J' + K` is a sum `k + l` of a current `k` with the
couplings `J'` and a current `l` with the couplings `K` (`currentSum_add`). At fixed `l` the switching lemma is applied to `k` and to a second current `k'` with the
couplings `J'`, and `U` is the cluster of `x` in `k + k'`.

* The terms with `y ∈ U` add up to `Z'Z G'(x,y)`.
* If `y ∉ U`, then some bond of `l` meets `U`, since `x` and `y` are in one cluster of `k + k' + l`. So the terms do not decrease if they are multiplied by the sum of
  `l_{uv}` over `u ∈ U` and all `v ≠ u`. The factor `l_{uv}` removes one unit from `l` and leaves the coupling `K(u,v)` (`tsum_bond_mul`).
-/

public section

open Finset MeasureTheory
open scoped symmDiff ENNReal

namespace Phi44Eps.Proofs.Comparison

open TwoCurrents

variable {V : Type} [Fintype V] [DecidableEq V] {J K : Matrix V V ℝ}

/-! ### Currents of a sum of two matrices -/

omit [Fintype V] [DecidableEq V] in
private theorem bondCoupling_add (J K : Matrix V V ℝ) (e : Bond V) : bondCoupling (J + K) e = bondCoupling J e + bondCoupling K e := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [bondCoupling, Sym2.lift_mk, Matrix.add_apply]
    ring

private theorem pow_div_factorial_add (a b : ℝ) (n : ℕ) :
    (a + b) ^ n / n.factorial = ∑ j ∈ Iic n, a ^ j / j.factorial * (b ^ (n - j) / (n - j).factorial) := by
  rw [add_pow, sum_div, ← Nat.range_succ_eq_Iic]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hj)
  rw [Nat.cast_choose ℝ hj']
  have h1 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  field_simp

/-- The binomial formula for the weights. -/
private theorem weight_add (J K : Matrix V V ℝ) (m : Current V) :
    m.weight (J + K) = ∑ k ∈ Iic m, k.weight J * (m - k).weight K := by
  have h : Iic m = Fintype.piFinset fun e => Iic (m e) := by
    ext k
    simp only [mem_Iic, Fintype.mem_piFinset, Pi.le_def]
  simp only [Current.weight, bondCoupling_add, pow_div_factorial_add, prod_univ_sum, h, prod_mul_distrib, Pi.sub_apply]

private theorem symmDiff_eq_iff {A B C : Finset V} : B ∆ C = A ↔ C = A ∆ B := by
  constructor
  · rintro rfl
    rw [symmDiff_comm B C, symmDiff_symmDiff_cancel_right]
  · rintro rfl
    rw [symmDiff_comm A B, symmDiff_symmDiff_cancel_left]

/-- The currents with the couplings `K + J` are the sums `l + k`. -/
private theorem currentSum_add (hJ : J.IsSymm) (hK : K.IsSymm) (A : Finset V) :
    currentSum (K + J) A = ∑' l : Current V, l.weight K * currentSum J (A ∆ l.sources) := by
  let f : Current V × Current V → ℝ := fun p => if p.1.sources ∆ p.2.sources = A then p.1.weight K * p.2.weight J else 0
  have hf : Summable f := by
    refine Summable.of_norm_bounded
      ((summable_abs_weight hK).mul_of_nonneg (summable_abs_weight hJ) (fun _ => abs_nonneg _) fun _ => abs_nonneg _) fun p => ?_
    dsimp only [f]
    split_ifs
    · rw [Real.norm_eq_abs, abs_mul]
    · rw [norm_zero]; positivity
  have h1 : currentSum (K + J) A = ∑' p, f p := by
    rw [tsum_pairs_eq hf]
    refine tsum_congr fun m => ?_
    have h : ∀ k ∈ Iic m, f (k, m - k) = if m.sources = A then k.weight K * (m - k).weight J else 0 := fun k hk => by
      dsimp only [f]
      rw [← sources_add, add_sub_current (mem_Iic.1 hk)]
    rw [sum_congr rfl h]
    split_ifs
    · exact weight_add K J m
    · exact sum_const_zero.symm
  rw [h1, hf.tsum_prod]
  refine tsum_congr fun l => ?_
  rw [currentSum, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  simp only [f, symmDiff_eq_iff, mul_ite, mul_zero]

private theorem currentSum_bounded (J : Matrix V V ℝ) : ∃ C, ∀ A, |currentSum J A| ≤ C := by
  refine ⟨∑ A, |currentSum J A|, fun A => single_le_sum (f := fun A => |currentSum J A|) (fun _ _ => abs_nonneg _) (mem_univ A)⟩

private theorem summable_weight_mul (hK : K.IsSymm) {f : Current V → ℝ} (hf : ∃ C, ∀ l, |f l| ≤ C) : Summable fun l => l.weight K * f l := by
  obtain ⟨C, hC⟩ := hf
  refine Summable.of_norm_bounded ((summable_abs_weight hK).mul_right C) fun l => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hC l) (abs_nonneg _)

/-! ### One unit of a current -/

/-- The current with one unit on the bond `e`. -/
private def unit (e : Bond V) : Current V := fun e' => if e' = e then 1 else 0

private theorem sources_unit {u v : V} (h : ¬ s(u, v).IsDiag) : (unit ⟨s(u, v), h⟩).sources = oddSites ![u, v] := by
  have huv : u ≠ v := fun h' => h (Sym2.mk_isDiag_iff.2 h')
  ext w
  have hd : (unit ⟨s(u, v), h⟩).degree w = if w ∈ s(u, v) then 1 else 0 := by
    rw [Current.degree, sum_eq_single ⟨s(u, v), h⟩]
    · simp [unit]
    · intro e _ he
      simp [unit, he]
    · exact fun hc => absurd (mem_univ _) hc
  rw [Current.sources, mem_filter, hd, oddSites_pair huv, mem_insert, mem_singleton, ← Sym2.mem_iff]
  by_cases hw : w ∈ s(u, v) <;> simp only [hw, mem_univ, ite_true, ite_false, true_and, odd_one, Nat.not_odd_zero]

/-- The factor `l_e` removes one unit from the current and leaves the coupling. -/
private theorem weight_unit (K : Matrix V V ℝ) (e : Bond V) (l : Current V) :
    ((l + unit e) e : ℝ) * (l + unit e).weight K = bondCoupling K e * l.weight K := by
  have h : ∀ k : Current V, k.weight K =
      bondCoupling K e ^ k e / (k e).factorial * ∏ e' ∈ univ.erase e, bondCoupling K e' ^ k e' / (k e').factorial := fun k =>
    (mul_prod_erase univ _ (mem_univ e)).symm
  have h' : ∏ e' ∈ univ.erase e, bondCoupling K e' ^ (l + unit e) e' / ((l + unit e) e').factorial =
      ∏ e' ∈ univ.erase e, bondCoupling K e' ^ l e' / (l e').factorial :=
    prod_congr rfl fun e' he' => by simp [unit, ne_of_mem_erase he']
  rw [h (l + unit e), h l, h']
  have he : (l + unit e) e = l e + 1 := by simp [unit]
  rw [he, Nat.factorial_succ, pow_succ]
  push_cast
  have h1 : ((l e).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h2 : (l e : ℝ) + 1 ≠ 0 := by positivity
  field_simp

private theorem hasSum_bond_mul (hK : K.IsSymm) (e : Bond V) {f : Current V → ℝ} (hf : ∃ C, ∀ l, |f l| ≤ C) :
    HasSum (fun l : Current V => l.weight K * ((l e : ℝ) * f l)) (bondCoupling K e * ∑' l, l.weight K * f (l + unit e)) := by
  obtain ⟨C, hC⟩ := hf
  have hi : Function.Injective fun l : Current V => l + unit e := add_left_injective (unit e)
  rw [← hi.hasSum_iff]
  · have h := ((summable_weight_mul hK (f := fun l => f (l + unit e)) ⟨C, fun l => hC _⟩).hasSum).mul_left (bondCoupling K e)
    refine h.congr_fun fun l => ?_
    simp only [Function.comp_apply]
    linear_combination f (l + unit e) * weight_unit K e l
  · intro l hl
    have h0 : l e = 0 := by
      by_contra h0
      refine hl ⟨l - unit e, funext fun e' => ?_⟩
      by_cases he : e' = e
      · subst he
        simp only [unit, Pi.add_apply, Pi.sub_apply, ite_true]
        omega
      · simp [unit, he]
    simp [h0]

/-! ### The terms with `y` outside the cluster -/

/-- `l_{uv}` as a function of two sites, zero for `u = v`. -/
private def units (l : Current V) (p : V × V) : ℕ := if h : ¬ s(p.1, p.2).IsDiag then l ⟨s(p.1, p.2), h⟩ else 0

/-- If `y` is not in the cluster of `x` in `m`, but `x` and `y` are the sources of `m + l`, then a bond of `l` meets the cluster. -/
private theorem one_le_units {m l : Current V} {x y : V} (h : m.sources = oddSites ![x, y] ∆ l.sources) (hy : y ∉ m.cluster x) :
    ∃ p : V × V, p.1 ∈ m.cluster x ∧ 1 ≤ units l p := by
  by_contra! hc
  have hs : (m + l).sources = oddSites ![x, y] := by rw [sources_add, h, symmDiff_symmDiff_cancel_right]
  have hr := mem_cluster.1 (mem_cluster_of_sources hs)
  refine hy ?_
  have key : ∀ a, (m + l).graph.Reachable x a → a ∈ m.cluster x := by
    rintro a ⟨w⟩
    have : ∀ (b c : V) (_ : (m + l).graph.Walk b c), b ∈ m.cluster x → c ∈ m.cluster x := by
      intro b c w
      induction w with
      | nil => exact id
      | @cons b d _ hadj _ ih =>
        intro hb
        refine ih ?_
        obtain ⟨hd, hpos⟩ := hadj
        have hl : l ⟨s(b, d), hd⟩ = 0 := by
          have h1 := hc (b, d) hb
          have h2 : units l (b, d) = l ⟨s(b, d), hd⟩ := dite_eq_left hd
          rw [h2] at h1
          omega
        have hm : m.graph.Adj b d := ⟨hd, by simpa [hl] using hpos⟩
        exact mem_cluster_trans hb (mem_cluster.2 hm.reachable)
    exact this x a w (m.self_mem_cluster x)
  exact key y hr

private theorem pairSum_finsetSum (hJ : J.IsSymm) (A B : Finset V) {ι : Type*} (s : Finset ι) {F : ι → Current V → Current V → ℝ}
    (hF : ∀ i, ∃ C, ∀ k k', |F i k k'| ≤ C) : pairSum J A B (fun k k' => ∑ i ∈ s, F i k k') = ∑ i ∈ s, pairSum J A B (F i) := by
  simp only [pairSum]
  rw [← Summable.tsum_finsetSum fun i _ => summable_pairTerm hJ A B (hF i)]
  refine tsum_congr fun p => ?_
  unfold pairTerm
  split_ifs
  · exact mul_sum _ _ _
  · exact sum_const_zero.symm

open Classical in
/-- The pairs for which `v` is in the cluster of `u`. -/
private theorem pairSum_mem_cluster (hJ : J.IsSymm) (A : Finset V) (u v : V) :
    pairSum J A ∅ (fun k k' => if v ∈ (k + k').cluster u then 1 else 0) =
      currentSum J (A ∆ oddSites ![u, v]) * currentSum J (oddSites ![u, v]) := by
  rw [pairSum_switch hJ A ∅ (oddSites ![u, v]) (F := fun m => if v ∈ m.cluster u then 1 else 0) ⟨1, fun m => by split_ifs <;> simp⟩
    fun m _ h0 => evenOnClusters_pair (by by_contra hc; exact h0 (ite_eq_right hc)),
    show (∅ : Finset V) ∆ oddSites ![u, v] = oddSites ![u, v] from bot_symmDiff _,
    pairSum_congr J (F' := fun _ _ => 1) fun k k' _ hk' => ?_, pairSum_const hJ, one_mul]
  exact ite_eq_left (mem_cluster_add_right (mem_cluster_of_sources hk'))

/-- The bound at a fixed current `l`. -/
private theorem fixed_bound (hJ : IsFerromagnetic J) (l : Current V) (x y : V) :
    currentSum J (oddSites ![x, y] ∆ l.sources) * currentPartition J ≤
      currentSum J (∅ ∆ l.sources) * currentSum J (oddSites ![x, y]) +
        ∑ p : V × V, currentSum J (oddSites ![x, p.1]) * ((units l p : ℝ) * currentSum J (oddSites ![p.1, y] ∆ l.sources)) := by
  classical
  set A := oddSites ![x, y] ∆ l.sources with hA
  let F : V → Current V → Current V → ℝ := fun v k k' => if v ∈ (k + k').cluster x then 1 else 0
  have hF : ∀ v, ∃ C, ∀ k k', |F v k k'| ≤ C := fun v => ⟨1, fun k k' => by dsimp only [F]; split_ifs <;> simp⟩
  have hF' : ∀ p : V × V, ∃ C, ∀ k k', |(units l p : ℝ) * F p.1 k k'| ≤ C := fun p =>
    ⟨|(units l p : ℝ)|, fun k k' => by dsimp only [F]; split_ifs <;> simp⟩
  have h1 : pairSum J A ∅ (fun _ _ => 1) - pairSum J A ∅ (F y) ≤ ∑ p : V × V, (units l p : ℝ) * pairSum J A ∅ (F p.1) := by
    simp only [← pairSum_mul_left]
    rw [← pairSum_finsetSum hJ.1 A ∅ univ hF', ← pairSum_sub hJ.1 _ _ ⟨1, fun _ _ => by simp⟩ (hF y)]
    refine (summable_pairTerm hJ.1 _ _ ⟨2, fun k k' => ?_⟩).tsum_le_tsum (fun q => ?_) ?_
    · dsimp only [F]; split_ifs <;> norm_num
    · unfold pairTerm
      split_ifs with hq
      · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (weight_nonneg hJ _) (weight_nonneg hJ _))
        have h0 : ∀ p ∈ (univ : Finset (V × V)), 0 ≤ (units l p : ℝ) * F p.1 q.1 q.2 := fun p _ =>
          mul_nonneg (Nat.cast_nonneg _) (by dsimp only [F]; split_ifs <;> norm_num)
        by_cases hy : y ∈ (q.1 + q.2).cluster x
        · simpa [F, hy] using sum_nonneg h0
        · have hs : (q.1 + q.2).sources = oddSites ![x, y] ∆ l.sources := by
            rw [sources_add, hq.1, hq.2]
            exact symmDiff_bot _
          obtain ⟨p, hp, hp'⟩ := one_le_units hs hy
          refine le_trans ?_ (single_le_sum h0 (mem_univ p))
          simpa [F, hy, hp] using hp'
      · exact le_rfl
    · have hs := summable_sum (s := (univ : Finset (V × V))) fun p _ => summable_pairTerm hJ.1 A ∅ (hF' p)
      refine hs.congr fun q => ?_
      unfold pairTerm
      split_ifs
      · exact (mul_sum _ _ _).symm
      · simp
  have h2 : pairSum J A ∅ (F y) = currentSum J (∅ ∆ l.sources) * currentSum J (oddSites ![x, y]) := by
    have := pairSum_mem_cluster hJ.1 A x y
    rw [hA, symmDiff_comm _ l.sources, symmDiff_symmDiff_cancel_right] at this
    rw [show (∅ : Finset V) ∆ l.sources = l.sources from bot_symmDiff _, hA, symmDiff_comm _ l.sources, ← this]
  have h3 (u : V) : pairSum J A ∅ (F u) = currentSum J (oddSites ![u, y] ∆ l.sources) * currentSum J (oddSites ![x, u]) := by
    have he : A ∆ oddSites ![x, u] = oddSites ![u, y] ∆ l.sources := by
      rw [hA, symmDiff_right_comm, symmDiff_comm (oddSites ![x, y]), oddSites_comm x u, oddSites_symmDiff_cancel]
    rw [← he]
    exact pairSum_mem_cluster hJ.1 A x u
  rw [pairSum_const hJ.1, one_mul, ← currentPartition_eq, h2] at h1
  simp only [h3] at h1
  have h4 : ∑ p : V × V, (units l p : ℝ) * (currentSum J (oddSites ![p.1, y] ∆ l.sources) * currentSum J (oddSites ![x, p.1])) =
      ∑ p : V × V, currentSum J (oddSites ![x, p.1]) * ((units l p : ℝ) * currentSum J (oddSites ![p.1, y] ∆ l.sources)) :=
    sum_congr rfl fun p _ => by ring
  linarith

/-- The sum over `l` with the factor `l_{uv}`. -/
private theorem hasSum_units (hJ : IsFerromagnetic J) (hK : K.IsSymm) (p : V × V) (y : V) :
    HasSum (fun l : Current V => l.weight K * ((units l p : ℝ) * currentSum J (oddSites ![p.1, y] ∆ l.sources)))
      (if p.1 = p.2 then 0 else K p.1 p.2 * currentSum (K + J) (oddSites ![p.2, y])) := by
  obtain ⟨u, v⟩ := p
  dsimp only
  by_cases huv : u = v
  · have h0 (l : Current V) : units l (u, v) = 0 := by simp [units, huv]
    rw [ite_eq_left huv]
    simp only [h0, Nat.cast_zero, zero_mul, mul_zero]
    exact hasSum_zero
  have hd : ¬ s(u, v).IsDiag := fun h => huv (Sym2.mk_isDiag_iff.1 h)
  have hu (l : Current V) : units l (u, v) = l ⟨s(u, v), hd⟩ := dite_eq_left hd
  obtain ⟨C, hC⟩ := currentSum_bounded J
  have h := hasSum_bond_mul hK ⟨s(u, v), hd⟩ (f := fun l => currentSum J (oddSites ![u, y] ∆ l.sources)) ⟨C, fun l => hC _⟩
  rw [bondCoupling_mk hK] at h
  simp only [hu, huv, ite_false]
  rw [currentSum_add hJ.1 hK]
  convert h using 5 with l
  rw [sources_add, sources_unit, symmDiff_comm l.sources, ← symmDiff_assoc, symmDiff_comm (oddSites ![u, y]), oddSites_comm u v,
    oddSites_symmDiff_cancel]

/-- **Two interactions, for sums over currents.** -/
private theorem currentSum_compare (hJ : IsFerromagnetic J) (hK : IsFerromagnetic K) (x y : V) :
    currentSum (K + J) (oddSites ![x, y]) * currentPartition J ≤
      currentPartition (K + J) * currentSum J (oddSites ![x, y]) +
        ∑ p : V × V, currentSum J (oddSites ![x, p.1]) * if p.1 = p.2 then 0 else K p.1 p.2 * currentSum (K + J) (oddSites ![p.2, y]) := by
  obtain ⟨C, hC⟩ := currentSum_bounded J
  have hs (A : Finset V) : HasSum (fun l : Current V => l.weight K * currentSum J (A ∆ l.sources)) (currentSum (K + J) A) := by
    rw [currentSum_add hJ.1 hK.1]
    exact (summable_weight_mul hK.1 ⟨C, fun l => hC _⟩).hasSum
  refine hasSum_le (fun l => ?_) ((hs (oddSites ![x, y])).mul_right (currentPartition J))
    (((hs ∅).mul_right (currentSum J (oddSites ![x, y]))).add
      (hasSum_sum fun p (_ : p ∈ (univ : Finset (V × V))) => (hasSum_units hJ hK.1 p y).mul_left (currentSum J (oddSites ![x, p.1]))))
  refine le_trans (le_of_eq (mul_assoc _ _ _)) ((mul_le_mul_of_nonneg_left (fixed_bound hJ l x y) (weight_nonneg hK l)).trans (le_of_eq ?_))
  rw [mul_add, mul_sum, mul_assoc]
  congr 1
  exact sum_congr rfl fun p _ => by ring

/-- **Two interactions, for signs** (lines 820–828). The sum runs over `u ≠ v`. -/
theorem pairMoment_compare_signs {J J' : Matrix V V ℝ} (hJ : IsFerromagnetic J) (hJ' : IsFerromagnetic J') (hle : ∀ x y, x ≠ y → J' x y ≤ J x y)
    (x y : V) :
    pairMoment (ferroLaw ⊤ 1 J 0) x y - pairMoment (ferroLaw ⊤ 1 J' 0) x y ≤
      ∑ u, ∑ v, pairMoment (ferroLaw ⊤ 1 J' 0) x u * (if u = v then 0 else J u v - J' u v) * pairMoment (ferroLaw ⊤ 1 J 0) v y := by
  have hK : IsFerromagnetic (J - J') := ⟨hJ.1.sub hJ'.1, fun u v huv => sub_nonneg.2 (hle u v huv)⟩
  have hZ := currentPartition_pos hJ.1
  have hZ' := currentPartition_pos hJ'.1
  have hG {L : Matrix V V ℝ} (hL : IsFerromagnetic L) (u v : V) :
      pairMoment (ferroLaw ⊤ 1 L 0) u v = currentSum L (oddSites ![u, v]) / currentPartition L := by
    rw [← ferroExpect_eq_currentSum hL.1]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ferroExpect, pairMoment]
  have key := currentSum_compare hJ' hK x y
  rw [sub_add_cancel] at key
  have hR (u v : V) : pairMoment (ferroLaw ⊤ 1 J' 0) x u * (if u = v then 0 else J u v - J' u v) * pairMoment (ferroLaw ⊤ 1 J 0) v y =
      (currentSum J' (oddSites ![x, u]) * if u = v then 0 else (J - J') u v * currentSum J (oddSites ![v, y])) /
        (currentPartition J * currentPartition J') := by
    rw [hG hJ, hG hJ']
    split_ifs
    · simp
    · rw [Matrix.sub_apply]
      field_simp
  simp only [hR, ← sum_div]
  rw [hG hJ, hG hJ', div_sub_div _ _ hZ.ne' hZ'.ne', div_le_div_iff_of_pos_right (mul_pos hZ hZ')]
  rw [Fintype.sum_prod_type] at key
  linarith

end Phi44Eps.Proofs.Comparison
