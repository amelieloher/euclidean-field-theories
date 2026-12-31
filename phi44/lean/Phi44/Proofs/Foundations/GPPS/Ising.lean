module

public import Phi44.Statements.Foundations.Fnd.GPPS.Ising
import Phi44.Proofs.Foundations.GPPS.Ising.Copies
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # The finite Ising switching identity

GPPS Lemma 3.30, equation (3.6), by regrouping at fixed total current and
toggling the colors of a labelled subset in the smaller volume.
-/

open Finset
open scoped ENNReal NNReal symmDiff

namespace Phi44.Proofs
namespace Ising

open GPPS

variable {V : Type}

private noncomputable def cut (U : Finset V) (K : Edge V → ℝ≥0) (e : Edge V) : ℝ≥0 := by
  classical
  exact if valid U e then K e else 0

private noncomputable def weight (U : Finset V) (K : Edge V → ℝ≥0)
    (n : Current V) : ℝ≥0∞ :=
  n.prod fun e k => (cut U K e : ℝ≥0∞) ^ k / (k.factorial : ℝ≥0∞)

private theorem isingWeight_eq (U S : Finset V) (K : Edge V → ℝ≥0) (n : Current V) : by
    classical
    exact isingWeight U S K n = if IsingSources S n then weight U K n else 0 := by
  classical
  unfold isingWeight
  congr 1
  unfold bondWeight weight Finsupp.prod
  refine prod_congr rfl fun e he => ?_
  by_cases hd : e.IsDiag
  · have hn := Finsupp.mem_support_iff.mp he
    simp [hd, cut, valid, hn]
  · simp [hd, cut, valid]

private theorem weight_on_support (U : Finset V) (K : Edge V → ℝ≥0)
    (n m : Current V) (hm : m ≤ n) :
    weight U K m = ∏ e : n.support, (cut U K e.val : ℝ≥0∞) ^ m e.val /
      ((m e.val).factorial : ℝ≥0∞) := by
  classical
  have hs : m.support ⊆ n.support := fun e he =>
    Finsupp.mem_support_iff.mpr (Nat.ne_of_gt
      (lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he)) (hm e)))
  unfold weight
  rw [Finsupp.prod_of_support_subset m hs _ (fun e _ => by simp), ← prod_attach]
  rfl

private theorem factor_choose (a : ℝ≥0) (k l : ℕ) :
    ((a : ℝ≥0∞) ^ k / (k.factorial : ℝ≥0∞)) *
      ((a : ℝ≥0∞) ^ l / (l.factorial : ℝ≥0∞)) =
    ((a : ℝ≥0∞) ^ (k + l) / ((k + l).factorial : ℝ≥0∞)) * ((k + l).choose l : ℝ≥0∞) := by
  have hk : (k.factorial : ℝ≥0) ≠ 0 := by positivity
  have hl : (l.factorial : ℝ≥0) ≠ 0 := by positivity
  have hn : ((k + l).factorial : ℝ≥0) ≠ 0 := by positivity
  have hf : ((k + l).choose l : ℝ≥0) * (l.factorial : ℝ≥0) * (k.factorial : ℝ≥0) =
      ((k + l).factorial : ℝ≥0) := by
    exact_mod_cast (by
      simpa only [Nat.add_sub_cancel] using
        Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left l k) :
      (k + l).choose l * l.factorial * k.factorial = (k + l).factorial)
  have he : a ^ k / (k.factorial : ℝ≥0) * (a ^ l / (l.factorial : ℝ≥0)) =
      a ^ (k + l) / ((k + l).factorial : ℝ≥0) * ((k + l).choose l : ℝ≥0) := by
    field_simp
    rw [pow_add, ← hf]
    ring
  exact_mod_cast congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) he

private noncomputable def first (n : Current V) (q : Split n) : Current V := n - second n q

private theorem first_le (n : Current V) (q : Split n) : first n q ≤ n :=
  fun _ => Nat.sub_le _ _

private theorem first_add_second (n : Current V) (q : Split n) :
    first n q + second n q = n := by
  ext e
  exact Nat.sub_add_cancel (second_le n q e)

private theorem valid_mono {U U' : Finset V} (h : U' ⊆ U) {e : Edge V} :
    valid U' e → valid U e := fun he => ⟨he.1, fun _ hx => h (he.2 _ hx)⟩

private theorem weights_split (U U' : Finset V) (hU : U' ⊆ U) (K : Edge V → ℝ≥0)
    (n : Current V) (q : Split n) : by
    classical
    exact weight U K (first n q) * weight U' K (second n q) =
      if ∀ e : n.support, ¬ valid U' e.val → (q e).val = 0 then
        weight U K n * ∏ e : n.support, ((n e.val).choose (q e).val : ℝ≥0∞)
      else 0 := by
  classical
  rw [weight_on_support U K n _ (first_le n q), weight_on_support U' K n _ (second_le n q),
    ← prod_mul_distrib]
  by_cases h : ∀ e : n.support, ¬ valid U' e.val → (q e).val = 0
  · rw [ite_eq_left h, weight_on_support U K n n le_rfl, ← prod_mul_distrib]
    refine prod_congr rfl fun e _ => ?_
    have hsum : first n q e.val + second n q e.val = n e.val :=
      DFunLike.congr_fun (first_add_second n q) e.val
    have hc : (cut U' K e.val : ℝ≥0∞) ^ second n q e.val =
        (cut U K e.val : ℝ≥0∞) ^ second n q e.val := by
      by_cases he : valid U' e.val
      · simp [cut, he, valid_mono hU he]
      · simp [second_apply_mem, h e he]
    rw [hc, factor_choose, hsum, second_apply_mem]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨e, he, hq⟩ := h
    apply prod_eq_zero (mem_univ e)
    simp [cut, he, second_apply_mem, hq]

private theorem sources_first (n : Current V) (q : Split n) (S T : Finset V)
    (hm : IsingSources T (second n q)) :
    by classical exact IsingSources S (first n q) ↔ IsingSources (S ∆ T) n := by
  classical
  simp only [sources_iff_mark] at hm ⊢
  apply forall_congr'
  intro x
  have hs := degree_add_mod (first n q) (second n q) x
  rw [first_add_second, hm x] at hs
  rw [hs, mark_symmDiff]
  exact ⟨fun h => congrArg (· + mark T x) h, add_right_cancel⟩

private noncomputable def colorMass (U T : Finset V) (n : Current V) : ℝ≥0∞ := by
  classical
  exact ∑ A : Finset (Copy n), if A ⊆ allowed U n ∧
    (∀ x, boundary (copyEdge n) A x = mark T x) then 1 else 0

private theorem colorMass_switch (U T : Finset V) (n : Current V) : by
    classical
    exact colorMass U T n = if IsingPairing U T n then colorMass U ∅ n else 0 := by
  classical
  by_cases h : IsingPairing U T n
  · rw [ite_eq_left h]
    obtain ⟨B, hB, hboundary⟩ := (exists_color_iff_pairing U T n).mpr h
    let toggle : Finset (Copy n) ≃ Finset (Copy n) :=
      { toFun := fun A => A ∆ B
        invFun := fun A => A ∆ B
        left_inv := fun A => symmDiff_symmDiff_cancel_right B A
        right_inv := fun A => symmDiff_symmDiff_cancel_right B A }
    unfold colorMass
    refine Fintype.sum_equiv toggle _ _ (fun A => ?_)
    change (if A ⊆ allowed U n ∧ (∀ x, boundary (copyEdge n) A x = mark T x) then (1 : ℝ≥0∞) else 0) =
      if A ∆ B ⊆ allowed U n ∧ (∀ x, boundary (copyEdge n) (A ∆ B) x = mark ∅ x)
      then 1 else 0
    apply if_congr _ rfl rfl
    have hsub (C : Finset (Copy n)) (hc : C ⊆ allowed U n) : C ∆ B ⊆ allowed U n :=
      symmDiff_subset_union.trans (union_subset hc hB)
    have hiff : A ⊆ allowed U n ↔ A ∆ B ⊆ allowed U n := by
      refine ⟨hsub A, fun hA => ?_⟩
      simpa only [symmDiff_symmDiff_cancel_right] using hsub (A ∆ B) hA
    rw [← hiff, and_congr_right_iff]
    intro _
    apply forall_congr'
    intro x
    rw [boundary_symmDiff, hboundary, mark_empty]
    rw [← bit_add_self (mark T x)]
    exact ⟨fun h => congrArg (· + mark T x) h, add_right_cancel⟩
  · rw [ite_eq_right h]
    unfold colorMass
    refine sum_eq_zero fun A _ => ite_eq_right fun ⟨ha, hb⟩ => ?_
    exact h ((exists_color_iff_pairing U T n).mp ⟨A, ha, hb⟩)

private theorem sum_counts (n : Current V) (f : Split n → ℝ≥0∞) : by
    classical
    exact (∑ A : Finset (Copy n), f (counts A)) =
      ∑ q : Split n, (∏ e : n.support, ((n e.val).choose (q e).val : ℝ≥0∞)) * f q := by
  classical
  calc
    _ = ∑ q : Split n, ∑ A : {A : Finset (Copy n) // counts A = q}, f q := by
      rw [← Fintype.sum_fiberwise (fun A : Finset (Copy n) => counts A) (fun A => f (counts A))]
      exact sum_congr rfl fun q _ => sum_congr rfl fun A _ => congrArg f A.property
    _ = _ := by
      refine sum_congr rfl fun q _ => ?_
      rw [sum_const, card_univ, card_counts, nsmul_eq_mul, Nat.cast_prod]

private theorem colorMass_eq_splits (U T : Finset V) (n : Current V) : by
    classical
    exact colorMass U T n = ∑ q : Split n, (∏ e : n.support, ((n e.val).choose (q e).val : ℝ≥0∞)) *
      (if (∀ e : n.support, ¬ valid U e.val → (q e).val = 0) ∧ IsingSources T (second n q)
        then 1 else 0) := by
  classical
  unfold colorMass
  let f : Split n → ℝ≥0∞ := fun q =>
    if (∀ e : n.support, ¬ valid U e.val → (q e).val = 0) ∧ IsingSources T (second n q)
    then 1 else 0
  change _ = ∑ q : Split n, _ * f q
  rw [← sum_counts]
  exact sum_congr rfl fun A _ => by
    simp only [f, ← allowed_iff_counts, sources_iff_mark, boundary_counts]

private theorem split_mass (U U' : Finset V) (hU : U' ⊆ U) (S T : Finset V)
    (K : Edge V → ℝ≥0) (n : Current V) : by
    classical
    exact (∑ q : Split n, isingWeight U S K (first n q) * isingWeight U' T K (second n q)) =
      if IsingSources (S ∆ T) n then weight U K n * colorMass U' T n else 0 := by
  classical
  by_cases h : IsingSources (S ∆ T) n
  · rw [ite_eq_left h, colorMass_eq_splits, mul_sum]
    refine sum_congr rfl fun q _ => ?_
    by_cases hq : IsingSources T (second n q)
    · rw [isingWeight_eq, isingWeight_eq, ite_eq_left hq, ite_eq_left ((sources_first n q S T hq).mpr h),
        weights_split U U' hU]
      by_cases hvalid : ∀ e : n.support, ¬ valid U' e.val → (q e).val = 0
      · rw [ite_eq_left hvalid, ite_eq_left ⟨hvalid, hq⟩, mul_one]
      · simp only [hvalid, false_and, ite_false, mul_zero]
    · simp only [isingWeight_eq, hq, ite_false, mul_zero, and_false]
  · rw [ite_eq_right h]
    refine sum_eq_zero fun q _ => ?_
    by_cases hq : IsingSources T (second n q)
    · have hfirst := mt (sources_first n q S T hq).mp h
      simp [isingWeight_eq, hfirst]
    · simp [isingWeight_eq, hq]

private noncomputable def splitsEquiv : (Σ n : Current V, Split n) ≃ Current V × Current V := by
  classical
  refine Equiv.ofBijective (fun p => (first p.1 p.2, second p.1 p.2)) ⟨?_, ?_⟩
  · rintro ⟨n, q⟩ ⟨m, r⟩ h
    have hn := congrArg (fun p : Current V × Current V => p.1 + p.2) h
    change first n q + second n q = first m r + second m r at hn
    rw [first_add_second, first_add_second] at hn
    subst m
    congr 1
    funext e
    apply Fin.ext
    have he := DFunLike.congr_fun (congrArg Prod.snd h) e.val
    change second n q e.val = second n r e.val at he
    rwa [second_apply_mem, second_apply_mem] at he
  · rintro ⟨a, b⟩
    let n := a + b
    have hb : b ≤ n := fun e => Nat.le_add_left _ _
    let q : Split n := fun e => ⟨b e.val, Nat.lt_succ_of_le (hb e.val)⟩
    have he : second n q = b := by
      ext e
      by_cases hs : e ∈ n.support
      · exact second_apply_mem n q ⟨e, hs⟩
      · rw [second_apply_notMem n q e hs]
        exact (Nat.eq_zero_of_le_zero ((hb e).trans_eq (Finsupp.notMem_support_iff.mp hs))).symm
    refine ⟨⟨n, q⟩, Prod.ext ?_ he⟩
    ext e
    change n e - second n q e = a e
    rw [he]
    exact Nat.add_sub_cancel _ _

private theorem tsum_split (f : Current V → Current V → ℝ≥0∞) : by
    classical
    exact (∑' (a : Current V) (b : Current V), f a b) =
      ∑' n : Current V, ∑ q : Split n, f (first n q) (second n q) := by
  classical
  rw [← ENNReal.tsum_prod]
  rw [← (splitsEquiv (V := V)).tsum_eq (fun p => f p.1 p.2)]
  rw [ENNReal.tsum_sigma']
  exact tsum_congr fun n => tsum_fintype _

end Ising

open GPPS Ising

/-- GPPS Lemma 3.30, equation (3.6). -/
public theorem gppsIsingSwitching_of : GPPSIsingSwitching.Stmt := by
  classical
  intro V U U' S T hU _ _ K F _
  rw [tsum_split, tsum_split]
  refine tsum_congr fun n => ?_
  have hempty : S ∆ T ∆ (∅ : Finset V) = S ∆ T := symmDiff_bot _
  simp only [first_add_second, ← sum_mul, split_mass U U' hU, hempty]
  by_cases hs : IsingSources (S ∆ T) n
  · simp only [hs, ite_true, colorMass_switch U' T n]
    by_cases hp : IsingPairing U' T n
    · simp only [hp, ite_true]
    · simp only [hp, ite_false, mul_zero, zero_mul]
  · simp only [hs, ite_false, zero_mul]

end Phi44.Proofs
