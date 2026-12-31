module

public import SigmaModel.Statements.Count.NearParts

/-! Grouping nonnegative absolute series with load and item-count cuts (L7062–L7071). -/

public section

open scoped ENNReal

namespace SigmaModel.CountRawTail

/-- The absolute mass of a series restricted to one key and the discarded indices. -/
@[expose] noncomputable def discardedMass {I K : Type*} (key : I → K) (load : K → ℕ)
    (items : I → ℕ) (N : I → ℝ) (A : ℕ) (k : K) (i : I) : ℝ :=
  open Classical in
  if key i = k ∧ (A < load k ∨ A < items i) then N i else 0

/-- Finite sums of a nonnegative real majorant control its extended-real sum. -/
theorem ofReal_tsum_le_of_sum_le {I : Type*} (f : I → ℝ) (B : ℝ)
    (hf : ∀ i, 0 ≤ f i) (hB : ∀ Y : Finset I, ∑ i ∈ Y, f i ≤ B) :
    (∑' i, ENNReal.ofReal (f i)) ≤ ENNReal.ofReal B := by
  rw [ENNReal.tsum_eq_iSup_sum]
  exact iSup_le fun Y => by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hf i)]
    exact ENNReal.ofReal_le_ofReal (hB Y)

private theorem count_le_pow (k : ℕ) : (k : ℝ) + 1 ≤ 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.cast_succ, pow_succ]
    linarith [Nat.cast_nonneg (α := ℝ) k]

/-- A uniform tail factor for either the load or item-count cut. -/
theorem cut_le (A l m : ℕ) (h : A < l ∨ A < m) :
    (A : ℝ) + 1 ≤ Real.exp l * 2 ^ m := by
  have he : 1 ≤ Real.exp (l : ℝ) := Real.one_le_exp (Nat.cast_nonneg _)
  have hm : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  rcases h with h | h
  · have hl : (A : ℝ) ≤ l := by exact_mod_cast h.le
    exact (show (A : ℝ) + 1 ≤ (l : ℝ) + 1 by linarith).trans
      ((Real.add_one_le_exp _).trans (le_mul_of_one_le_right (by positivity) hm))
  · have hm' : (A : ℝ) ≤ m := by exact_mod_cast h.le
    exact (show (A : ℝ) + 1 ≤ (m : ℝ) + 1 by linarith).trans
      ((count_le_pow m).trans (le_mul_of_one_le_left (by positivity) he))

open Classical in
/-- Grouping by keys and retaining only the tail loses at least a factor `1/(A+1)`.
The predicate allows the site test of a cover to be imposed on the key. -/
theorem discardedMass_bound {I K : Type*} (key : I → K) (load : K → ℕ)
    (items : I → ℕ) (N : I → ℝ) (ok : K → Prop) (p B : ℝ) (A : ℕ)
    (hN : ∀ i, 0 ≤ N i) (hB : ∀ Y : Finset I, (∀ i ∈ Y, ok (key i)) →
      ∑ i ∈ Y, Real.exp ((p + 1) * load (key i)) * 2 ^ items i * N i ≤ B)
    (hs : ∀ k, Summable (discardedMass key load items N A k)) :
    (∑' k, if ok k then ENNReal.ofReal (Real.exp (p * load k)) *
      ENNReal.ofReal (∑' i, discardedMass key load items N A k i) else 0) ≤
      ENNReal.ofReal (B / ((A : ℝ) + 1)) := by
  classical
  let f (i : I) := if ok (key i) then
    Real.exp ((p + 1) * load (key i)) * 2 ^ items i * N i else 0
  have hf : ∀ i, 0 ≤ f i := by
    intro i
    dsimp [f]
    split_ifs
    · exact mul_nonneg (by positivity) (hN i)
    · exact le_rfl
  have hfB : ∀ Y : Finset I, ∑ i ∈ Y, f i ≤ B := by
    intro Y
    simpa only [f, Finset.sum_filter] using
      hB (Y.filter fun i => ok (key i)) (fun i hi => (Finset.mem_filter.mp hi).2)
  have hnon (k : K) (i : I) : 0 ≤ discardedMass key load items N A k i := by
    unfold discardedMass
    split_ifs <;> simp_all
  let q : ℝ := ((A : ℝ) + 1)⁻¹
  have hq : 0 ≤ q := by positivity
  have hpoint (k : K) (i : I) :
      (if ok k then ENNReal.ofReal (Real.exp (p * load k)) *
        ENNReal.ofReal (discardedMass key load items N A k i) else 0) ≤
      if k = key i then ENNReal.ofReal q * ENNReal.ofReal (f i) else 0 := by
    by_cases hk : key i = k
    · subst k
      by_cases ho : ok (key i)
      · simp only [ho, ite_true, discardedMass, true_and, f]
        split_ifs with hcut
        · rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hq]
          apply ENNReal.ofReal_le_ofReal
          have hcut' := cut_le A (load (key i)) (items i) hcut
          have ht : Real.exp ((p + 1) * load (key i)) =
              Real.exp (p * load (key i)) * Real.exp (load (key i)) := by
            rw [add_mul, one_mul, Real.exp_add]
          rw [ht]
          dsimp [q]
          apply (le_inv_mul_iff₀ (by positivity : 0 < (A : ℝ) + 1)).2
          calc
            ((A : ℝ) + 1) * (Real.exp (p * load (key i)) * N i)
              ≤ (Real.exp (load (key i)) * 2 ^ items i) *
                  (Real.exp (p * load (key i)) * N i) :=
                mul_le_mul_of_nonneg_right hcut' (mul_nonneg (Real.exp_nonneg _) (hN i))
            _ = _ := by ring
        · simp
      · simp [ho, f]
    · simp [discardedMass, hk, Ne.symm hk]
  calc
    _ = ∑' k, ∑' i, if ok k then ENNReal.ofReal (Real.exp (p * load k)) *
        ENNReal.ofReal (discardedMass key load items N A k i) else 0 := by
      apply tsum_congr
      intro k
      by_cases h : ok k
      · simp only [h, ite_true, ENNReal.ofReal_tsum_of_nonneg (hnon k) (hs k),
          ENNReal.tsum_mul_left]
      · simp [h]
    _ ≤ ∑' k, ∑' i, if k = key i then ENNReal.ofReal q * ENNReal.ofReal (f i)
        else 0 := ENNReal.tsum_le_tsum fun k => ENNReal.tsum_le_tsum (hpoint k)
    _ = ∑' i, ENNReal.ofReal q * ENNReal.ofReal (f i) := by
      rw [ENNReal.tsum_comm]
      apply tsum_congr
      intro i
      exact tsum_ite_eq _ _
    _ ≤ ENNReal.ofReal q * ENNReal.ofReal B := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul' le_rfl (ofReal_tsum_le_of_sum_le f B hf hfB)
    _ = _ := by rw [← ENNReal.ofReal_mul hq]; congr 1; simp [q, div_eq_mul_inv, mul_comm]

end SigmaModel.CountRawTail

