module

public import Phi44.Proofs.S8a.Symbols.AliasWeights
import Phi44.Proofs.S7.Ref.RealSymbol

/-!
# The regularized symbols at every momentum

The central denominator cancels in the definitions used in paper
lines 667–671 and 1729. Only the noncentral denominators need to
stay positive at mass zero and zero momentum.
-/

open scoped ContDiff

namespace Phi44.Proofs.Symbols

/-- A common positive lower bound for the cleared symbol. -/
@[expose] public noncomputable def clearedLower : ℝ := 1 / 256

/-- A bound for the mass derivative of the cleared symbol. -/
@[expose] public noncomputable def clearedDerivBound : ℝ :=
  2 + 201 * filterConstant * tailConstant

/-- A common bound for the two predictor symbol sums. -/
@[expose] public noncomputable def predictorBound : ℝ :=
  (200 * tailConstant + filterConstant) / clearedLower +
    (201 * tailConstant) / clearedLower +
    (200 * tailConstant + filterConstant) * clearedDerivBound / clearedLower ^ 2

public theorem clearedLower_pos : 0 < clearedLower := by norm_num [clearedLower]

public theorem clearedDerivBound_nonneg : 0 ≤ clearedDerivBound := by
  unfold clearedDerivBound
  exact add_nonneg (by norm_num)
    (mul_nonneg (mul_nonneg (by norm_num) filterConstant_pos.le) tailConstant_nonneg)

variable {b : ℕ} [NeZero b] (m : ℕ)

omit [NeZero b] in
private theorem alias_mass (q : Fin 4 → ℝ) (ν t : ℝ) (k : (Fin 4 → Fin (b ^ m))) :
    HasDerivAt (fun u => aliasA (b ^ m) ν u q k) 1 t := by
  simp only [aliasA_affine]
  simpa only [id_eq] using (hasDerivAt_id t).const_add (ν * stiffness (b ^ m) q k)

public theorem regularized_bounds (hb : 3 ≤ b) (ho : Odd b) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {q : Fin 4 → ℝ} (hq : q ∈ momentumBox) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => refSymbolD b m p.1 p.2 q) (ν, t) ∧
    (∀ k, ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => jhatSymbol b m p.1 p.2 q k) (ν, t)) ∧
    clearedLower ≤ refSymbolD b m ν t q ∧
    |deriv (fun u => refSymbolD b m ν u q) t| ≤ clearedDerivBound ∧
    ∑ k : (Fin 4 → Fin (b ^ m)), (|jhatSymbol b m ν t q k| + |deriv (fun u => jhatSymbol b m ν u q k) t|) ≤
      predictorBound := by
  classical
  let S := Finset.univ.erase (0 : (Fin 4 → Fin (b ^ m)))
  let A (k : (Fin 4 → Fin (b ^ m))) (u : ℝ) := aliasA (b ^ m) ν u q k
  let f (k : (Fin 4 → Fin (b ^ m))) := aliasF (b ^ m) q k
  let D (u : ℝ) := refSymbolD b m ν u q
  have ha (k : (Fin 4 → Fin (b ^ m))) (hk : k ≠ 0) : 1 ≤ A k t :=
    (signed_sq_ge_one (signedIndex_nonzero ho.pow hk)).trans
      (noncentral_alias_lower ho.pow hq hν ht hk)
  have hap (k : (Fin 4 → Fin (b ^ m))) (hk : k ≠ 0) : 0 < A k t := zero_lt_one.trans_le (ha k hk)
  have hA0 : 0 ≤ A 0 t := by
    change 0 ≤ aliasA (b ^ m) ν t q 0
    rw [aliasA_affine]
    exact add_nonneg (mul_nonneg (by linarith only [hν.1]) (stiffness_nonneg _ _ _)) ht.1
  have hA200 : A 0 t ≤ 200 := central_alias_upper hq hν ht
  have hf (k : (Fin 4 → Fin (b ^ m))) : |f k| ≤ filterConstant := by
    have hP : (1 : ℝ) ≤ ∏ j, max 1 |((signedIndex (b ^ m) ho.pow k).val j : ℝ)| :=
      Finset.one_le_prod₀ fun _ _ => le_max_left _ _
    exact (filter_abs_le ho.pow hq k).trans (div_le_self filterConstant_pos.le hP)
  have hτ := tau_mem_Icc hb m
  have hD : clearedLower ≤ D t := by
    have hsum : 0 ≤ ∑ k ∈ S, f k ^ 2 * A 0 t / A k t :=
      Finset.sum_nonneg fun k hk =>
        div_nonneg (mul_nonneg (sq_nonneg _) hA0) (hap k (Finset.ne_of_mem_erase hk)).le
    have hτA := mul_nonneg hτ.1 hA0
    have hF := central_filter_sq_lower (s := b ^ m) hq
    change clearedLower ≤ tau b m * A 0 t + f 0 ^ 2 + ∑ k ∈ S, f k ^ 2 * A 0 t / A k t
    linarith only [hF, hsum, hτA, show clearedLower = 1 / 256 from rfl]
  have hDp := clearedLower_pos.trans_le hD
  have haDiff (k : (Fin 4 → Fin (b ^ m))) :=
    (smooth_aliasA (b := b) m q k).contDiffAt (x := (ν, t))
  have hsD : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => refSymbolD b m p.1 p.2 q) (ν, t) :=
    ((contDiffAt_const.mul (haDiff 0)).add contDiffAt_const).add
      (ContDiffAt.sum fun k hk =>
        (contDiffAt_const.mul (haDiff 0)).div (haDiff k) (hap k (Finset.ne_of_mem_erase hk)).ne')
  have hsJ (k : (Fin 4 → Fin (b ^ m))) :
      ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => jhatSymbol b m p.1 p.2 q k) (ν, t) := by
    by_cases hk : k = 0
    · simp only [jhatSymbol, hk, ite_true]
      exact contDiffAt_const.div hsD hDp.ne'
    · simp only [jhatSymbol, ite_eq_right hk]
      exact (contDiffAt_const.mul (haDiff 0)).div ((haDiff k).mul hsD)
        (mul_ne_zero (hap k hk).ne' hDp.ne')
  let R (k : (Fin 4 → Fin (b ^ m))) (u : ℝ) := if k = 0 then f 0 else f k * (A 0 u / A k u)
  let R' (k : (Fin 4 → Fin (b ^ m))) := if k = 0 then 0 else f k * ((A k t - A 0 t) / A k t ^ 2)
  have hquot (k : (Fin 4 → Fin (b ^ m))) (hk : k ≠ 0) :
      HasDerivAt (fun u => A 0 u / A k u) ((A k t - A 0 t) / A k t ^ 2) t := by
    simpa only [one_mul, mul_one] using (alias_mass (b := b) m q ν t 0).fun_div
      (alias_mass (b := b) m q ν t k) (hap k hk).ne'
  have hR (k : (Fin 4 → Fin (b ^ m))) : HasDerivAt (R k) (R' k) t := by
    by_cases hk : k = 0
    · simp only [R, R', hk, ite_true]
      exact hasDerivAt_const _ _
    · simpa only [R, R', ite_eq_right hk] using (hquot k hk).const_mul (f k)
  have hquotBound (k : (Fin 4 → Fin (b ^ m))) (hk : k ≠ 0) :
      |(A k t - A 0 t) / A k t ^ 2| ≤ 201 / A k t := by
    have hpos := hap k hk
    have hsmall : A 0 t ≤ 200 * A k t := hA200.trans (by linarith only [ha k hk])
    rw [abs_div, abs_of_nonneg (sq_nonneg (A k t))]
    calc
      _ ≤ (A k t + A 0 t) / A k t ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        simpa only [abs_of_nonneg hpos.le, abs_of_nonneg hA0] using abs_sub (A k t) (A 0 t)
      _ ≤ (201 * A k t) / A k t ^ 2 :=
        div_le_div_of_nonneg_right (by linarith only [hsmall]) (sq_nonneg _)
      _ = _ := by field_simp
  let d := tau b m + ∑ k ∈ S, f k ^ 2 * ((A k t - A 0 t) / A k t ^ 2)
  have hd : HasDerivAt D d t := by
    have he := ((alias_mass (b := b) m q ν t 0).const_mul (tau b m)).add_const (f 0 ^ 2)
    have hsum := HasDerivAt.fun_sum (u := S) fun k hk =>
      (hquot k (Finset.ne_of_mem_erase hk)).const_mul (f k ^ 2)
    convert he.add hsum using 1
    · ext u
      change tau b m * A 0 u + f 0 ^ 2 + ∑ k ∈ S, f k ^ 2 * A 0 u / A k u = _
      simp only [Pi.add_apply, ← mul_div_assoc, A]
    · simp only [d, mul_one]
  have htail : ∑ k ∈ S, |f k| / A k t ≤ tailConstant := noncentral_filter_sum ho.pow hν ht hq
  have hdBound : |d| ≤ clearedDerivBound := by
    calc
      _ ≤ tau b m + ∑ k ∈ S, |f k ^ 2 * ((A k t - A 0 t) / A k t ^ 2)| :=
        (abs_add_le ..).trans (add_le_add (by rw [abs_of_nonneg hτ.1]) (Finset.abs_sum_le_sum_abs _ _))
      _ ≤ 2 + ∑ k ∈ S, (201 * filterConstant) * (|f k| / A k t) := by
        refine add_le_add hτ.2 (Finset.sum_le_sum fun k hk => ?_)
        have hne := Finset.ne_of_mem_erase hk
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        have hh : f k ^ 2 ≤ filterConstant * |f k| := by
          rw [← sq_abs, pow_two]
          exact mul_le_mul_of_nonneg_right (hf k) (abs_nonneg _)
        calc
          _ ≤ (filterConstant * |f k|) * (201 / A k t) :=
            mul_le_mul hh (hquotBound k hne) (abs_nonneg _) (mul_nonneg filterConstant_pos.le (abs_nonneg _))
          _ = _ := by ring
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left htail
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 201) filterConstant_pos.le))
  have hRsum : ∑ k : (Fin 4 → Fin (b ^ m)), |R k t| ≤ 200 * tailConstant + filterConstant := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : (Fin 4 → Fin (b ^ m))))]
    have hB : ∑ k ∈ S, |R k t| ≤ 200 * tailConstant := by
      calc
        _ ≤ ∑ k ∈ S, 200 * (|f k| / A k t) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hne := Finset.ne_of_mem_erase hk
          simp only [R, ite_eq_right hne, abs_mul, abs_div, abs_of_nonneg hA0,
            abs_of_nonneg (hap k hne).le]
          calc
            _ ≤ |f k| * (200 / A k t) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hA200 (hap k hne).le) (abs_nonneg _)
            _ = _ := by ring
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left htail (by norm_num)
    exact add_le_add hB (by simpa only [R, ite_true] using hf 0)
  have hR'sum : ∑ k : (Fin 4 → Fin (b ^ m)), |R' k| ≤ 201 * tailConstant := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : (Fin 4 → Fin (b ^ m))))]
    simp only [R', ite_true, abs_zero, add_zero]
    calc
      _ ≤ ∑ k ∈ S, 201 * (|f k| / A k t) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hne := Finset.ne_of_mem_erase hk
        rw [ite_eq_right hne, abs_mul]
        exact (mul_le_mul_of_nonneg_left (hquotBound k hne) (abs_nonneg _)).trans_eq (by ring)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left htail (by norm_num)
  have hj (k : (Fin 4 → Fin (b ^ m))) (u : ℝ) : jhatSymbol b m ν u q k = R k u / D u := by
    by_cases hk : k = 0
    · simp [jhatSymbol, R, hk, f, D]
    · simp only [jhatSymbol, R, ite_eq_right hk, A, f, D, div_div, mul_div_assoc]
  have hJ' (k : (Fin 4 → Fin (b ^ m))) : deriv (fun u => jhatSymbol b m ν u q k) t =
      (R' k * D t - R k t * d) / (D t) ^ 2 := by
    simp only [hj]
    exact ((hR k).div hd hDp.ne').deriv
  refine ⟨hsD, hsJ, hD, hd.deriv ▸ hdBound, ?_⟩
  have hsingle (k : (Fin 4 → Fin (b ^ m))) :
      |jhatSymbol b m ν t q k| + |deriv (fun u => jhatSymbol b m ν u q k) t| ≤
        |R k t| / clearedLower + (|R' k| / clearedLower +
          |R k t| * clearedDerivBound / clearedLower ^ 2) := by
    rw [hj, hJ', abs_div, abs_of_nonneg hDp.le, abs_div, abs_of_nonneg (sq_nonneg (D t))]
    refine add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) clearedLower_pos hD) ?_
    calc
      _ ≤ (|R' k| * D t + |R k t| * |d|) / (D t) ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
        simpa only [abs_mul, abs_of_nonneg hDp.le] using abs_sub (R' k * D t) (R k t * d)
      _ = |R' k| / D t + |R k t| * |d| / (D t) ^ 2 := by field_simp
      _ ≤ _ := by
        refine add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) clearedLower_pos hD) ?_
        exact div_le_div₀ (mul_nonneg (abs_nonneg _) clearedDerivBound_nonneg)
          (mul_le_mul_of_nonneg_left hdBound (abs_nonneg _)) (sq_pos_of_pos clearedLower_pos)
          (pow_le_pow_left₀ clearedLower_pos.le hD 2)
  refine (Finset.sum_le_sum fun k _ => hsingle k).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, predictorBound]
  rw [← add_assoc]
  exact add_le_add
    (add_le_add (div_le_div_of_nonneg_right hRsum clearedLower_pos.le)
      (div_le_div_of_nonneg_right hR'sum clearedLower_pos.le))
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hRsum clearedDerivBound_nonneg) (sq_nonneg _))

end Phi44.Proofs.Symbols
