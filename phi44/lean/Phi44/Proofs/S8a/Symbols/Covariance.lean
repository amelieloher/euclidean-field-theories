module

public import Phi44.Proofs.S8a.Symbols.Dispersion
import Phi44.Proofs.S7.RefZ4Kernels.Form

/-!
# Covariance symbol bounds

Paper lines 1712 and 1727. Dividing the stiffness coefficient by the
denominator bounds the parameter derivatives term by term. The absolute
covariance bound uses the real-frequency form estimate.
-/

namespace Phi44.Proofs.Symbols

variable {b : ℕ} [NeZero b] (m : ℕ)

public theorem covariance_le {ν t : ℝ} (hb : 3 ≤ b) (ho : Odd b)
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {q : Fin 4 → ℝ} (hq : q ∈ momentumBox) (h : 0 < t ∨ q ≠ 0) :
    refSymbol b m ν t q ≤ 144 / ((∑ i, q i ^ 2) + t) := by
  let W := (∑ i, q i ^ 2) + t
  have hp := momentum_mass_pos q ht.1 h
  have he := (RefZ4Form.form_bounds hb ho m hν ht q hq h).1
  have hw := momentum_sq_le_omega hq
  have hc : W / 144 ≤ (refSymbol b m ν t q)⁻¹ := by
    dsimp [W]
    linarith only [he, hw, ht.1]
  have hi := one_div_le_one_div_of_le (show 0 < W / 144 by positivity) hc
  simpa only [one_div, inv_inv, inv_div] using hi

private theorem abs_stiffness_term {F L a : ℝ} (ha : 0 < a) (hL : 0 ≤ L)
    (hle : L ≤ 2 * a) (j : ℕ) :
    |(F ^ 2 * (-L) ^ j * (j.factorial : ℝ)) * (a ^ (j + 1))⁻¹| ≤
      (2 ^ j * (j.factorial : ℝ)) * (F ^ 2 / a) := by
  have h : L / a ≤ 2 := (div_le_iff₀ ha).mpr hle
  have he := pow_le_pow_left₀ (div_nonneg hL ha.le) h j
  simp only [abs_mul, abs_pow, sq_abs, abs_neg, abs_of_nonneg hL,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j.factorial),
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg ha.le _))]
  calc
    _ = ((L / a) ^ j * (j.factorial : ℝ)) * (F ^ 2 / a) := by
      rw [div_pow, pow_succ a j]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))
      (div_nonneg (sq_nonneg _) ha.le)

private theorem abs_mass_term {F L a W : ℝ} (ha : 0 < a) (hW : 0 < W)
    (hwa : W / 8 ≤ a) (hL : 0 ≤ L) (hle : L ≤ 2 * a) (j : ℕ) :
    |(F ^ 2 * (-L) ^ j * (j.factorial : ℝ)) * (-(j + 1 : ℝ) / a ^ (j + 2))| ≤
      (2 ^ j * (j.factorial : ℝ) * (j + 1) * (8 / W)) * (F ^ 2 / a) := by
  have h : L / a ≤ 2 := (div_le_iff₀ ha).mpr hle
  have he := pow_le_pow_left₀ (div_nonneg hL ha.le) h j
  have hd : a⁻¹ ≤ 8 / W := by
    simpa only [one_div, inv_div] using one_div_le_one_div_of_le
      (show 0 < W / 8 by positivity) hwa
  simp only [abs_mul, abs_pow, sq_abs, abs_neg, abs_of_nonneg hL,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j.factorial),
    abs_div, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (j + 1 : ℝ)),
    abs_of_nonneg (pow_nonneg ha.le _)]
  calc
    _ = ((L / a) ^ j * (j.factorial : ℝ) * (j + 1) * a⁻¹) * (F ^ 2 / a) := by
      rw [div_pow, pow_add, pow_two]
      field_simp
    _ ≤ _ := by gcongr

public theorem derivative_bounds {ν t : ℝ} (hb : 3 ≤ b) (ho : Odd b)
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {q : Fin 4 → ℝ} (hq : q ∈ momentumBox) (h : 0 < t ∨ q ≠ 0) :
    (∀ j, j ≠ 0 →
      |iteratedDeriv j (fun u => refSymbol b m u t q) ν| ≤
        2 ^ j * (j.factorial : ℝ) * refSymbol b m ν t q) ∧
    (∀ j,
      |deriv (fun u => iteratedDeriv j (fun v => refSymbol b m v u q) ν) t| ≤
        (1152 * (2 ^ j * (j.factorial : ℝ) * (j + 1))) / ((∑ i, q i ^ 2) + t) ^ 2) ∧
    deriv (fun u => refSymbol b m u t q) ν ≤ 0 := by
  let W := (∑ i, q i ^ 2) + t
  let a (k : (Fin 4 → Fin (b ^ m))) := aliasA (b ^ m) ν t q k
  let F (k : (Fin 4 → Fin (b ^ m))) := aliasF (b ^ m) q k
  let L (k : (Fin 4 → Fin (b ^ m))) := stiffness (b ^ m) q k
  have hW : 0 < W := momentum_mass_pos q ht.1 h
  have hlo (k : (Fin 4 → Fin (b ^ m))) : W / 8 ≤ a k := aliasA_lower hq k hν.1 ht.1
  have ha (k : (Fin 4 → Fin (b ^ m))) : 0 < a k := (show 0 < W / 8 by positivity).trans_le (hlo k)
  have hL (k : (Fin 4 → Fin (b ^ m))) : 0 ≤ L k := stiffness_nonneg _ _ _
  have hLa (k : (Fin 4 → Fin (b ^ m))) : L k ≤ 2 * a k := stiffness_le_two_aliasA _ _ _ hν.1 ht.1
  have hs : ∑ k : (Fin 4 → Fin (b ^ m)), F k ^ 2 / a k ≤ refSymbol b m ν t q :=
    le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => by positivity)
  have hne (k : (Fin 4 → Fin (b ^ m))) : a k ≠ 0 := (ha k).ne'
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    rw [cov_nu_formula m q hne hj]
    calc
      _ ≤ ∑ k : (Fin 4 → Fin (b ^ m)), |(F k ^ 2 * (-L k) ^ j * (j.factorial : ℝ)) * (a k ^ (j + 1))⁻¹| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : (Fin 4 → Fin (b ^ m)), (2 ^ j * (j.factorial : ℝ)) * (F k ^ 2 / a k) :=
        Finset.sum_le_sum fun k _ => abs_stiffness_term (ha k) (hL k) (hLa k) j
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hs (by positivity)
  · intro j
    rw [cov_mass_nu_formula m q hne]
    let B : ℝ := 2 ^ j * (j.factorial : ℝ) * (j + 1)
    calc
      _ ≤ ∑ k : (Fin 4 → Fin (b ^ m)), |(F k ^ 2 * (-L k) ^ j * (j.factorial : ℝ)) *
          (-(j + 1 : ℝ) / a k ^ (j + 2))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : (Fin 4 → Fin (b ^ m)), (B * (8 / W)) * (F k ^ 2 / a k) :=
        Finset.sum_le_sum fun k _ => abs_mass_term (ha k) hW (hlo k) (hL k) (hLa k) j
      _ ≤ (B * (8 / W)) * (144 / W) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hs.trans (covariance_le m hb ho hν ht hq h)) (by positivity)
      _ = 1152 * B / W ^ 2 := by
        rw [mul_assoc, div_mul_div_comm, ← pow_two, show (8 : ℝ) * 144 = 1152 by norm_num,
          ← mul_div_assoc, mul_comm B]
  · rw [← iteratedDeriv_one, cov_nu_formula m q hne (by decide : 1 ≠ 0)]
    exact Finset.sum_nonpos fun k _ => by
      simpa only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one] using
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (F k))
          (neg_nonpos.mpr (hL k))) (inv_nonneg.mpr (sq_nonneg (a k)))

private theorem origin_alias_zero {s : ℕ} [NeZero s] (k : Fin 4 → Fin s) (hk : k ≠ 0) :
    aliasF s 0 k = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hk
  let p := aliasMomentum s 0 k j
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  have hkpos : 0 < (k j).val := Nat.pos_of_ne_zero (fun he => hj (Fin.ext he))
  have hklt : ((k j).val : ℝ) < s := Nat.cast_lt.mpr (k j).isLt
  have hkpos' : (0 : ℝ) < (k j).val := Nat.cast_pos.mpr hkpos
  have hp : p / 2 = Real.pi * (k j).val / s := by
    simp only [p, aliasMomentum, Pi.zero_apply, zero_add]
    ring
  have harg : (s : ℝ) * p / 2 = (k j).val * Real.pi := by
    rw [mul_div_assoc, hp]
    field_simp
  have hp0 : 0 < p / 2 := by rw [hp]; positivity
  have hpπ : p / 2 < Real.pi := by
    rw [hp, div_lt_iff₀ hs]
    exact mul_lt_mul_of_pos_left hklt Real.pi_pos
  unfold aliasF
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  change aliasFactor s p = 0
  rw [aliasFactor, ite_eq_right (Real.sin_pos_of_pos_of_lt_pi hp0 hpπ).ne', harg,
    Real.sin_nat_mul_pi, zero_div]

public theorem covariance_origin (ν t : ℝ) :
    refSymbol b m ν t 0 = tau b m + t⁻¹ := by
  have hA : aliasA (b ^ m) ν t 0 0 = t := by simp [aliasA, aliasMomentum, omegaSymbol]
  have hf : aliasF (b ^ m) 0 0 = 1 := by simp [aliasF, aliasMomentum, aliasFactor]
  unfold refSymbol
  congr 1
  rw [Finset.sum_eq_single (0 : (Fin 4 → Fin (b ^ m)))]
  · simp [hf, hA, one_div]
  · intro k _ hk
    simp [origin_alias_zero k hk]
  · simp

public theorem covariance_origin_nu {ν t : ℝ} :
    deriv (fun u => refSymbol b m u t 0) ν = 0 := by
  simp only [covariance_origin, deriv_const']

end Phi44.Proofs.Symbols
