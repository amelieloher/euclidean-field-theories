module

public import Phi44.Statements.S7.ReferenceAlias
public import Phi44.Proofs.S7.Ref.AliasMass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Real-frequency estimates for the reference covariance

Paper lines 654–658. For the upper bound, the dispersion of every alias
dominates the coarse dispersion after multiplication by the squared scale.
For the lower bound, choose the alias of minimum absolute momentum in each
coordinate.
-/

namespace Phi44.Proofs

private theorem omega_nonneg (p : Fin 4 → ℝ) : 0 ≤ omegaSymbol p :=
  Finset.sum_nonneg fun k _ => mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one (p k)))

private theorem omega_le_sixteen (p : Fin 4 → ℝ) : omegaSymbol p ≤ 16 := by
  calc
    _ ≤ ∑ _ : Fin 4, (4 : ℝ) := Finset.sum_le_sum fun k _ => by
      linarith only [Real.neg_one_le_cos (p k)]
    _ = _ := by norm_num

private theorem dispersion_sine (x : ℝ) : 2 * (1 - Real.cos x) = 4 * Real.sin (x / 2) ^ 2 := by
  have h := Real.cos_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h
  nlinarith only [h, Real.sin_sq_add_cos_sq (x / 2)]

private theorem abs_sin_nat_mul (s : ℕ) (x : ℝ) :
    |Real.sin ((s : ℝ) * x)| ≤ s * |Real.sin x| := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    exact (Real.abs_sin_add_le _ _).trans (by linarith only [ih])

private theorem omega_alias_lower {s : ℕ} [NeZero s] (q : Fin 4 → ℝ)
    (k : Fin 4 → Fin s) : omegaSymbol q ≤ (s : ℝ) ^ 2 * omegaSymbol (aliasMomentum s q k) := by
  rw [omegaSymbol, omegaSymbol, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c _
  let p := aliasMomentum s q k c
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  have he : (s : ℝ) * p = q c + (k c : ℕ) * (2 * Real.pi) := by
    dsimp [p, aliasMomentum]
    field_simp
  have hcos : Real.cos ((s : ℝ) * p) = Real.cos (q c) := by
    rw [he, Real.cos_add_nat_mul_two_pi]
  rw [← hcos, dispersion_sine, dispersion_sine]
  have hsine := abs_sin_nat_mul s (p / 2)
  rw [show (s : ℝ) * (p / 2) = ((s : ℝ) * p) / 2 by ring] at hsine
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hsine 2
  rw [sq_abs, mul_pow, sq_abs] at hsq
  change _ ≤ (s : ℝ) ^ 2 * (4 * Real.sin (p / 2) ^ 2)
  nlinarith only [hsq]

private theorem half_abs_le_sin {x : ℝ} (hx : |x| ≤ Real.pi / 2) :
    |x| / 2 ≤ |Real.sin x| := by
  have h : (1 / 2 : ℝ) ≤ 2 / Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by
    linarith only [Real.pi_le_four])
  exact (show |x| / 2 ≤ (2 / Real.pi) * |x| by
    simpa only [div_eq_mul_inv, mul_comm, one_mul] using mul_le_mul_of_nonneg_right h (abs_nonneg x))
    |>.trans (Real.mul_abs_le_abs_sin hx)

private theorem abs_factor_period (s : ℕ) (p : ℝ) :
    |aliasFactor s (p + 2 * Real.pi)| = |aliasFactor s p| := by
  unfold aliasFactor
  simp only [show (p + 2 * Real.pi) / 2 = p / 2 + Real.pi by ring,
    Real.sin_add_pi, neg_eq_zero,
    show (s : ℝ) * (p + 2 * Real.pi) / 2 = (s : ℝ) * p / 2 + s * Real.pi by ring]
  split_ifs
  · simp only [Real.cos_add_nat_mul_pi, Real.cos_add_pi, abs_div, abs_div, abs_mul,
      abs_pow, abs_neg, abs_one, one_pow, one_mul]
  · rw [Real.sin_add_nat_mul_pi, abs_div, abs_div, abs_mul, abs_pow,
      abs_neg, abs_one, one_pow, one_mul, abs_mul, abs_mul, abs_neg]

/-- The central alias factor is uniformly bounded away from zero. -/
public theorem aliasFactor_central_abs_ge {s : ℕ} [NeZero s] {q : ℝ} (hq : |q| ≤ Real.pi) :
    1 / 2 ≤ |aliasFactor s (q / s)| := by
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  have hs1 : (1 : ℝ) ≤ s := Nat.one_le_cast_iff_ne_zero.mpr (NeZero.ne s)
  by_cases hz : q = 0
  · simp [hz, aliasFactor]
    norm_num
  have hqHalf : |q / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right hq (by norm_num)
  have hden : 0 < (s : ℝ) * |Real.sin (q / s / 2)| := by
    have ha : |q / s / 2| ≤ Real.pi / 2 := by
      rw [div_right_comm, abs_div, abs_of_pos hs]
      exact (div_le_self (abs_nonneg _) hs1).trans hqHalf
    exact mul_pos hs ((div_pos (abs_pos.mpr (div_ne_zero (div_ne_zero hz hs.ne') two_ne_zero))
      (by norm_num : (0 : ℝ) < 2)).trans_le (half_abs_le_sin ha))
  have harg : (s : ℝ) * (q / s) / 2 = q / 2 := by field_simp
  have hupper : (s : ℝ) * |Real.sin (q / s / 2)| ≤ |q / 2| := by
    calc
      _ ≤ (s : ℝ) * |q / s / 2| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs hs.le
      _ = _ := by rw [div_right_comm, abs_div, abs_of_pos hs, mul_div_cancel₀ _ hs.ne']
  unfold aliasFactor
  rw [ite_eq_right (show Real.sin (q / s / 2) ≠ 0 from fun h =>
    hden.ne' (by simp [h])), harg, abs_div, abs_mul, abs_of_pos hs]
  apply (le_div_iff₀ hden).mpr
  linarith only [hupper, half_abs_le_sin hqHalf]

private theorem central_alias {s : ℕ} [NeZero s] {q : ℝ}
    (hq0 : 0 ≤ q) (hq2 : q < 2 * Real.pi) :
    ∃ k : Fin s, (1 / 2 : ℝ) ≤ |aliasFactor s ((q + 2 * Real.pi * (k : ℕ)) / s)| ∧
      (s : ℝ) ^ 2 * (2 * (1 - Real.cos ((q + 2 * Real.pi * (k : ℕ)) / s))) ≤
        4 * (2 * (1 - Real.cos q)) := by
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  have hdisp (a : ℝ) (ha : |a| ≤ Real.pi) :
      (s : ℝ) ^ 2 * (2 * (1 - Real.cos (a / s))) ≤ 4 * (2 * (1 - Real.cos a)) := by
    rw [dispersion_sine, dispersion_sine]
    have hlo := half_abs_le_sin (x := a / 2) (by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right ha (by norm_num))
    have hhi := mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x := a / s / 2)) hs.le
    have he : (s : ℝ) * |a / s / 2| = |a / 2| := by
      rw [div_right_comm, abs_div, abs_of_pos hs, mul_div_cancel₀ _ hs.ne']
    rw [he] at hhi
    have hh : (s : ℝ) * |Real.sin (a / s / 2)| ≤ 2 * |Real.sin (a / 2)| := by
      linarith only [hlo, hhi]
    have hsq := pow_le_pow_left₀ (mul_nonneg hs.le (abs_nonneg _)) hh 2
    rw [mul_pow, mul_pow, sq_abs, sq_abs] at hsq
    nlinarith only [hsq]
  by_cases hq : q ≤ Real.pi
  · refine ⟨0, ?_⟩
    have ha : |q| ≤ Real.pi := (abs_of_nonneg hq0).trans_le hq
    simpa only [Fin.val_zero, Nat.cast_zero, mul_zero, add_zero] using
      And.intro (aliasFactor_central_abs_ge (s := s) ha) (hdisp q ha)
  · let k : Fin s := ⟨s - 1, Nat.sub_lt (NeZero.pos s) Nat.zero_lt_one⟩
    have hk : ((k : ℕ) : ℝ) = (s : ℝ) - 1 := by
      change ((s - 1 : ℕ) : ℝ) = _
      rw [Nat.cast_sub (Nat.succ_le_of_lt (NeZero.pos s)), Nat.cast_one]
    have he : (q + 2 * Real.pi * (k : ℕ)) / s = (q - 2 * Real.pi) / s + 2 * Real.pi := by
      rw [hk]
      field_simp
      ring
    have hq' : |q - 2 * Real.pi| ≤ Real.pi := abs_le.mpr ⟨by linarith, by linarith [Real.pi_pos]⟩
    refine ⟨k, ?_⟩
    rw [he, abs_factor_period, Real.cos_add_two_pi, ← Real.cos_sub_two_pi q]
    exact ⟨aliasFactor_central_abs_ge hq', hdisp _ hq'⟩

private theorem aliasA_lower {s : ℕ} [NeZero s] (q : Fin 4 → ℝ) (k : Fin 4 → Fin s)
    {ν t : ℝ} (hν : 1 / 2 ≤ ν) (ht : 0 < t) :
    (omegaSymbol q + t) / 2 ≤ aliasA s ν t q k := by
  let w := omegaSymbol (aliasMomentum s q k)
  have hw : 0 ≤ w := omega_nonneg _
  have hB : 0 < 1 - w / 64 := by linarith only [omega_le_sixteen (aliasMomentum s q k)]
  have hνpos : 0 ≤ ν := by linarith
  have hνw : omegaSymbol q / 2 ≤ ν * (s : ℝ) ^ 2 * w := by
    calc
      _ ≤ (1 / 2 : ℝ) * ((s : ℝ) ^ 2 * w) := by
        linarith only [omega_alias_lower q k]
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hν (mul_nonneg (sq_nonneg _) hw)
  have hdiv : ν * (s : ℝ) ^ 2 * w ≤ ν * (s : ℝ) ^ 2 * w / (1 - w / 64) :=
    (le_div_iff₀ hB).mpr (mul_le_of_le_one_right (by positivity) (by linarith))
  change _ ≤ ν * (s : ℝ) ^ 2 * w / (1 - w / 64) + t
  linarith only [hνw, hdiv, ht]

private theorem tau_nonneg_real (b m : ℕ) : 0 ≤ tau b m :=
  Finset.sum_nonneg fun _ _ => by positivity

private theorem tau_le_two {b : ℕ} (hb : 3 ≤ b) (m : ℕ) : tau b m ≤ 2 := by
  have hb' : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have h : (((b : ℝ) ^ 2)⁻¹) ≤ 1 / 2 := by
    apply (inv_le_iff_one_le_mul₀ (by positivity : 0 < (b : ℝ) ^ 2)).mpr
    nlinarith only [hb', sq_nonneg ((b : ℝ) - 3)]
  induction m with
  | zero => simp [tau]
  | succ m ih =>
    have hr : 0 ≤ (((b : ℝ) ^ 2)⁻¹) := by positivity
    rw [tau, Finset.sum_range_succ']
    simp only [pow_zero, pow_succ, ← Finset.sum_mul]
    change tau b m * (((b : ℝ) ^ 2)⁻¹) + 1 ≤ _
    nlinarith only [mul_le_mul_of_nonneg_right ih hr, h]

/-- The covariance of the accumulated noises has bounded scalar multiplier. -/
public theorem tau_mem_Icc {b : ℕ} (hb : 3 ≤ b) (m : ℕ) : tau b m ∈ Set.Icc (0 : ℝ) 2 :=
  ⟨tau_nonneg_real b m, tau_le_two hb m⟩

/-- At each discrete momentum the paper's covariance symbol is comparable
to the reciprocal massive dispersion, with absolute constants. -/
public theorem refCov_symbol_bounds (hp : GaussianReference.planeWave.Stmt)
    (hf : TorusFourier.Stmt) {b N : ℕ} [NeZero b] [NeZero N] (hb : 3 ≤ b) (hodd : Odd b)
    (m : ℕ) {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (j : TorusSite N) :
    let q := torusMomentum j
    let a := tau b m + ∑ k : Fin 4 → Fin (b ^ m), aliasF (b ^ m) q k ^ 2 / aliasA (b ^ m) ν t q k
    (1 / 3072 : ℝ) / (omegaSymbol q + t) ≤ a ∧ a ≤ 36 / (omegaSymbol q + t) := by
  classical
  intro q a
  let s := b ^ m
  let W := omegaSymbol q + t
  have hW : 0 < W := add_pos_of_nonneg_of_pos (omega_nonneg q) ht.1
  have hW17 : W ≤ 17 := by
    dsimp only [W]
    linarith only [omega_le_sixteen q, ht.2]
  have hloA (k : Fin 4 → Fin s) : W / 2 ≤ aliasA s ν t q k := aliasA_lower q k hν.1 ht.1
  have hposA (k : Fin 4 → Fin s) : 0 < aliasA s ν t q k := (half_pos hW).trans_le (hloA k)
  have hq (c : Fin 4) : 0 ≤ q c ∧ q c < 2 * Real.pi := by
    have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have hj : ((j c).val : ℝ) < N := by exact_mod_cast ZMod.val_lt (j c)
    exact ⟨by dsimp [q, torusMomentum]; positivity,
      (div_lt_iff₀ hn).mpr (mul_lt_mul_of_pos_left hj
        (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos))⟩
  choose k hF hω using fun c : Fin 4 => central_alias (s := s) (hq c).1 (hq c).2
  have hprod : (1 / 2 : ℝ) ^ 4 ≤ |aliasF s q k| := by
    rw [aliasF, Finset.abs_prod]
    calc
      _ = ∏ _ : Fin 4, (1 / 2 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun c _ => hF c)
  have hweight : 1 / 256 ≤ aliasF s q k ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ (1 / 2 : ℝ) ^ 4) hprod 2
    rw [sq_abs] at h
    norm_num at h
    exact h
  let w := omegaSymbol (aliasMomentum s q k)
  have hw : 0 ≤ w := omega_nonneg _
  have hdisp : (s : ℝ) ^ 2 * w ≤ 4 * omegaSymbol q := by
    simp only [w, omegaSymbol, Finset.mul_sum]
    exact Finset.sum_le_sum fun c _ => hω c
  have hB : 3 / 4 ≤ 1 - w / 64 := by linarith only [omega_le_sixteen (aliasMomentum s q k)]
  have hmain : aliasA s ν t q k ≤ 12 * W := by
    change ν * (s : ℝ) ^ 2 * w / (1 - w / 64) + t ≤ _
    have hνw := mul_le_mul_of_nonneg_right hν.2 (mul_nonneg (sq_nonneg (s : ℝ)) hw)
    have hB' := mul_le_mul_of_nonneg_right hB (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) (omega_nonneg q))
    have hdiv : ν * (s : ℝ) ^ 2 * w / (1 - w / 64) ≤ 12 * omegaSymbol q := by
      apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hB)).mpr
      nlinarith only [hνw, hB', hdisp]
    dsimp only [W]
    linarith only [hdiv, ht.1]
  constructor
  · change (1 / 3072 : ℝ) / W ≤ a
    calc
      _ = (1 / 256 : ℝ) / (12 * W) := by
        field_simp [hW.ne']
        norm_num
      _ ≤ aliasF s q k ^ 2 / aliasA s ν t q k :=
        div_le_div_of_nonneg_right hweight (by positivity) |>.trans
          (div_le_div_of_nonneg_left (sq_nonneg _) (hposA k) hmain)
      _ ≤ ∑ k : Fin 4 → Fin s, aliasF s q k ^ 2 / aliasA s ν t q k :=
        Finset.single_le_sum (fun l _ => div_nonneg (sq_nonneg _) (hposA l).le) (Finset.mem_univ _)
      _ ≤ a := le_add_of_nonneg_left (tau_nonneg_real b m)
  · change a ≤ 36 / W
    have hsum : (∑ k : Fin 4 → Fin s, aliasF s q k ^ 2 / aliasA s ν t q k) ≤ 2 / W := by
      calc
        _ ≤ ∑ k : Fin 4 → Fin s, aliasF s q k ^ 2 / (W / 2) :=
          Finset.sum_le_sum fun l _ => div_le_div_of_nonneg_left (sq_nonneg _) (half_pos hW) (hloA l)
        _ ≤ 1 / (W / 2) := by
          rw [← Finset.sum_div]
          exact div_le_div_of_nonneg_right (aliasF_sq_sum_le_one hp hf hodd.pow j) (half_pos hW).le
        _ = _ := by field_simp [hW.ne']
    have hτ : tau b m ≤ 34 / W := (tau_le_two hb m).trans
      ((le_div_iff₀ hW).mpr (by linarith only [hW17]))
    exact (add_le_add hτ hsum).trans_eq (by ring)

end Phi44.Proofs
