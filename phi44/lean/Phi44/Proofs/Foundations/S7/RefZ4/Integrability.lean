module

public import Phi44.Defs.S7.ReferenceZ4
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Integrability of the reference symbols on the momentum box

The reciprocal dispersion is locally integrable in four dimensions. The
covariance estimates from paper lines 654–658 control the symbols of the
conditional means and covariances, including at the mass-zero limit in line 790.
-/

open MeasureTheory

namespace Phi44.Proofs

private theorem omega_nonneg (p : Fin 4 → ℝ) : 0 ≤ omegaSymbol p :=
  Finset.sum_nonneg fun j _ => mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one (p j)))

private theorem omega_le_sixteen (p : Fin 4 → ℝ) : omegaSymbol p ≤ 16 := by
  calc
    _ ≤ ∑ _ : Fin 4, (4 : ℝ) := Finset.sum_le_sum fun j _ => by
      linarith only [Real.neg_one_le_cos (p j)]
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
  intro j _
  let p := aliasMomentum s q k j
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  have he : (s : ℝ) * p = q j + (k j : ℕ) * (2 * Real.pi) := by
    dsimp [p, aliasMomentum]
    field_simp
  have hcos : Real.cos ((s : ℝ) * p) = Real.cos (q j) := by
    rw [he, Real.cos_add_nat_mul_two_pi]
  rw [← hcos, dispersion_sine, dispersion_sine]
  have h := abs_sin_nat_mul s (p / 2)
  rw [show (s : ℝ) * (p / 2) = ((s : ℝ) * p) / 2 by ring] at h
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow, sq_abs] at hsq
  change _ ≤ (s : ℝ) ^ 2 * (4 * Real.sin (p / 2) ^ 2)
  nlinarith only [hsq]

private theorem norm_sq_le_dispersion {q : Fin 4 → ℝ} (hq : q ∈ momentumBox) :
    ‖q‖ ^ 2 ≤ 4 * omegaSymbol q := by
  have hcoord (j : Fin 4) : |q j| ^ 2 ≤ 4 * omegaSymbol q := by
    have ha : |q j| ≤ Real.pi := abs_le.mpr (hq j (Set.mem_univ _))
    have hj := Real.cos_le_one_sub_mul_cos_sq ha
    have hπ : Real.pi ^ 2 ≤ 16 := by
      nlinarith only [Real.pi_pos, Real.pi_le_four, sq_nonneg (Real.pi - 4)]
    have hsum : 2 * (1 - Real.cos (q j)) ≤ omegaSymbol q :=
      Finset.single_le_sum (f := fun i => 2 * (1 - Real.cos (q i)))
        (fun i _ => mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _)))
        (Finset.mem_univ j)
    rw [sq_abs]
    have hq' : q j ^ 2 ≤ (Real.pi ^ 2) * (1 - Real.cos (q j)) / 2 := by
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      have hh := (le_sub_iff_add_le.mp hj)
      have hd : 2 / Real.pi ^ 2 * q j ^ 2 ≤ 1 - Real.cos (q j) := by linarith only [hh]
      rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos Real.pi_pos)] at hd
      linarith only [hd]
    have hprod := mul_le_mul_of_nonneg_right hπ (sub_nonneg.mpr (Real.cos_le_one (q j)))
    linarith only [hq', hprod, hsum]
  have hn := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg (4 * omegaSymbol q))).2
    fun j => by
      rw [Real.norm_eq_abs]
      exact (Real.le_sqrt (abs_nonneg _) (by positivity [omega_nonneg q])).2 (hcoord j)
  exact (pow_le_pow_left₀ (norm_nonneg q) hn 2).trans_eq
    (Real.sq_sqrt (by positivity [omega_nonneg q]))

private theorem aliasFactor_abs_le_one {s : ℕ} [NeZero s] (p : ℝ) :
    |aliasFactor s p| ≤ 1 := by
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  rw [aliasFactor]
  split_ifs with h
  · have hc : |Real.cos (p / 2)| = 1 := by
      have hc := Real.sin_sq_add_cos_sq (p / 2)
      rw [h, zero_pow two_ne_zero, zero_add] at hc
      have hsq : |Real.cos (p / 2)| ^ 2 = 1 := (sq_abs _).trans hc
      nlinarith only [hsq, abs_nonneg (Real.cos (p / 2))]
    rw [abs_div, hc, div_one]
    exact Real.abs_cos_le_one _
  · rw [abs_div, abs_mul, abs_of_pos hs, div_le_iff₀ (mul_pos hs (abs_pos.mpr h)),
      show (s : ℝ) * p / 2 = (s : ℝ) * (p / 2) by ring, one_mul]
    exact abs_sin_nat_mul s (p / 2)

private theorem aliasF_abs_le_one {s : ℕ} [NeZero s] (q : Fin 4 → ℝ)
    (k : Fin 4 → Fin s) : |aliasF s q k| ≤ 1 := by
  rw [aliasF, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => aliasFactor_abs_le_one _

private theorem central_factor_lower {s : ℕ} [NeZero s] {q : ℝ} (hq : |q| ≤ Real.pi) :
    1 / 2 ≤ |aliasFactor s (q / s)| := by
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  have hs1 : (1 : ℝ) ≤ s := Nat.one_le_cast_iff_ne_zero.mpr (NeZero.ne s)
  by_cases hz : q = 0
  · norm_num [hz, aliasFactor]
  have half_abs_le_sin {x : ℝ} (hx : |x| ≤ Real.pi / 2) : |x| / 2 ≤ |Real.sin x| := by
    have h : (1 / 2 : ℝ) ≤ 2 / Real.pi :=
      (le_div_iff₀ Real.pi_pos).mpr (by linarith only [Real.pi_le_four])
    exact (show |x| / 2 ≤ (2 / Real.pi) * |x| by
      simpa only [div_eq_mul_inv, mul_comm, one_mul] using mul_le_mul_of_nonneg_right h (abs_nonneg x))
      |>.trans (Real.mul_abs_le_abs_sin hx)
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

private theorem aliasA_lower {s : ℕ} [NeZero s] (q : Fin 4 → ℝ) (k : Fin 4 → Fin s)
    {ν t : ℝ} (hν : 1 / 2 ≤ ν) (ht : 0 ≤ t) : (omegaSymbol q + t) / 2 ≤ aliasA s ν t q k := by
  let w := omegaSymbol (aliasMomentum s q k)
  have hw : 0 ≤ w := omega_nonneg _
  have hB : 0 < 1 - w / 64 := by linarith only [omega_le_sixteen (aliasMomentum s q k)]
  have hνpos : 0 ≤ ν := by linarith
  have hνw : omegaSymbol q / 2 ≤ ν * (s : ℝ) ^ 2 * w := by
    calc
      _ ≤ (1 / 2 : ℝ) * ((s : ℝ) ^ 2 * w) := by linarith only [omega_alias_lower q k]
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hν (mul_nonneg (sq_nonneg _) hw)
  have hdiv : ν * (s : ℝ) ^ 2 * w ≤ ν * (s : ℝ) ^ 2 * w / (1 - w / 64) :=
    (le_div_iff₀ hB).mpr (mul_le_of_le_one_right (by positivity) (by linarith))
  change _ ≤ ν * (s : ℝ) ^ 2 * w / (1 - w / 64) + t
  linarith only [hνw, hdiv, ht]

private theorem omega_central_upper {s : ℕ} [NeZero s] (q : Fin 4 → ℝ) :
    (s : ℝ) ^ 2 * omegaSymbol (aliasMomentum s q 0) ≤ 4 * ‖q‖ ^ 2 := by
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  rw [omegaSymbol, Finset.mul_sum]
  calc
    _ ≤ ∑ j : Fin 4, ‖q‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      rw [dispersion_sine]
      simp only [aliasMomentum, Pi.zero_apply, Fin.val_zero, Nat.cast_zero, mul_zero, add_zero]
      have hsin := Real.abs_sin_le_abs (x := q j / s / 2)
      have h : (s : ℝ) * (2 * |Real.sin (q j / s / 2)|) ≤ ‖q‖ := calc
        _ ≤ (s : ℝ) * (2 * |q j / s / 2|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsin (by norm_num)) hs.le
        _ = |q j| := by
          rw [abs_div, abs_div, abs_of_pos hs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          field_simp
        _ ≤ ‖q‖ := Real.norm_eq_abs (q j) ▸ norm_le_pi_norm q j
      have hh := pow_le_pow_left₀ (by positivity) h 2
      simpa only [mul_pow, sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] using hh
    _ = _ := by norm_num [Finset.sum_const]

private theorem central_aliasA_upper {s : ℕ} [NeZero s] {q : Fin 4 → ℝ}
    (hq : q ∈ momentumBox) {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 ≤ t) :
    aliasA s ν t q 0 ≤ 64 * (omegaSymbol q + t) := by
  let w := omegaSymbol (aliasMomentum s q 0)
  have hw : 0 ≤ w := omega_nonneg _
  have hB : 3 / 4 ≤ 1 - w / 64 := by linarith only [omega_le_sixteen (aliasMomentum s q 0)]
  have hs : (s : ℝ) ^ 2 * w ≤ 16 * omegaSymbol q := by
    linarith only [omega_central_upper (s := s) q, norm_sq_le_dispersion hq]
  have hνs : ν * (s : ℝ) ^ 2 * w ≤ 32 * omegaSymbol q := by
    rw [mul_assoc]
    have h := mul_le_mul_of_nonneg_right hν.2 (mul_nonneg (sq_nonneg (s : ℝ)) hw)
    linarith only [h, hs]
  have hmul := mul_le_mul_of_nonneg_right hB (show 0 ≤ 64 * omegaSymbol q by positivity [omega_nonneg q])
  have hd : ν * (s : ℝ) ^ 2 * w / (1 - w / 64) ≤ 64 * omegaSymbol q :=
    (div_le_iff₀ (by linarith)).mpr (by linarith only [hνs, hmul, omega_nonneg q])
  change ν * (s : ℝ) ^ 2 * w / (1 - w / 64) + t ≤ _
  linarith only [hd, ht]

public theorem referenceChain_refSymbol_nonneg {b : ℕ} [NeZero b] (m : ℕ) {ν t : ℝ}
    (hν : 0 ≤ ν) (ht : 0 ≤ t) (q : Fin 4 → ℝ) : 0 ≤ refSymbol b m ν t q := by
  have ha (k : Fin 4 → Fin (b ^ m)) : 0 ≤ aliasA (b ^ m) ν t q k := by
    have hω := omega_nonneg (aliasMomentum (b ^ m) q k)
    have hB : 0 ≤ 1 - omegaSymbol (aliasMomentum (b ^ m) q k) / 64 := by
      linarith only [omega_le_sixteen (aliasMomentum (b ^ m) q k)]
    unfold aliasA
    positivity
  exact add_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
    (Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (ha k))

private noncomputable def covBound (b m : ℕ) : ℝ :=
  17 * tau b m + 2 * Fintype.card (Fin 4 → Fin (b ^ m))

private theorem refSymbol_upper {b : ℕ} [NeZero b] (m : ℕ) {ν t : ℝ}
    (hν : 1 / 2 ≤ ν) (ht : t ∈ Set.Icc (0 : ℝ) 1) {q : Fin 4 → ℝ}
    (hW : 0 < omegaSymbol q + t) :
    refSymbol b m ν t q ≤ covBound b m / (omegaSymbol q + t) := by
  let W := omegaSymbol q + t
  have hm : W ≤ 17 := by linarith only [omega_le_sixteen q, ht.2]
  have htau : 0 ≤ tau b m := Finset.sum_nonneg fun _ _ => by positivity
  have hall (k : Fin 4 → Fin (b ^ m)) : aliasF (b ^ m) q k ^ 2 / aliasA (b ^ m) ν t q k ≤ 2 / W := by
    have ha := aliasA_lower q k hν ht.1
    have hpos := (half_pos hW).trans_le ha
    have hf := pow_le_pow_left₀ (abs_nonneg _) (aliasF_abs_le_one q k) 2
    rw [sq_abs, one_pow] at hf
    calc
      _ ≤ 1 / aliasA (b ^ m) ν t q k := div_le_div_of_nonneg_right hf hpos.le
      _ ≤ 1 / (W / 2) := one_div_le_one_div_of_le (half_pos hW) ha
      _ = 2 / W := by rw [div_div_eq_mul_div, one_mul]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun k _ => hall k
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have hτ : tau b m ≤ 17 * tau b m / W :=
    (le_div_iff₀ hW).mpr (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hm htau)
  exact (add_le_add hτ hs).trans_eq (by unfold covBound; ring)

private theorem refSymbol_lower {b : ℕ} [NeZero b] (m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 ≤ t) {q : Fin 4 → ℝ}
    (hq : q ∈ momentumBox) (hW : 0 < omegaSymbol q + t) :
    (1 / 16384 : ℝ) / (omegaSymbol q + t) ≤ refSymbol b m ν t q := by
  let s := b ^ m
  have hF : (1 / 16 : ℝ) ≤ |aliasF s q 0| := by
    rw [aliasF, Finset.abs_prod]
    calc
      _ = ∏ _ : Fin 4, (1 / 2 : ℝ) := by norm_num
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun j _ => by
        simpa only [aliasMomentum, Pi.zero_apply, Fin.val_zero, Nat.cast_zero, mul_zero, add_zero]
          using central_factor_lower (s := s) (abs_le.mpr (hq j (Set.mem_univ _)))
  have hF' := pow_le_pow_left₀ (by norm_num) hF 2
  rw [sq_abs] at hF'
  have ha (k : Fin 4 → Fin s) : 0 < aliasA s ν t q k :=
    (half_pos hW).trans_le (aliasA_lower q k hν.1 ht)
  have hterm : aliasF s q 0 ^ 2 / aliasA s ν t q 0 ≤ refSymbol b m ν t q := by
    apply le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => by positivity)
    exact Finset.single_le_sum (f := fun k => aliasF s q k ^ 2 / aliasA s ν t q k)
      (fun k _ => div_nonneg (sq_nonneg _) (ha k).le) (Finset.mem_univ 0)
  apply le_trans _ hterm
  calc
    _ = ((1 / 16 : ℝ) ^ 2) / (64 * (omegaSymbol q + t)) := by field_simp [hW.ne']; norm_num
    _ ≤ ((1 / 16 : ℝ) ^ 2) / aliasA s ν t q 0 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (ha 0) (central_aliasA_upper hq hν ht)
    _ ≤ _ := div_le_div_of_nonneg_right hF' (ha 0).le

@[fun_prop] private theorem measurable_aliasFactor (s : ℕ) : Measurable (aliasFactor s) := by
  unfold aliasFactor
  apply Measurable.ite
  · exact MeasurableSet.preimage (measurableSet_singleton 0) (by fun_prop)
  · fun_prop
  · fun_prop

@[fun_prop] private theorem measurable_aliasMomentum (s : ℕ) (k : Fin 4 → Fin s) :
    Measurable (fun q => aliasMomentum s q k) := by
  apply Measurable.of_eval
  intro j
  unfold aliasMomentum
  fun_prop

@[fun_prop] private theorem measurable_omegaSymbol : Measurable omegaSymbol := by
  unfold omegaSymbol
  fun_prop

@[fun_prop] private theorem measurable_aliasF (s : ℕ) (k : Fin 4 → Fin s) :
    Measurable (fun q => aliasF s q k) := by
  unfold aliasF
  exact Finset.measurable_prod _ fun j _ =>
    (measurable_aliasFactor s).comp ((measurable_pi_apply j).comp (measurable_aliasMomentum s k))

@[fun_prop] private theorem measurable_refSymbol (b : ℕ) [NeZero b] (m : ℕ) (ν t : ℝ) :
    Measurable (refSymbol b m ν t) := by
  unfold refSymbol aliasA
  fun_prop

private theorem isCompact_momentumBox : IsCompact momentumBox := isCompact_univ_pi fun _ => isCompact_Icc

private theorem ae_box_ne_zero : ∀ᵐ q ∂(volume : Measure (Fin 4 → ℝ)).restrict momentumBox, q ≠ 0 := by
  apply ae_restrict_of_ae
  rw [ae_iff]
  simpa only [not_not, Set.ofPred_eq_eq_singleton] using
    measure_singleton (μ := (volume : Measure (Fin 4 → ℝ))) (0 : Fin 4 → ℝ)

private theorem integrableOn_of_norm_bound {f : (Fin 4 → ℝ) → ℝ} (hf : Measurable f)
    {C : ℝ} (h : ∀ q ∈ momentumBox, q ≠ 0 → |f q| ≤ C * (‖q‖ ^ 2)⁻¹) :
    IntegrableOn f momentumBox := by
  let μ := (volume : Measure (Fin 4 → ℝ)).restrict momentumBox
  have hdim : Module.finrank ℝ (Fin 4 → ℝ) = 4 := by simp
  have hm := isCompact_momentumBox.measurableSet
  have he : ∀ᵐ q ∂μ, ‖f q‖ ≤ C * ‖q‖ ^ (-(2 : ℝ)) := by
    filter_upwards [self_mem_ae_restrict hm, ae_box_ne_zero] with q hq hq₀
    rw [Real.norm_eq_abs, Real.rpow_neg (norm_nonneg _), Real.rpow_two]
    exact h q hq hq₀
  have hball : momentumBox ⊆ Metric.ball 0 (Real.pi + 1) := by
    intro q hq
    have hn := (pi_norm_le_iff_of_nonneg Real.pi_pos.le).2 fun j => by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr (hq j (Set.mem_univ _))
    exact mem_ball_zero_iff.mpr (hn.trans_lt (by linarith))
  have hi : IntegrableOn (fun q : Fin 4 → ℝ => C * ‖q‖ ^ (-(2 : ℝ)))
      (Metric.ball 0 (Real.pi + 1)) := by
    refine integrableOn_ball_of_norm_le_rpow (μ := volume) (C := |C|) (α := 2)
      (by rw [hdim]; decide) (by rw [hdim]; norm_num) ?_ ?_
    · exact Filter.Eventually.of_forall fun q => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg q) _)]
    · simp_rw [Real.rpow_neg (norm_nonneg _), Real.rpow_two]
      exact Measurable.aestronglyMeasurable (by fun_prop)
  exact (hi.mono_set hball).mono' hf.aestronglyMeasurable he

private theorem integrableOn_of_const_bound {f : (Fin 4 → ℝ) → ℝ} (hf : Measurable f)
    {C : ℝ} (h : ∀ q ∈ momentumBox, q ≠ 0 → |f q| ≤ C) :
    IntegrableOn f momentumBox := by
  have : IsFiniteMeasure ((volume : Measure (Fin 4 → ℝ)).restrict momentumBox) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using isCompact_momentumBox.measure_lt_top⟩
  apply (integrable_const C).mono' hf.aestronglyMeasurable
  filter_upwards [self_mem_ae_restrict isCompact_momentumBox.measurableSet,
    ae_box_ne_zero] with q hq hq₀
  exact h q hq hq₀

private theorem positivity_on_box {q : Fin 4 → ℝ} (hq : q ∈ momentumBox) (hq₀ : q ≠ 0) :
    0 < omegaSymbol q :=
  pos_of_mul_pos_right ((sq_pos_of_pos (norm_pos_iff.mpr hq₀)).trans_le
    (norm_sq_le_dispersion hq)) (by norm_num)

private theorem fine_dispersion_mass {s : ℕ} [NeZero s] (q : Fin 4 → ℝ) (k : Fin 4 → Fin s) (t : ℝ) :
    omegaSymbol q + t ≤ (s : ℝ) ^ 2 *
      (omegaSymbol (aliasMomentum s q k) + t / (s : ℝ) ^ 2) := by
  rw [mul_add, mul_div_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne s)))]
  exact add_le_add_left (omega_alias_lower q k) t

private theorem scaled_mass_mem {s : ℕ} [NeZero s] {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t / (s : ℝ) ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
  have hs : (1 : ℝ) ≤ s := Nat.one_le_cast_iff_ne_zero.mpr (NeZero.ne s)
  exact ⟨div_nonneg ht.1 (sq_nonneg _), (div_le_self ht.1 (one_le_pow₀ hs)).trans ht.2⟩

public theorem referenceChain_integrable_alias_cov {b s : ℕ} [NeZero b] [NeZero s] (m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Icc (0 : ℝ) 1) (k : Fin 4 → Fin s) :
    IntegrableOn (fun q => refSymbol b m ν t (aliasMomentum s q k)) momentumBox := by
  have hν₀ : 0 ≤ ν := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hν.1
  apply integrableOn_of_norm_bound ((measurable_refSymbol b m ν t).comp
    (measurable_aliasMomentum s k)) (C := 4 * (s : ℝ) ^ 2 * covBound b m)
  intro q hq hq₀
  let p := aliasMomentum s q k
  have hs : 0 < (s : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr (NeZero.pos s)) _
  have hsq := sq_pos_of_pos (norm_pos_iff.mpr hq₀)
  have hpos : 0 < omegaSymbol p :=
    pos_of_mul_pos_right ((positivity_on_box hq hq₀).trans_le (omega_alias_lower q k)) hs.le
  have hlow : ‖q‖ ^ 2 / (4 * (s : ℝ) ^ 2) ≤ omegaSymbol p + t := by
    apply (div_le_iff₀ (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_left (omega_alias_lower q k) (by norm_num : (0 : ℝ) ≤ 4)
    have ht' := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hs.le) ht.1
    linarith only [h, ht', norm_sq_le_dispersion hq]
  have hB : 0 ≤ covBound b m := by
    unfold covBound
    have : 0 ≤ tau b m := Finset.sum_nonneg fun _ _ => by positivity
    positivity
  change |refSymbol b m ν t p| ≤ _
  rw [abs_of_nonneg (referenceChain_refSymbol_nonneg m hν₀ ht.1 p)]
  calc
    _ ≤ covBound b m / (omegaSymbol p + t) :=
      refSymbol_upper m hν.1 ht (add_pos_of_pos_of_nonneg hpos ht.1)
    _ ≤ covBound b m / (‖q‖ ^ 2 / (4 * (s : ℝ) ^ 2)) :=
      div_le_div_of_nonneg_left hB (div_pos hsq (by positivity)) hlow
    _ = _ := by rw [div_div_eq_mul_div, mul_comm, div_eq_mul_inv]

private theorem integrable_cov {b : ℕ} [NeZero b] (m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IntegrableOn (refSymbol b m ν t) momentumBox := by
  let k : Fin 4 → Fin 1 := 0
  have he : (fun q => aliasMomentum 1 q k) = id := by
    funext q j
    simp [aliasMomentum, k]
  have h := referenceChain_integrable_alias_cov (b := b) m hν ht k
  change IntegrableOn (refSymbol b m ν t ∘ fun q => aliasMomentum 1 q k) momentumBox at h
  simpa only [he, Function.comp_id] using h

private theorem inv_ref_abs_le {b : ℕ} [NeZero b] (m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 ≤ t) {q : Fin 4 → ℝ}
    (hq : q ∈ momentumBox) (hW : 0 < omegaSymbol q + t) :
    |(refSymbol b m ν t q)⁻¹| ≤ 16384 * (omegaSymbol q + t) := by
  have hl := refSymbol_lower (b := b) m hν ht hq hW
  have h₀ : 0 < refSymbol b m ν t q := (div_pos (by norm_num) hW).trans_le hl
  rw [abs_of_nonneg (inv_nonneg.mpr h₀.le)]
  calc
    _ ≤ ((1 / 16384 : ℝ) / (omegaSymbol q + t))⁻¹ :=
      inv_anti₀ (div_pos (by norm_num) hW) hl
    _ = _ := by rw [inv_div]; ring

private theorem integrable_condMean {b : ℕ} [NeZero b] (i m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Icc (0 : ℝ) 1) (k : Fin 4 → Fin (b ^ (m - i))) :
    IntegrableOn (fun q => condMeanSymbol b i m ν t q k) momentumBox := by
  let s := b ^ (m - i)
  have hc : (s : ℝ) = (b : ℝ) ^ (m - i) := Nat.cast_pow _ _
  have hs : 0 < (s : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr (NeZero.pos s)) _
  have hν₀ : 0 ≤ ν := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hν.1
  have hf : Measurable (fun q => condMeanSymbol b i m ν t q k) := by
    unfold condMeanSymbol
    fun_prop
  apply integrableOn_of_const_bound hf (C := (s : ℝ) ^ 2 * covBound b i * 16384)
  intro q hq hq₀
  let p := aliasMomentum s q k
  let u := t / (s : ℝ) ^ 2
  let W := omegaSymbol q + t
  have hu : u ∈ Set.Icc (0 : ℝ) 1 := scaled_mass_mem ht
  have hW : 0 < W := add_pos_of_pos_of_nonneg (positivity_on_box hq hq₀) ht.1
  have hlow : W / (s : ℝ) ^ 2 ≤ omegaSymbol p + u :=
    (div_le_iff₀ hs).mpr (by rw [mul_comm]; exact fine_dispersion_mass q k t)
  have hpos := (div_pos hW hs).trans_le hlow
  have hC : 0 ≤ covBound b i := by
    unfold covBound
    have : 0 ≤ tau b i := Finset.sum_nonneg fun _ _ => by positivity
    positivity
  have hN : |refSymbol b i ν u p| ≤ covBound b i * (s : ℝ) ^ 2 / W := by
    rw [abs_of_nonneg (referenceChain_refSymbol_nonneg i hν₀ hu.1 p)]
    refine (refSymbol_upper i hν.1 hu hpos).trans ?_
    rw [← div_div_eq_mul_div]
    exact div_le_div_of_nonneg_left hC (div_pos hW hs) hlow
  unfold condMeanSymbol
  rw [← hc, div_eq_mul_inv, abs_mul, abs_mul]
  change |aliasF s q k| * |refSymbol b i ν u p| * |(refSymbol b m ν t q)⁻¹| ≤ _
  calc
    _ ≤ (1 * (covBound b i * (s : ℝ) ^ 2 / W)) * (16384 * W) :=
      mul_le_mul (mul_le_mul (aliasF_abs_le_one q k) hN (abs_nonneg _) zero_le_one)
        (inv_ref_abs_le m hν ht.1 hq hW) (abs_nonneg _) (by positivity)
    _ = _ := by field_simp [hW.ne']

private theorem integrable_link {b : ℕ} [NeZero b] (m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Icc (0 : ℝ) 1) (k : Fin 4 → Fin b) :
    IntegrableOn (fun q => linkSymbol b m ν t q k) momentumBox := by
  have hν₀ : 0 ≤ ν := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hν.1
  have hf : Measurable (fun q => linkSymbol b m ν t q k) := by
    unfold linkSymbol linkDenom
    fun_prop
  apply (referenceChain_integrable_alias_cov (b := b) m hν ht k).mono' hf.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro q
  have ha := referenceChain_refSymbol_nonneg (b := b) m hν₀ ht.1 (aliasMomentum b q k)
  have hd : 1 ≤ linkDenom b m ν t q := by
    have hb : (1 : ℝ) ≤ b := Nat.one_le_cast_iff_ne_zero.mpr (NeZero.ne b)
    exact (one_le_pow₀ hb).trans (le_add_of_nonneg_right
      (Finset.sum_nonneg fun j _ =>
        mul_nonneg (sq_nonneg _) (referenceChain_refSymbol_nonneg m hν₀ ht.1 (aliasMomentum b q j))))
  rw [Real.norm_eq_abs, linkSymbol, abs_div, abs_mul, abs_of_nonneg ha,
    abs_of_nonneg (zero_le_one.trans hd)]
  exact (div_le_self (mul_nonneg (abs_nonneg _) ha) hd).trans
    (mul_le_of_le_one_left ha (aliasF_abs_le_one q k))

private theorem integrable_gamma {b : ℕ} [NeZero b] (m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (k k' : Fin 4 → Fin b) : IntegrableOn (fun q => gammaSymbol b m ν t q k k') momentumBox := by
  classical
  have hν₀ : 0 ≤ ν := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hν.1
  have hi := referenceChain_integrable_alias_cov (b := b) m hν ht k
  have hi' := referenceChain_integrable_alias_cov (b := b) m hν ht k'
  have hf : Measurable (fun q => gammaSymbol b m ν t q k k') := by
    unfold gammaSymbol linkDenom
    split_ifs <;> fun_prop
  apply ((hi.add hi).add hi').mono' hf.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro q
  let a := fun j => refSymbol b m ν t (aliasMomentum b q j)
  let f := aliasF b q
  let D := linkDenom b m ν t q
  have ha (j) : 0 ≤ a j := referenceChain_refSymbol_nonneg m hν₀ ht.1 _
  have hm (j) : f j ^ 2 * a j ≤ D :=
    (Finset.single_le_sum (f := fun j => f j ^ 2 * a j)
      (fun r _ => mul_nonneg (sq_nonneg _) (ha r)) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left (sq_nonneg _))
  have hd : 0 < D := add_pos_of_pos_of_nonneg (pow_pos (Nat.cast_pos.mpr (NeZero.pos b)) _)
    (Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (ha j))
  have hcross : |f k * f k' * a k * a k' / D| ≤ a k + a k' := by
    rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_nonneg (ha k), abs_of_nonneg (ha k'),
      abs_of_pos hd]
    apply (div_le_iff₀ hd).mpr
    have h₁ := mul_le_mul_of_nonneg_left (hm k) (ha k')
    have h₂ := mul_le_mul_of_nonneg_left (hm k') (ha k)
    have hsq := mul_nonneg (sq_nonneg (|f k| - |f k'|)) (mul_nonneg (ha k) (ha k'))
    have h : (|f k| - |f k'|) ^ 2 * (a k * a k') =
        f k ^ 2 * a k * a k' + f k' ^ 2 * a k' * a k -
          2 * (|f k| * |f k'| * a k * a k') := by
      rw [sub_sq, sq_abs, sq_abs]
      ring
    rw [h] at hsq
    nlinarith only [h₁, h₂, hsq, mul_nonneg (add_nonneg (ha k) (ha k')) hd.le]
  have hdiag : |if k = k' then a k else 0| ≤ a k := by
    split_ifs <;> simp only [abs_of_nonneg (ha k), abs_zero, le_refl, ha]
  rw [Real.norm_eq_abs, gammaSymbol]
  exact (abs_sub _ _).trans ((add_le_add hdiag hcross).trans (by
    change a k + (a k + a k') ≤ a k + a k + a k'
    rw [add_assoc]))

/-- The covariance, precision, conditioned covariance and all the links
have integrable symbols also at mass zero. -/
public theorem referenceChainSymbolsIntegrable (b : ℕ) [NeZero b] (m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ReferenceZ4Integrable b m ν t := by
  refine ⟨integrable_cov m hν ht, ?_, integrable_gamma m hν ht,
    integrable_link m hν ht, fun i _ => integrable_condMean i m hν ht⟩
  have hf : Measurable (fun q => (refSymbol b m ν t q)⁻¹) := by fun_prop
  apply integrableOn_of_const_bound hf (C := 16384 * 17)
  intro q hq hq₀
  have hW : 0 < omegaSymbol q + t :=
    add_pos_of_pos_of_nonneg (positivity_on_box hq hq₀) ht.1
  refine (inv_ref_abs_le m hν ht.1 hq hW).trans ?_
  linarith only [omega_le_sixteen q, ht.2]

/-- The covariance at a folded momentum is nonzero away from the single
coarse zero, which can be discarded in Fourier integration. -/
public theorem referenceChain_refSymbolAlias_ne_zero {b s : ℕ} [NeZero b] [NeZero s]
    (m : ℕ) {ν t : ℝ} (hν : 1 / 2 ≤ ν) (ht : 0 ≤ t) {q : Fin 4 → ℝ}
    (hq : q ∈ momentumBox) (hq₀ : q ≠ 0) (k : Fin 4 → Fin s) :
    refSymbol b m ν t (aliasMomentum s q k) ≠ 0 := by
  let p := aliasMomentum s q k
  have hp : 0 < omegaSymbol p :=
    pos_of_mul_pos_right ((positivity_on_box hq hq₀).trans_le (omega_alias_lower q k)) (sq_nonneg _)
  have hlo (l : Fin 4 → Fin (b ^ m)) : 0 < aliasA (b ^ m) ν t p l :=
    (half_pos (add_pos_of_pos_of_nonneg hp ht)).trans_le (aliasA_lower p l hν ht)
  have hterms (l : Fin 4 → Fin (b ^ m)) :
      0 ≤ aliasF (b ^ m) p l ^ 2 / aliasA (b ^ m) ν t p l :=
    div_nonneg (sq_nonneg _) (hlo l).le
  apply ne_of_gt
  cases m with
  | zero =>
    have hF (v : ℝ) : aliasFactor 1 v = 1 := by
      unfold aliasFactor
      simp only [Nat.cast_one, one_mul]
      split_ifs with h
      · exact div_self ((Real.sin_eq_zero_iff_cos_eq.mp h).elim
          (fun h => h ▸ one_ne_zero) (fun h => h ▸ neg_ne_zero.mpr one_ne_zero))
      · exact div_self h
    have hpos : 0 < aliasF (b ^ 0) p 0 ^ 2 / aliasA (b ^ 0) ν t p 0 := by
      have hF' : aliasF (b ^ 0) p 0 = 1 := by simp only [pow_zero, aliasF, hF, Finset.prod_const_one]
      rw [hF', one_pow]
      exact div_pos zero_lt_one (hlo 0)
    exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => by positivity)
      (hpos.trans_le (Finset.single_le_sum (f := fun l =>
        aliasF (b ^ 0) p l ^ 2 / aliasA (b ^ 0) ν t p l) (fun l _ => hterms l) (Finset.mem_univ _)))
  | succ m =>
    have htau : 0 < tau b (m + 1) := by
      have h := Finset.single_le_sum
        (f := fun h : ℕ => (((b : ℝ) ^ 2)⁻¹) ^ h) (s := Finset.range (m + 1))
        (fun _ _ => by positivity) (show 0 ∈ Finset.range (m + 1) by simp)
      rw [pow_zero] at h
      exact zero_lt_one.trans_le h
    exact add_pos_of_pos_of_nonneg htau (Finset.sum_nonneg fun l _ => hterms l)

end Phi44.Proofs
