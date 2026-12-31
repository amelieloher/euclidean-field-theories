module

public import Phi44.Proofs.S8b.Exports.Alias
import Phi44.Proofs.S8b.Exports.CentralVariance
import Phi44.Proofs.S7.Ref.ProfileFourier
import Phi44.Proofs.S7.Ref.RealSymbol
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The selected alias in the prediction coefficient

The four sinc factors are bounded below at low momentum and one
factor gives the decay at high momentum, paper line 2682.
-/

namespace Phi44.Proofs

open scoped Matrix

private theorem exports_abs_factor_period (s : ℕ) (p : ℝ) :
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

private theorem exports_abs_factor_le_one (s : ℕ) [NeZero s] (p : ℝ) : |aliasFactor s p| ≤ 1 := by
  have hsin (n : ℕ) : |Real.sin (n * (p / 2))| ≤ n * |Real.sin (p / 2)| := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (Real.abs_sin_add_le _ _).trans (by linarith only [ih])
  unfold aliasFactor
  split_ifs with h
  · have hc : |Real.cos (p / 2)| = 1 := by
      have hh := Real.sin_sq_add_cos_sq (p / 2)
      rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] at hh
      rw [← Real.sqrt_sq_eq_abs, hh, Real.sqrt_one]
    rw [abs_div, hc, div_one]
    exact Real.abs_cos_le_one _
  · rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
    refine (div_le_one (mul_pos (Nat.cast_pos.mpr (NeZero.pos s)) (abs_pos.mpr h))).mpr ?_
    rw [mul_div_assoc]
    exact hsin s

private noncomputable def exports_centered_angle {N : ℕ} [NeZero N] (p : TorusSite N) (i : Fin 4) :=
  2 * Real.pi * ((p i).valMinAbs : ℝ) / N

private theorem exports_centered_angle_abs_le {N : ℕ} [NeZero N] (p : TorusSite N) (i : Fin 4) :
    |exports_centered_angle p i| ≤ Real.pi := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have h : ((p i).valMinAbs.natAbs : ℝ) * 2 ≤ N := by
    exact_mod_cast (Nat.le_div_two_iff_mul_two_le.mp (p i).natAbs_valMinAbs_le)
  unfold exports_centered_angle
  rw [abs_div, abs_of_pos hN, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi),
    ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact (div_le_iff₀ hN).mpr (by nlinarith only [mul_le_mul_of_nonneg_left h Real.pi_pos.le])

private theorem exports_centered_factor {L : ℕ} [NeZero L] (p : TorusSite L) (i : Fin 4) (s : ℕ) :
    |aliasFactor s (torusMomentum p i)| = |aliasFactor s (exports_centered_angle p i)| := by
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  unfold exports_centered_angle torusMomentum
  rw [ZMod.valMinAbs_def_pos]
  split_ifs
  · norm_cast
  · have he : 2 * Real.pi * ((↑(p i).val : ℝ) - ↑L) / ↑L + 2 * Real.pi =
        2 * Real.pi * (↑(p i).val : ℝ) / ↑L := by
      field_simp [hL]
      ring
    push_cast
    rw [← he, exports_abs_factor_period]

/-- At small folded momentum every factor of the selected alias is bounded
below by one half. At nonzero momentum one factor supplies inverse-momentum
decay. -/
public theorem exports_selected_alias_bounds {s N : ℕ} [NeZero s] [NeZero N]
    (j : TorusSite N) (k : Fin 4 → Fin s) :
    let p := exportsAliasIndex j k
    let f := aliasF s (torusMomentum j) k
    ((s : ℝ) * momNorm p ≤ 2 → (1 / 16 : ℝ) ≤ |f|) ∧
    (p ≠ 0 → |f| ≤ 8 / ((s : ℝ) * momNorm p)) := by
  intro p f
  let q := exports_centered_angle p
  have hmoment : torusMomentum p = aliasMomentum s (torusMomentum j) k := by
    have hp : p = profileAliasIndex s N (j, k) := by
      funext i
      unfold p exportsAliasIndex
      rw [← profileAliasIndex_val]
      exact (ZMod.natCast_zmod_val _)
    rw [hp, profileAliasIndex_momentum]
  have hprod : |f| = ∏ i, |aliasFactor s (q i)| := by
    unfold f aliasF
    rw [← hmoment, Finset.abs_prod]
    exact Finset.prod_congr rfl fun i _ => exports_centered_factor p i s
  have hs : 0 < (s : ℝ) := by exact_mod_cast NeZero.pos s
  have hnorm : momNorm p ^ 2 = ∑ i, q i ^ 2 := by
    unfold momNorm
    exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hle (i : Fin 4) : |q i| ≤ momNorm p := by
    have hh := Finset.single_le_sum (f := fun z => q z ^ 2) (fun z _ => sq_nonneg (q z))
      (Finset.mem_univ i)
    rw [← hnorm, ← sq_abs (q i)] at hh
    exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (Real.sqrt_nonneg _) hh
  constructor
  · intro hsmall
    have hi (i : Fin 4) : 1 / 2 ≤ |aliasFactor s (q i)| := by
      have ha : |(s : ℝ) * q i| ≤ Real.pi := by
        rw [abs_mul, abs_of_pos hs]
        exact ((mul_le_mul_of_nonneg_left (hle i) hs.le).trans hsmall).trans
          (by linarith only [Real.pi_gt_three])
      have hh := aliasFactor_central_abs_ge (s := s) ha
      rwa [mul_div_cancel_left₀ _ hs.ne'] at hh
    rw [hprod]
    have hh : (∏ _ : Fin 4, (1 / 2 : ℝ)) ≤ ∏ i : Fin 4, |aliasFactor s (q i)| :=
      Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun i _ => hi i)
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, show (1 / 2 : ℝ) ^ 4 = 1 / 16 by norm_num] using hh
  · intro hp
    have hpos := momNorm_pos hp
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4)) (fun k => |q k|)
      ⟨0, Finset.mem_univ _⟩
    have hmax : momNorm p ≤ 2 * |q i| := by
      apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
      rw [hnorm]
      calc
        _ ≤ ∑ _ : Fin 4, |q i| ^ 2 := Finset.sum_le_sum fun k hk => by
          rw [← sq_abs (q k)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hi k hk) 2
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hq : 0 < |q i| := by linarith
    have hπ : |q i / 2| ≤ Real.pi / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right (exports_centered_angle_abs_le p i) (by norm_num)
    have hsin : |q i| / 4 ≤ |Real.sin (q i / 2)| := by
      have h := Real.mul_abs_le_abs_sin hπ
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
      have hc : (1 / 2 : ℝ) ≤ 2 / Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_le_four])
      exact (by nlinarith only [mul_le_mul_of_nonneg_right hc (abs_nonneg (q i)), h])
    have hn : Real.sin (q i / 2) ≠ 0 := abs_ne_zero.mp (ne_of_gt ((by positivity : 0 < |q i| / 4).trans_le hsin))
    have hfac : |aliasFactor s (q i)| ≤ 4 / ((s : ℝ) * |q i|) := by
      simp only [aliasFactor, ite_eq_right hn, abs_div, abs_mul, abs_of_pos hs]
      refine (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)).trans ?_
      apply (div_le_div_iff₀ (mul_pos hs (abs_pos.mpr hn)) (mul_pos hs hq)).mpr
      have hh := mul_le_mul_of_nonneg_left hsin hs.le
      linarith only [hh]
    have hj : |f| ≤ |aliasFactor s (q i)| := by
      rw [hprod, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
      apply mul_le_of_le_one_left (abs_nonneg _)
      exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun k _ => exports_abs_factor_le_one s (q k))
    refine (hj.trans hfac).trans ?_
    apply (div_le_div_iff₀ (mul_pos hs hq) (mul_pos hs hpos)).mpr
    exact (by nlinarith only [mul_le_mul_of_nonneg_left hmax hs.le])

end Phi44.Proofs
