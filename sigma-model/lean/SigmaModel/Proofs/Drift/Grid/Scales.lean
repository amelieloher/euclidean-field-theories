module

public import SigmaModel.Statements.Drift.Scales
import SigmaModel.Proofs.Bg.Lattice.Sums.PowerSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Remaining stiffness on the observation grid

`DriftGridCalculus` uses the floor in L265 and the estimates in L2638–2642
and L2652–2656. `DriftGridSpacing` uses L2699–2707.
`DriftIntervalDistance` gives the estimate in L2660 and L6941.
-/

public section

open Real

namespace SigmaModel

private lemma stiffnessDenominator_pos {n : ℕ} (hn : 3 ≤ n) :
    0 < (n : ℝ) - 2 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

private lemma two_pi_gt_two : 2 < 2 * π := by
  linarith [pi_gt_three]

private lemma branch_le_one : (2 * π)⁻¹ ≤ (1 : ℝ) :=
  (inv_le_iff_one_le_mul₀ (by positivity)).2 (by linarith [two_pi_gt_two])

private lemma logLength_difference {n : ℕ} (hn : 3 ≤ n) (x y : ℝ) :
    ((n : ℝ) - 2) * (logLength n y - logLength n x) =
      2 * π * (y - x) - (log y - log x) := by
  rw [logLength, logLength, ← sub_div, mul_div_cancel₀ _ (stiffnessDenominator_pos hn).ne']
  ring

private lemma logLength_slopes {n : ℕ} (hn : 3 ≤ n) {x y : ℝ}
    (hx : 1 ≤ x) (hxy : x ≤ y) :
    (2 * π - 1) * (y - x) ≤ ((n : ℝ) - 2) * (logLength n y - logLength n x) ∧
      ((n : ℝ) - 2) * (logLength n y - logLength n x) ≤ 2 * π * (y - x) := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hy₀ := hx₀.trans_le hxy
  have hlog := log_le_sub_one_of_pos (div_pos hy₀ hx₀)
  rw [log_div hy₀.ne' hx₀.ne'] at hlog
  have hdiv : y / x - 1 ≤ y - x := by
    rw [← div_self hx₀.ne', ← sub_div]
    exact div_le_self (sub_nonneg.mpr hxy) hx
  rw [logLength_difference hn]
  constructor
  · linarith only [hlog.trans hdiv]
  · linarith only [log_le_log hx₀ hxy]

private lemma grid_surplus_bounds {n L i : ℕ} {H β : ℝ} (hn : 3 ≤ n) (hL : 1 < (L : ℝ))
    (hH : 1 ≤ H) (hβ : H ≤ β) (hi : i ≤ gridTop n L H β) :
    let k := gridTop n L H β - i
    let e := logLength n β - log ((L : ℝ) ^ i) - logLength n H - (k : ℝ) * log L
    0 ≤ e ∧ e < log L := by
  have hlog := log_pos hL
  have hbranch := branch_le_one.trans hH
  have hΦ := (logLength_strictMonoOn hn).monotoneOn hbranch (hbranch.trans hβ) hβ
  let a := (logLength n β - logLength n H) / log L
  have hlo := (le_div_iff₀ hlog).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hΦ) hlog.le))
  have hhi := (div_lt_iff₀ hlog).mp (Nat.lt_floor_add_one a)
  change (gridTop n L H β : ℝ) * log L ≤ _ at hlo
  change _ < ((gridTop n L H β : ℝ) + 1) * log L at hhi
  dsimp only
  rw [log_pow, Nat.cast_sub hi]
  constructor <;> linarith only [hlo, hhi]

private lemma grid_target_ge {n L i : ℕ} {H β : ℝ} (hn : 3 ≤ n) (hL : 1 < (L : ℝ))
    (hH : 1 ≤ H) (hβ : H ≤ β) (hi : i ≤ gridTop n L H β) :
    logLength n H ≤ logLength n β - log ((L : ℝ) ^ i) := by
  have he := (grid_surplus_bounds hn hL hH hβ hi).1
  linarith only [he, mul_nonneg (Nat.cast_nonneg (α := ℝ) (gridTop n L H β - i))
    (log_pos hL).le]

private lemma remaining_ge_threshold {n L i : ℕ} {H β B : ℝ}
    (hn : 3 ≤ n) (hL : 1 < (L : ℝ)) (hH : 1 ≤ H) (hβ : H ≤ β)
    (hi : i ≤ gridTop n L H β) (hB : IsRemaining n β ((L : ℝ) ^ i) B) :
    H ≤ B := by
  apply ((logLength_strictMonoOn hn).le_iff_le (branch_le_one.trans hH) hB.2.2.1).mp
  rw [hB.2.2.2]
  exact grid_target_ge hn hL hH hβ hi

private lemma stepH_logLength {n L k : ℕ} {H : ℝ} (hn : 3 ≤ n) :
    let h := stepH n L H k
    ((n : ℝ) - 2) * (logLength n h - logLength n H) =
      ((n : ℝ) - 2) * ((k : ℝ) * log L) - (log h - log H) := by
  dsimp only
  rw [logLength_difference hn]
  congr 1
  unfold stepH stiffGamma
  field_simp [pi_ne_zero]
  ring

private lemma gamma_pos {n L : ℕ} (hn : 3 ≤ n) (hL : 1 < (L : ℝ)) :
    0 < stiffGamma n L :=
  div_pos (mul_pos (stiffnessDenominator_pos hn) (log_pos hL)) (by positivity)

private lemma grid_distance {n L i : ℕ} {H β B : ℝ}
    (hn : 3 ≤ n) (hL : 1 < (L : ℝ)) (hH : 1 ≤ H) (hβ : H ≤ β)
    (hi : i ≤ gridTop n L H β) (hB : IsRemaining n β ((L : ℝ) ^ i) B) :
    let h := stepH n L H (gridTop n L H β - i)
    |B - h| ≤ (1 + ((n : ℝ) - 2) * log L) * (1 + log (h / H)) := by
  let k := gridTop n L H β - i
  let h := stepH n L H k
  let d := (n : ℝ) - 2
  let e := logLength n B - logLength n H - (k : ℝ) * log L
  change |B - h| ≤ (1 + d * log L) * (1 + log (h / H))
  have hd : 0 < d := stiffnessDenominator_pos hn
  have hHh : H ≤ h :=
    le_add_of_nonneg_right (mul_nonneg (gamma_pos hn hL).le (Nat.cast_nonneg k))
  have hH₀ : 0 < H := zero_lt_one.trans_le hH
  have hh₀ := hH₀.trans_le hHh
  have hlog := sub_nonneg.mpr (log_le_log hH₀ hHh)
  have he : 0 ≤ e ∧ e < log L := by
    simpa only [e, k, hB.2.2.2] using grid_surplus_bounds hn hL hH hβ hi
  have hstep : d * (logLength n h - logLength n H) =
      d * ((k : ℝ) * log L) - (log h - log H) := stepH_logLength hn
  have hscaled : d * (logLength n B - logLength n h) = d * e + (log h - log H) := by
    calc
      _ = d * (logLength n B - logLength n H) - d * (logLength n h - logLength n H) := by
        ring
      _ = _ := by rw [hstep]; dsimp only [e]; ring
  have hΦ : logLength n h ≤ logLength n B := by
    by_contra! hlt
    linarith only [hscaled, hlog, mul_nonneg hd.le he.1,
      mul_neg_of_pos_of_neg hd (sub_neg.mpr hlt)]
  have hhB := ((logLength_strictMonoOn hn).le_iff_le
    (branch_le_one.trans (hH.trans hHh)) hB.2.2.1).mp hΦ
  have hslope := (logLength_slopes hn (hH.trans hHh) hhB).1
  change (2 * π - 1) * (B - h) ≤ d * (logLength n B - logLength n h) at hslope
  have hdiff : B - h ≤ d * log L + (log h - log H) := by
    linarith only [hslope, hscaled, mul_le_mul_of_nonneg_left he.2.le hd.le,
      mul_nonneg (show 0 ≤ 2 * π - 2 by linarith [two_pi_gt_two]) (sub_nonneg.mpr hhB)]
  rw [abs_of_nonneg (sub_nonneg.mpr hhB), log_div hh₀.ne' hH₀.ne']
  nlinarith only [hdiff, mul_nonneg (mul_nonneg hd.le (log_pos hL).le) hlog]

theorem DriftGridSpacing.proof : DriftGridSpacing.Stmt := by
  intro n L hn hL
  have hL' : 1 < (L : ℝ) := by exact_mod_cast (show 1 < L by omega)
  have hd := stiffnessDenominator_pos hn
  have hlog := log_pos hL'
  refine ⟨stiffGamma n L, ((n : ℝ) - 2) * log L, 2, gamma_pos hn hL',
    mul_pos hd hlog, by norm_num, ?_⟩
  intro H β hH hβ i j hij hj B B' hB hB'
  have hH' : 1 ≤ H := (by norm_num : (1 : ℝ) ≤ 2).trans hH
  have hHB' := remaining_ge_threshold hn hL' hH' hβ hj hB'
  have hΦ : logLength n B - logLength n B' = ((j - i : ℕ) : ℝ) * log L := by
    rw [hB.2.2.2, hB'.2.2.2, log_pow, log_pow, Nat.cast_sub hij]
    ring
  have hB'B := ((logLength_strictMonoOn hn).le_iff_le hB'.2.2.1 hB.2.2.1).mp
    (sub_nonneg.mp (hΦ ▸ mul_nonneg (Nat.cast_nonneg (j - i)) hlog.le))
  obtain ⟨hlo, hhi⟩ := logLength_slopes hn (hH'.trans hHB') hB'B
  rw [hΦ] at hlo hhi
  constructor
  · unfold stiffGamma
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * π)]
    calc
      _ = ((n : ℝ) - 2) * ((j - i : ℕ) * log L) := by ring
      _ ≤ _ := by simpa only [mul_comm (B - B') (2 * π)] using hhi
  · linarith only [hlo, mul_nonneg (show 0 ≤ 2 * π - 2 by linarith [two_pi_gt_two])
      (sub_nonneg.mpr hB'B)]

private lemma exists_remaining_on_grid {n L i : ℕ} {H β : ℝ}
    (hn : 3 ≤ n) (hL : 1 < (L : ℝ)) (hH : 1 ≤ H) (hβ : H ≤ β)
    (hi : i ≤ gridTop n L H β) :
    ∃ B, IsRemaining n β ((L : ℝ) ^ i) B := by
  have hbranch := branch_le_one.trans hH
  exact exists_isRemaining hn (one_le_pow₀ hL.le) (hbranch.trans hβ)
    (((logLength_strictMonoOn hn).monotoneOn le_rfl hbranch hbranch).trans
      (grid_target_ge hn hL hH hβ hi))

-- Real-exponent version of the logarithm comparison in Bg/Lattice/Sums/PowerSum.lean.
private lemma log_rpow_ratio {D a t : ℝ} (hD : 0 ≤ D) (ha : 0 < a)
    (hla : 2 * (D + 1) ≤ log a) (ht : 1 ≤ t) :
    log (a * t) ^ D ≤ log a ^ D * t ^ (1 / 2 : ℝ) := by
  let K := 2 * (D + 1)
  let r := K⁻¹
  have hK : 0 < K := by dsimp [K]; linarith
  have hr : 0 < r := inv_pos.mpr hK
  have hla₀ : 0 < log a := hK.trans_le hla
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hpow : 1 ≤ t ^ r := by
    simpa only [one_rpow] using rpow_le_rpow zero_le_one ht hr.le
  have hlog := log_le_sub_one_of_pos (rpow_pos_of_pos ht₀ r)
  rw [log_rpow ht₀] at hlog
  have hscaled := mul_le_mul_of_nonneg_left hlog hK.le
  rw [← mul_assoc, show K * r = 1 from mul_inv_cancel₀ hK.ne', one_mul] at hscaled
  have hbound : log a + log t ≤ log a * t ^ r := by
    linarith only [hscaled, mul_le_mul_of_nonneg_right hla (sub_nonneg.mpr hpow)]
  have hrd : r * D ≤ 1 / 2 := by
    rw [show r * D = D / K by simp only [r, inv_mul_eq_div], div_le_iff₀ hK]
    dsimp [K]
    linarith
  rw [log_mul ha.ne' ht₀.ne']
  calc
    _ ≤ (log a * t ^ r) ^ D := rpow_le_rpow (add_nonneg hla₀.le (log_nonneg ht)) hbound hD
    _ = log a ^ D * t ^ (r * D) := by
      rw [mul_rpow hla₀.le (rpow_nonneg ht₀.le _), rpow_mul ht₀.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le ht hrd)
      (rpow_nonneg hla₀.le _)

private lemma log_weight_bound {D a b : ℝ} (hD : 0 ≤ D) (ha : 0 < a)
    (hla : 2 * (D + 1) ≤ log a) (hab : a ≤ b) :
    log b ^ D / b ^ 2 ≤ (log a ^ D / a ^ 2) * (b / a) ^ (-(3 / 2) : ℝ) := by
  let t := b / a
  have ht : 1 ≤ t := (le_div_iff₀ ha).mpr (by simpa only [one_mul])
  have ht₀ := zero_lt_one.trans_le ht
  have hb : b = a * t := by dsimp [t]; field_simp
  change _ ≤ (log a ^ D / a ^ 2) * t ^ (-(3 / 2) : ℝ)
  rw [hb]
  refine (div_le_div_of_nonneg_right (log_rpow_ratio hD ha hla ht) (sq_nonneg _)).trans_eq ?_
  rw [show (-(3 / 2) : ℝ) = 1 / 2 - 2 by norm_num, rpow_sub ht₀, rpow_ofNat, mul_pow]
  ring

private lemma log_tail_bound {D a d : ℝ} (hD : 0 ≤ D) (ha₁ : 1 ≤ a)
    (hla : 2 * (D + 1) ≤ log a) (hd : 0 < d) (j : ℕ) (b : ℕ → ℝ)
    (hb : ∀ i < j, a + d * i ≤ b i) :
    (∑ i ∈ Finset.range j, log (b i) ^ D / b i ^ 2) ≤ (1 + 2 / d) * (log a ^ D / a) := by
  have ha := zero_lt_one.trans_le ha₁
  have hgrid (i : ℕ) (hi : i < j) : 1 + (d / a) * i ≤ b i / a := by
    apply (le_div_iff₀ ha).mpr
    calc
      _ = a + d * i := by field_simp
      _ ≤ _ := hb i hi
  have hpower := Bg.PowerSumComparison.proof (3 / 2) 1 (d / a) (by norm_num) zero_lt_one
    (div_pos hd ha) j (fun i => b i / a) hgrid
  let w := log a ^ D / a ^ 2
  have hw : 0 ≤ w := div_nonneg (rpow_nonneg (log_nonneg ha₁) _) (sq_nonneg _)
  calc
    _ ≤ ∑ i ∈ Finset.range j, w * (b i / a) ^ (-(3 / 2) : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      exact log_weight_bound hD ha hla
        ((le_add_of_nonneg_right (by positivity : 0 ≤ d * (i : ℝ))).trans
          (hb i (Finset.mem_range.mp hi)))
    _ ≤ w * (1 + 2 / d * a) := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hw
      simp only [one_rpow] at hpower
      refine hpower.trans_eq ?_
      field_simp
      ring
    _ ≤ w * (a + 2 / d * a) := mul_le_mul_of_nonneg_left (add_le_add_left ha₁ _) hw
    _ = _ := by dsimp only [w]; field_simp

private lemma stepH_tail_bound {n L N j : ℕ} {D H : ℝ}
    (hj : j ≤ N) (hD : 0 ≤ D) (hH : 1 ≤ H) (hlH : 2 * (D + 1) ≤ log H)
    (hγ : 0 < stiffGamma n L) :
    let a := stepH n L H (N - j)
    (∑ i ∈ Finset.range j, log (stepH n L H (N - i)) ^ D / stepH n L H (N - i) ^ 2) ≤
      (1 + 2 / stiffGamma n L) * (log a ^ D / a) := by
  let a := stepH n L H (N - j)
  let b := fun i : ℕ => stepH n L H ((N - j) + (i + 1))
  have hHa : H ≤ a := le_add_of_nonneg_right (mul_nonneg hγ.le (Nat.cast_nonneg _))
  have hb (i : ℕ) : a + stiffGamma n L * i ≤ b i := by
    simp only [a, b, stepH, Nat.cast_add, Nat.cast_one]
    linarith only [hγ]
  change _ ≤ (1 + 2 / stiffGamma n L) * (log a ^ D / a)
  calc
    _ = ∑ i ∈ Finset.range j, log (b i) ^ D / b i ^ 2 := by
      rw [← Finset.sum_range_reflect
        (fun i => log (stepH n L H (N - i)) ^ D / stepH n L H (N - i) ^ 2) j]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hk : N - (j - 1 - i) = (N - j) + (i + 1) := by omega
      simp only [b, hk]
    _ ≤ _ := log_tail_bound hD (hH.trans hHa)
      (hlH.trans (log_le_log (zero_lt_one.trans_le hH) hHa)) hγ j b fun i _ => hb i

theorem DriftGridCalculus.proof : DriftGridCalculus.Stmt := by
  intro n L hn hL D hD
  have hL' : 1 < (L : ℝ) := by exact_mod_cast (show 1 < L by omega)
  have hγ := gamma_pos hn hL'
  let C₁ := 1 + ((n : ℝ) - 2) * log L
  let C₂ := 1 + 2 / stiffGamma n L
  let H₀ := max 2 (exp (2 * (D + 1)))
  have hC₁ : 0 < C₁ := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (stiffnessDenominator_pos hn).le (log_nonneg hL'.le))
  refine ⟨max C₁ C₂, H₀, hC₁.trans_le (le_max_left _ _),
    (by norm_num : (1 : ℝ) < 2).trans_le (le_max_left _ _), ?_⟩
  intro H β hH hβ
  have hH₁ : 1 ≤ H := (by norm_num : (1 : ℝ) ≤ 2).trans
    ((le_max_left (2 : ℝ) _).trans hH)
  have hH₀' : 0 < H := zero_lt_one.trans_le hH₁
  have hlH : 2 * (D + 1) ≤ log H := (le_log_iff_exp_le hH₀').mpr ((le_max_right _ _).trans hH)
  refine ⟨fun i hi => exists_remaining_on_grid hn hL' hH₁ hβ hi, ?_, ?_⟩
  · intro i hi B hB
    let h := stepH n L H (gridTop n L H β - i)
    have hHh : H ≤ h := le_add_of_nonneg_right (mul_nonneg hγ.le (Nat.cast_nonneg _))
    have hlog : 0 ≤ log (h / H) := log_nonneg ((le_div_iff₀ hH₀').mpr (by simpa only [one_mul]))
    exact ⟨remaining_ge_threshold hn hL' hH₁ hβ hi hB,
      (grid_distance hn hL' hH₁ hβ hi hB).trans
        (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (by positivity))⟩
  · intro j hj
    let a := stepH n L H (gridTop n L H β - j)
    have hHa : H ≤ a := le_add_of_nonneg_right (mul_nonneg hγ.le (Nat.cast_nonneg _))
    have hw : 0 ≤ log a ^ D / a := div_nonneg (rpow_nonneg (log_nonneg (hH₁.trans hHa)) _)
      (hH₀'.trans_le hHa).le
    exact (stepH_tail_bound hj hD hH₁ hlH hγ).trans
      (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hw)

theorem DriftIntervalDistance.proof : DriftIntervalDistance.Stmt := by
  intro n L hn hL K hK
  have hL' : 1 < (L : ℝ) := by exact_mod_cast (show 1 < L by omega)
  let C := 1 + ((n : ℝ) - 2) * log L
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (stiffnessDenominator_pos hn).le (log_nonneg hL'.le))
  refine ⟨C + K, 2, add_pos_of_pos_of_nonneg hC hK, by norm_num, ?_⟩
  intro H β hH hβ
  dsimp only
  intro j hj B b hB hb
  let h := stepH n L H (gridTop n L H β - j)
  have hH₁ : 1 ≤ H := (by norm_num : (1 : ℝ) ≤ 2).trans hH
  have hH₀ : 0 < H := zero_lt_one.trans_le hH₁
  have hHh : H ≤ h := le_add_of_nonneg_right
    (mul_nonneg (gamma_pos hn hL').le (Nat.cast_nonneg _))
  have hlog : 0 ≤ log (h / H) := log_nonneg ((le_div_iff₀ hH₀).mpr (by simpa only [one_mul]))
  change |b - h| ≤ (C + K) * (1 + log (h / H))
  calc
    _ ≤ |b - B| + |B - h| := abs_sub_le b B h
    _ ≤ K + C * (1 + log (h / H)) := add_le_add hb (grid_distance hn hL' hH₁ hβ hj hB)
    _ ≤ _ := by linarith only [mul_nonneg hK hlog]

end SigmaModel
