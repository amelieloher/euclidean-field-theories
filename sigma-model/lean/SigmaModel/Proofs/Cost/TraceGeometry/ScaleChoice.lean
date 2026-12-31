module

public import SigmaModel.Statements.Cost.TraceGeometry
import SigmaModel.Proofs.Drift.Grid.Scales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Trace scale choice

`CostTraceScaleChoice.Stmt` formalizes the cutoff, grid spacing, margin and radius
estimates in L5107–L5113.
-/

public section

open Real

namespace SigmaModel

private theorem traceFloorBounds {L b D : ℝ} (hL : 1 < L) (hb : 0 < b)
    (hlogb : 1 ≤ log b) (hD : 0 < D) (j : ℕ) :
    let m := ⌊log (L ^ j * b ^ (-D)) / log L⌋₊
    (j : ℝ) - (m : ℝ) ≤ (D / log L + 1) * log b ∧
      (m ≠ 0 → m < j ∧ b ^ D ≤ L ^ (j - m)) := by
  let x := log (L ^ j * b ^ (-D)) / log L
  let m := ⌊x⌋₊
  change (j : ℝ) - (m : ℝ) ≤ _ ∧ (m ≠ 0 → m < j ∧ _)
  have hL₀ : 0 < L := zero_lt_one.trans hL
  have hlogL := log_pos hL
  have hx : x = ((j : ℝ) * log L - D * log b) / log L := by
    dsimp [x]
    rw [log_mul (pow_pos hL₀ j).ne' (rpow_pos_of_pos hb _).ne', log_pow, log_rpow hb]
    ring
  refine ⟨?_, fun hm => ?_⟩
  · have h := Nat.lt_floor_add_one x
    change x < (m : ℝ) + 1 at h
    rw [hx, sub_div, mul_div_cancel_right₀ _ hlogL.ne', mul_div_right_comm] at h
    linarith only [h, hlogb]
  · have h := (Nat.le_floor_iff' hm).mp (show m ≤ ⌊x⌋₊ from le_rfl)
    rw [hx, le_div_iff₀ hlogL] at h
    have hmj : m < j := by
      by_contra! hjm
      have hc : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hjm
      linarith only [h, mul_le_mul_of_nonneg_right hc hlogL.le,
        mul_pos hD (zero_lt_one.trans_le hlogb)]
    refine ⟨hmj, (log_le_log_iff (rpow_pos_of_pos hb _) (pow_pos hL₀ _)).mp ?_⟩
    rw [log_rpow hb, log_pow, Nat.cast_sub hmj.le]
    linarith only [h]

private theorem remainingGridTop {n L j : ℕ} {β b : ℝ}
    (hL : 1 < (L : ℝ)) (hb : IsRemaining n β ((L : ℝ) ^ j) b) :
    j ≤ gridTop n L b β := by
  unfold gridTop
  apply Nat.le_floor
  rw [hb.2.2.2, sub_sub_cancel, log_pow]
  exact (le_div_iff₀ (log_pos hL)).mpr le_rfl

private theorem exists_log_mul_le_self {C : ℝ} (hC : 0 < C) :
    ∃ a : ℝ, ∀ b : ℝ, a ≤ b → 0 < b → C * log b ≤ b := by
  have ht : Filter.Tendsto (fun b : ℝ => log b / b) Filter.atTop (nhds 0) := by
    simpa only [pow_one, one_mul, add_zero] using
      tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp (ht.eventually_lt_const (inv_pos.mpr hC))
  refine ⟨a, fun b hab hb => ?_⟩
  have h := (div_lt_iff₀ hb).mp (ha b hab)
  calc
    C * log b ≤ C * (C⁻¹ * b) := mul_le_mul_of_nonneg_left h.le hC.le
    _ = b := by rw [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul]

private theorem tracePowerBounds {L b b' P D d p : ℝ} {m j : ℕ}
    (hL : 0 < L) (hb : 1 < b) (hbb' : b ≤ b') (hb' : b' ≤ 2 * b)
    (hth : 2 ^ D ≤ b) (hP : 0 < P) (hPD : P ≤ D) (hp : 1 ≤ p)
    (hd : p + D + 10 < d) (hmj : m ≤ j) (hpow : b ^ d ≤ L ^ (j - m)) :
    b' ^ P ≤ L ^ (j - m) ∧
      L ^ m * b' ^ D ≤ L ^ j * b ^ (-(p + 1)) ∧ L ^ j * b ^ (-(p + 1)) ≤ L ^ j := by
  have hb₀ := zero_lt_one.trans hb
  have hpD : b' ^ D ≤ b ^ (d - (p + 1)) := calc
    b' ^ D ≤ (2 * b) ^ D := rpow_le_rpow (hb₀.le.trans hbb') hb' (hP.le.trans hPD)
    _ = 2 ^ D * b ^ D := mul_rpow (by norm_num) hb₀.le
    _ ≤ b ^ D * b := by
      rw [mul_comm (b ^ D) b]
      exact mul_le_mul_of_nonneg_right hth (rpow_nonneg hb₀.le _)
    _ = b ^ (D + 1) := (rpow_add_one hb₀.ne' D).symm
    _ ≤ b ^ (d - (p + 1)) := rpow_le_rpow_of_exponent_le hb.le (by linarith only [hd])
  refine ⟨?_, ?_, ?_⟩
  · calc
      b' ^ P ≤ b' ^ D := rpow_le_rpow_of_exponent_le (hb.le.trans hbb') hPD
      _ ≤ b ^ (d - (p + 1)) := hpD
      _ ≤ b ^ d := rpow_le_rpow_of_exponent_le hb.le (by linarith only [hp])
      _ ≤ L ^ (j - m) := hpow
  · calc
      L ^ m * b' ^ D ≤ L ^ m * b ^ (d - (p + 1)) :=
        mul_le_mul_of_nonneg_left hpD (pow_nonneg hL.le _)
      _ = (L ^ m * b ^ d) * b ^ (-(p + 1)) := by
        rw [sub_eq_add_neg d, rpow_add hb₀, mul_assoc]
      _ ≤ (L ^ m * L ^ (j - m)) * b ^ (-(p + 1)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (pow_nonneg hL.le _))
          (rpow_nonneg hb₀.le _)
      _ = L ^ j * b ^ (-(p + 1)) := by rw [← pow_add, Nat.add_sub_of_le hmj]
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (rpow_le_one_of_one_le_of_nonpos hb.le (by linarith only [hp] : -(p + 1) ≤ 0))
      (pow_nonneg hL.le j)

theorem CostTraceScaleChoice.proof : CostTraceScaleChoice.Stmt := by
  intro n L hn hL _ H p₀ Pper D₀ D₁ _ hp hP hPD hd
  obtain ⟨c, Cgrid, H₀, hc, hCgrid, _, spacing⟩ := DriftGridSpacing.proof n L hn hL
  have hL' : 1 < (L : ℝ) := by exact_mod_cast (show 1 < L by omega)
  have hD : 0 < D₁ := by linarith only [hp, hP, hPD, hd]
  let F := D₁ / log L + 1
  let C := (1 + Cgrid) * F
  have hF : 0 < F := add_pos (div_pos hD (log_pos hL')) zero_lt_one
  have hC : 0 < C := mul_pos (add_pos zero_lt_one hCgrid) hF
  have hFC : F ≤ C := by
    dsimp only [C]
    rw [add_mul, one_mul]
    exact le_add_of_nonneg_right (mul_nonneg hCgrid.le hF.le)
  have hGC : Cgrid * F ≤ C := by
    dsimp only [C]
    rw [add_mul, one_mul]
    exact le_add_of_nonneg_left hF.le
  obtain ⟨A, hA⟩ := exists_log_mul_le_self hC
  let Bmin := max (max (exp 1) H₀) (max (2 ^ D₀) A)
  have hexp : 1 < exp 1 := by simpa only [exp_zero] using exp_lt_exp.mpr zero_lt_one
  have hminExp : exp 1 ≤ Bmin := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨C, Bmin, hC.le, hexp.trans_le hminExp, ?_⟩
  intro β _ j _ B hB hmin ℓ m r
  have hb : 1 < B j := hexp.trans_le (hminExp.trans hmin)
  have hb₀ := zero_lt_one.trans hb
  have hlogb := (le_log_iff_exp_le hb₀).mpr (hminExp.trans hmin)
  have hfloor := traceFloorBounds hL' hb₀ hlogb hD j
  change (j : ℝ) - (m : ℝ) ≤ F * log (B j) ∧
    (m ≠ 0 → m < j ∧ B j ^ D₁ ≤ (L : ℝ) ^ (j - m)) at hfloor
  have hmj : m ≤ j := by
    by_cases hm : m = 0
    · simp [hm]
    · exact (hfloor.2 hm).1.le
  have hgap : ((j - m : ℕ) : ℝ) ≤ F * log (B j) := by
    rw [Nat.cast_sub hmj]
    exact hfloor.1
  have hH₀ : H₀ ≤ B j :=
    (le_max_right (exp 1) H₀).trans ((le_max_left _ _ : _ ≤ Bmin).trans hmin)
  have hBj := hB j le_rfl
  have hspacing := spacing (B j) β hH₀ (hBj.le hn) m j hmj
    (remainingGridTop hL' hBj) (B m) (B j) (hB m hmj) hBj
  have hbbm : B j ≤ B m := sub_nonneg.mp
    ((mul_nonneg hc.le (Nat.cast_nonneg (j - m))).trans hspacing.1)
  have hstep : B m - B j ≤ C * log (B j) := calc
    _ ≤ Cgrid * ((j - m : ℕ) : ℝ) := hspacing.2
    _ ≤ Cgrid * (F * log (B j)) := mul_le_mul_of_nonneg_left hgap hCgrid.le
    _ = (Cgrid * F) * log (B j) := (mul_assoc ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hGC (log_nonneg hb.le)
  by_cases hm : m = 0
  · rw [ite_eq_left hm]
    have hB0 := hB 0 (Nat.zero_le j)
    rw [pow_zero] at hB0
    have heq := isRemaining_unique hn hB0 (isRemaining_one hB0.2.1)
    rw [hm, heq] at hstep
    apply (div_le_iff₀ hb₀).mpr
    rw [add_mul, one_mul, div_mul_cancel₀ _ hb₀.ne']
    linarith only [hstep]
  · rw [ite_eq_right hm]
    obtain ⟨hmlt, hpow⟩ := hfloor.2 hm
    have hlarge : A ≤ B j :=
      (le_max_right (2 ^ D₀) A).trans ((le_max_right _ _ : _ ≤ Bmin).trans hmin)
    have hth : (2 : ℝ) ^ D₀ ≤ B j :=
      (le_max_left _ A).trans ((le_max_right _ _ : _ ≤ Bmin).trans hmin)
    have hb2 : B m ≤ 2 * B j := by linarith only [hstep, hA (B j) hlarge hb₀]
    obtain ⟨hmargin, hr, hrℓ⟩ :=
      tracePowerBounds (zero_lt_one.trans hL') hb hbbm hb2 hth hP hPD hp hd hmj hpow
    exact ⟨hmlt, hgap.trans (mul_le_mul_of_nonneg_right hFC (log_nonneg hb.le)),
      hbbm, hstep, hmargin, hr, hrℓ⟩

end SigmaModel
