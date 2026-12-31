module

public import SigmaModel.Proofs.FieldLimit.Scale.Ancestor
public import SigmaModel.Proofs.FieldLimit.Split.Scales
public import SigmaModel.Proofs.Mob.Telescope.Window

/-! Thresholds and scalar budgets for the ancestor comparisons, L7885–L7888 and L7954–L7957. -/

public section

namespace SigmaModel.FieldValueAnchor

open Real

/-- The logarithmic ancestor depth is bounded by a fixed multiple of log(2m). -/
theorem depth_bound {L : ℕ} (hL : 4 ≤ L) {m : ℝ} (hm : 2 ≤ m) :
    let d := ⌈log (100 * m ^ 2) / log L⌉₊
    (d : ℝ) ≤ ((log 100 / log 2 + 2) / log L + 1 / log 2) * log (2*m) := by
  have hl : 0 < log L := log_pos (by exact_mod_cast (show 1 < L by omega))
  have hm0 : 0 < m := by linarith
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have hm2 : log 2 ≤ log (2*m) := log_le_log (by norm_num) (by linarith)
  have hmle : log m ≤ log (2*m) := log_le_log hm0 (by linarith)
  have hlog100 : 0 ≤ log 100 := log_nonneg (by norm_num)
  have hc := (Nat.ceil_lt_add_one (div_nonneg
    (log_nonneg (by nlinarith : 1 ≤ 100*m^2)) hl.le)).le
  rw [log_mul (by norm_num) (pow_ne_zero _ hm0.ne'), log_pow, Nat.cast_ofNat] at hc
  have h₁ : log 100 ≤ (log 100 / log 2) * log (2*m) := by
    calc
      _ = (log 100 / log 2) * log 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hm2 (by positivity)
  have h₂ : 1 ≤ (1 / log 2) * log (2*m) := by
    calc
      _ = (1 / log 2) * log 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hm2 (by positivity)
  dsimp only
  rw [log_mul (by norm_num) (pow_ne_zero _ hm0.ne'), log_pow, Nat.cast_ofNat]
  refine hc.trans ?_
  calc
    _ ≤ ((log 100 / log 2) * log (2*m) + 2 * log (2*m)) / log L +
        (1 / log 2) * log (2*m) :=
      add_le_add (div_le_div_of_nonneg_right (by linarith) hl.le) h₂
    _ = _ := by ring

/-- A logarithmic bound absorbs the length defect and the comparison of the
smooth field with the reference spin. -/
theorem budgets {m b Bj depth Ct Cd Cs Cg K : ℝ}
    (hm : 2 ≤ m) (hb : 1 ≤ b) (hBj : b / 8 ≤ Bj)
    (_hdepth : 0 ≤ depth) (hdep : depth ≤ K * log (2*m))
    (hCt : 0 ≤ Ct) (hCd : 0 ≤ Cd) (hCs : 0 ≤ Cs) (hCg : 0 ≤ Cg)
    (hK : 0 ≤ K) :
    let A := Ct * (2 * (Cd / b ^ 2))
    let D := Ct * (2 * (Cd / b ^ 2 + 4*Cs / sqrt b + Cg * sqrt (depth / Bj)))
    let F := Ct * (2 * ((Cd+4*Cs) / sqrt (log 2) + Cg * sqrt (8*K)))
    A + D^2 ≤ (2*Ct*Cd / log 2 + F^2) * log (2*m) / b ∧
      sqrt b * D ≤ F * sqrt (log (2*m)) := by
  have hb0 : 0 < b := by linarith
  have hBj0 : 0 < Bj := by linarith
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hlog : log 2 ≤ log (2*m) := log_le_log (by norm_num) (by linarith)
  have hlm : 0 < log (2*m) := hl.trans_le hlog
  have hsr : 0 < sqrt b := sqrt_pos.mpr hb0
  have hsr' : sqrt b ≤ b^2 := by
    have h : sqrt b ≤ b := (sqrt_le_iff).2 ⟨hb0.le, by nlinarith⟩
    exact h.trans (by nlinarith)
  have hc : sqrt b * (Cd / b^2) ≤ Cd := by
    rw [mul_comm (sqrt b), div_mul_eq_mul_div]
    exact (div_le_iff₀ (by positivity : 0 < b^2)).mpr
      (mul_le_mul_of_nonneg_left hsr' hCd)
  have hd' : b * (depth / Bj) ≤ 8*K*log (2*m) := by
    rw [← mul_div_assoc, div_le_iff₀ hBj0]
    calc
      b * depth ≤ b * (K * log (2*m)) := mul_le_mul_of_nonneg_left hdep hb0.le
      _ ≤ (8 * Bj) * (K * log (2*m)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  have hroot : sqrt b * sqrt (depth / Bj) ≤ sqrt (8*K) * sqrt (log (2*m)) := by
    rw [← sqrt_mul hb0.le, ← sqrt_mul (by positivity : 0 ≤ 8*K)]
    exact sqrt_le_sqrt hd'
  have hlogratio : 1 ≤ sqrt (log (2*m)) / sqrt (log 2) :=
    (one_le_div (sqrt_pos.mpr hl)).mpr (sqrt_le_sqrt hlog)
  let A := Ct * (2 * (Cd / b^2))
  let D := Ct * (2 * (Cd / b^2 + 4*Cs / sqrt b + Cg * sqrt (depth / Bj)))
  let F := Ct * (2 * ((Cd+4*Cs) / sqrt (log 2) + Cg * sqrt (8*K)))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hDscale : sqrt b * D ≤ F * sqrt (log (2*m)) := by
    dsimp [D, F]
    calc
      _ = Ct * (2 * (sqrt b * (Cd / b^2) + 4*Cs +
          Cg * (sqrt b * sqrt (depth / Bj)))) := by field_simp
      _ ≤ Ct * (2 * (Cd + 4*Cs + Cg * (sqrt (8*K)*sqrt (log (2*m))))) := by
        gcongr
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hlogratio (show 0 ≤ Cd+4*Cs by positivity)
        calc
          _ ≤ Ct * (2 * (((Cd+4*Cs) / sqrt (log 2) + Cg * sqrt (8*K)) *
              sqrt (log (2*m)))) := by
            apply mul_le_mul_of_nonneg_left _ hCt
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            linarith only [show (Cd+4*Cs) ≤ ((Cd+4*Cs) / sqrt (log 2)) *
              sqrt (log (2*m)) from by
                convert h using 1 <;> ring]
          _ = _ := by ring
  have hDsq : D^2 ≤ F^2 * log (2*m) / b := by
    have h := pow_le_pow_left₀ (mul_nonneg hsr.le hD) hDscale 2
    have hleft : (sqrt b * D)^2 = b * D^2 := by rw [mul_pow, sq_sqrt hb0.le]
    have hright : (F * sqrt (log (2*m)))^2 = F^2 * log (2*m) := by
      rw [mul_pow, sq_sqrt hlm.le]
    rw [hleft, hright] at h
    exact (le_div_iff₀ hb0).mpr (by linarith)
  have hAscale : A ≤ (2*Ct*Cd / log 2)*log (2*m) / b := by
    have h₁ : 1 ≤ log (2*m) / log 2 := (one_le_div hl).mpr hlog
    have h₂ : 2*Ct*Cd/b^2 ≤ 2*Ct*Cd/b :=
      div_le_div_of_nonneg_left (by positivity) hb0 (by nlinarith)
    dsimp [A]
    calc
      _ = 2*Ct*Cd/b^2 := by ring
      _ ≤ _ := h₂
      _ ≤ 2*Ct*Cd * (log (2*m) / log 2) / b := by
        apply div_le_div_of_nonneg_right _ hb0.le
        simpa only [mul_one] using mul_le_mul_of_nonneg_left h₁
          (show 0 ≤ 2*Ct*Cd by positivity)
      _ = _ := by ring
  refine ⟨?_, hDscale⟩
  change A+D^2 ≤ (2*Ct*Cd / log 2 + F^2) * log (2*m) / b
  calc
    _ ≤ (2*Ct*Cd / log 2)*log (2*m)/b + F^2*log (2*m)/b := add_le_add hAscale hDsq
    _ = _ := by ring

end SigmaModel.FieldValueAnchor
