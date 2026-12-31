module

public import YMFlow.M1.Proofs.Byparts.CoreB
import YMFlow.Lib.Graphs.Graphs05
public import YMFlow.Lib.Laplace.Laplace01
public import YMFlow.Lib.Misc.Misc09

/-!
# Byparts, helper: from the bound of one setting to `Fb α^{-1/2+ε₁}`

`η ≤ s η_p(ℓ)`, `P ≤ P̄(ℓ)` with `η_p`, `P̄` of slower than polynomial growth in `α`, and the total
`W₀(Cχ x_A + η + s C_L x_B) + T_l(P + 1) ≤ s Pol(α)`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Byparts

open MeasureTheory Metric YMFlow Matrix Filter
open scoped ENNReal

/-- The polynomial factor. -/
def Pol (D k b W0 Cχ CL Cv C' CB CT CJ Tl cF Col : ℝ) (β : ℝ) : ℝ :=
  W0 * (Cχ + (CL * |Cv| + 2 * |C'| + |CB| * Real.log β ^ k +
      CT * (3 * Real.log β ^ (2 * D + 7)) ^ 2) + CL * |CJ|) +
    Tl * (cF⁻¹ * (2 * Real.log β ^ (2 * D + 7) * Lib.Laplace.cnt ((Real.log β ^ D + 1) * b) +
      Col * (Real.log β ^ D * Lib.Laplace.cnt (Real.log β ^ D))) + 1)

theorem subPow_Pol (D k b W0 Cχ CL Cv C' CB CT CJ Tl cF Col : ℝ) :
    Lib.Laplace.SubPow (Pol D k b W0 Cχ CL Cv C' CB CT CJ Tl cF Col) := by
  have hL := Lib.Laplace.SubPow.logpow (2 * D + 7)
  have hD := Lib.Laplace.SubPow.logpow D
  exact ((Lib.Laplace.SubPow.const W0).mul (((Lib.Laplace.SubPow.const Cχ).add ((((Lib.Laplace.SubPow.const _).add
    (Lib.Laplace.SubPow.const _)).add ((Lib.Laplace.SubPow.const |CB|).mul (Lib.Laplace.SubPow.logpow k))).add
    ((Lib.Laplace.SubPow.const CT).mul (((Lib.Laplace.SubPow.const 3).mul hL).pow 2)))).add (Lib.Laplace.SubPow.const _))).add
    ((Lib.Laplace.SubPow.const Tl).mul (((Lib.Laplace.SubPow.const cF⁻¹).mul
    ((((Lib.Laplace.SubPow.const 2).mul hL).mul (Lib.Laplace.subPow_cnt ((hD.add (Lib.Laplace.SubPow.const 1)).mul
      (Lib.Laplace.SubPow.const b)))).add ((Lib.Laplace.SubPow.const Col).mul (hD.mul (Lib.Laplace.subPow_cnt hD))))).add
      (Lib.Laplace.SubPow.const 1)))

/-- The final algebra. -/
theorem total_le {W0 Cχ xA η s CL xB Tl Pm ηp CJ Tl' Pb : ℝ} (hW0 : 0 ≤ W0) (hCχ : 0 ≤ Cχ)
    (hs : 0 ≤ s) (hCL : 0 ≤ CL) (hTl : 0 ≤ Tl) (hPm : 0 ≤ Pm) (hxA : xA ≤ s)
    (hxB : xB ≤ |CJ|) (hη : η ≤ s * ηp) (hTl' : Tl ≤ Tl' * s) (hPb : Pm ≤ Pb) :
    W0 * (Cχ * xA + η + s * CL * xB) + Tl * (Pm + 1) ≤
      s * (W0 * (Cχ + ηp + CL * |CJ|) + Tl' * (Pb + 1)) := by
  have h1 : Cχ * xA + η + s * CL * xB ≤ s * (Cχ + ηp + CL * |CJ|) := by
    have := mul_le_mul_of_nonneg_left hxA hCχ
    have := mul_le_mul_of_nonneg_left hxB (mul_nonneg hs hCL)
    nlinarith
  have h2 : Tl * (Pm + 1) ≤ Tl' * s * (Pb + 1) :=
    mul_le_mul hTl' (by linarith) (by linarith) (hTl.trans hTl')
  have h3 := mul_le_mul_of_nonneg_left h1 hW0
  nlinarith

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

theorem etaL_le (hβ : 1 ≤ F.βs m) {CL Cv c' C' R' CB cB k CT : ℝ} (hc' : 0 < c') (hCL : 0 ≤ CL)
    (hcB : 0 < cB) (hR : Rlow (Real.log (F.βs m)) ≤ R')
    (hRl : F.βs m ^ |C'| * Real.exp (-(c' * Rlow (Real.log (F.βs m))) /
      (1 + Real.log (F.βs m) ^ 2)) ≤ S.s) (hk : 0 ≤ Real.log (F.βs m) ^ k) :
    etaL S CL (|Cv| * F.βs m ^ (-1 : ℝ)) c' C' R'
        (CB * Real.log (F.βs m) ^ k * F.βs m ^ (-1 - cB)) CT ≤
      S.s * (CL * |Cv| + 2 * |C'| + |CB| * Real.log (F.βs m) ^ k + CT * (3 * Lib.Misc.L7 S) ^ 2) := by
  have hs := (Lib.Graphs.s_pos S).le
  have hb0 : 0 < F.βs m := by linarith
  have e1 : F.βs m ^ (-1 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hβ (by norm_num)
  have e2 : F.βs m ^ (-1 - cB) ≤ S.s :=
    Real.rpow_le_rpow_of_exponent_le hβ (by linarith)
  have e3 : C' * F.βs m ^ C' ≤ |C'| * F.βs m ^ |C'| :=
    mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_exponent_le hβ (le_abs_self _))
      (Real.rpow_pos_of_pos hb0 _).le (abs_nonneg _)
  have e4 : Real.exp (-(c' * R') / (1 + Real.log (F.βs m) ^ 2)) ≤
      Real.exp (-(c' * Rlow (Real.log (F.βs m))) / (1 + Real.log (F.βs m) ^ 2)) := by
    rw [Real.exp_le_exp]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have e5 : max (C' * F.βs m ^ C' * Real.exp (-(c' * R') / (1 + Real.log (F.βs m) ^ 2))) 0 ≤
      |C'| * S.s := by
    refine max_le ?_ (mul_nonneg (abs_nonneg _) hs)
    calc C' * F.βs m ^ C' * Real.exp (-(c' * R') / (1 + Real.log (F.βs m) ^ 2))
        ≤ |C'| * F.βs m ^ |C'| *
            Real.exp (-(c' * Rlow (Real.log (F.βs m))) / (1 + Real.log (F.βs m) ^ 2)) :=
          mul_le_mul e3 e4 (Real.exp_pos _).le
            (mul_nonneg (abs_nonneg _) (Real.rpow_pos_of_pos hb0 _).le)
      _ ≤ |C'| * S.s := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hRl (abs_nonneg _)
  have e6 : max (CB * Real.log (F.βs m) ^ k * F.βs m ^ (-1 - cB)) 0 ≤
      |CB| * Real.log (F.βs m) ^ k * S.s := by
    refine max_le ?_ (mul_nonneg (mul_nonneg (abs_nonneg _) hk) hs)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) hk) e2
      (Real.rpow_pos_of_pos hb0 _).le (mul_nonneg (abs_nonneg _) hk)
  have e7 : S.s * CL * (|Cv| * F.βs m ^ (-1 : ℝ)) ≤ S.s * CL * |Cv| :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) e1) (mul_nonneg hs hCL)
  unfold etaL
  nlinarith

theorem PmB_le {cF Col : ℝ} (hcF : 0 < cF) (hCol : 0 ≤ Col) (hL : 0 < Real.log (F.βs m)) :
    Lib.Laplace.PmB S cF Col ≤ cF⁻¹ * (2 * Lib.Misc.L7 S * Lib.Laplace.cnt ((Real.log (F.βs m) ^ D + 1) * K.b) +
      Col * (Real.log (F.βs m) ^ D * Lib.Laplace.cnt (Real.log (F.βs m) ^ D))) := by
  have hRY : (S.RY : ℝ) ≤ Real.log (F.βs m) ^ D := by linarith [S.RY_hi]
  have h1 : Lib.Laplace.cnt (((S.RY + 1) * K.b : ℕ) : ℝ) ≤ Lib.Laplace.cnt ((Real.log (F.βs m) ^ D + 1) * K.b) := by
    refine Lib.Laplace.cnt_mono (by positivity) ?_
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h2 : Lib.Laplace.cnt (S.RY : ℝ) ≤ Lib.Laplace.cnt (Real.log (F.βs m) ^ D) := Lib.Laplace.cnt_mono (by positivity) hRY
  have h3 : 0 ≤ Lib.Misc.L7 S := (Lib.Graphs.L7_pos S hL).le
  have h4 : 0 ≤ Real.log (F.βs m) ^ D := (Real.rpow_pos_of_pos hL _).le
  unfold Lib.Laplace.PmB
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (inv_nonneg.2 hcF.le)
  · exact mul_le_mul_of_nonneg_left h1 (by linarith)
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 h4) hCol

end YMFlow.M1.Byparts
