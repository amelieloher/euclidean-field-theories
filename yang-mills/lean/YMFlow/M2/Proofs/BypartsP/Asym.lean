module

public import YMFlow.M2.Proofs.BypartsP.Setting
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import YMFlow.Lib.Laplace.Laplace01

/-!
# BypartsP, helper: the conditions on `β` and the final inequality

For `β` large (`ℓ = log β`, `s = β^{-1/2}`, `t = β^{-(n+1)/2}`): the scale conditions of
`bound_setting` (copied from M1 Byparts `Asymp`), and `Q(β) ≤ β^{-(n+1)/2+ε}`: `Q = t Pol(β) + Small(β)`
with `Pol` of slower than polynomial growth and each of the four parts of `Small` at most `t/4`
(a factor `e^{-Bℓ²}` beats every power of `β`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.BypartsP

open Filter Topology

/-- `2ℓ^k < s⁻¹` and `3sℓ^k < r₀` eventually. -/
theorem ev_scale (k : ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀) : ∀ᶠ β : ℝ in atTop,
    2 * Real.log β ^ k < (β ^ (-(1 / 2 : ℝ)))⁻¹ ∧
    3 * (β ^ (-(1 / 2 : ℝ)) * Real.log β ^ k) < r₀ := by
  filter_upwards [Lib.Laplace.ev_s_log k, Lib.Laplace.ev_small (by norm_num : (0 : ℝ) < 1 / 2), Lib.Laplace.ev_small (by positivity :
    0 < r₀ / 3), eventually_gt_atTop 0] with β ⟨h1, hk⟩ h2 h3 hb
  have hs : 0 < β ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hb _
  refine ⟨?_, by linarith⟩
  rw [← one_div, lt_div_iff₀ hs]
  nlinarith

theorem ev_R (R₀ : ℝ) (hR₀ : 0 ≤ R₀) : ∀ᶠ β : ℝ in atTop,
    4 * R₀ + 8 * Real.log β ^ 5 + 10 ≤ Real.log β ^ 6 := by
  filter_upwards [Lib.Laplace.ev_log_ge (4 * R₀ + 20)] with β h
  set ℓ := Real.log β
  have h1 : 1 ≤ ℓ := by linarith
  have h5 : 1 ≤ ℓ ^ 5 := one_le_pow₀ h1
  have : ℓ ^ 6 = ℓ * ℓ ^ 5 := by ring
  nlinarith

/-- A factor `e^{-Bℓ²}` beats every power of `β`. -/
theorem ev_gauss (A δ B M K : ℝ) (hδ : 0 < δ) (hB : 0 < B) : ∀ᶠ β : ℝ in atTop,
    A * β ^ M * Real.exp (-(B * Real.log β ^ 2)) ≤ δ * β ^ (-K) := by
  filter_upwards [Lib.Laplace.ev_log_ge ((|M + K| + 1) / B), Lib.Laplace.ev_log_ge (Real.log (|A| / δ + 1)),
    eventually_gt_atTop 0] with β h1 h2 hb
  set ℓ := Real.log β with hℓ
  rw [Real.rpow_def_of_pos hb, Real.rpow_def_of_pos hb, ← hℓ]
  have hq : 0 < (|M + K| + 1) / B := by positivity
  have hl : 0 < ℓ := lt_of_lt_of_le hq h1
  have h3 : |M + K| + 1 ≤ B * ℓ := by rw [div_le_iff₀ hB] at h1; linarith
  have hx : ℓ ≤ B * ℓ ^ 2 - (M + K) * ℓ := by
    have : (|M + K| + 1) * ℓ ≤ B * ℓ * ℓ := mul_le_mul_of_nonneg_right h3 hl.le
    have : (M + K) * ℓ ≤ |M + K| * ℓ := mul_le_mul_of_nonneg_right (le_abs_self _) hl.le
    nlinarith
  have he : |A| / δ ≤ Real.exp (B * ℓ ^ 2 - (M + K) * ℓ) := by
    have h4 : |A| / δ + 1 ≤ Real.exp ℓ := by
      rw [← Real.log_le_iff_le_exp (by positivity)]; exact h2
    have := Real.exp_le_exp.2 hx
    linarith
  have hA : |A| ≤ δ * Real.exp (B * ℓ ^ 2 - (M + K) * ℓ) := by
    rw [div_le_iff₀ hδ] at he; linarith
  calc A * Real.exp (ℓ * M) * Real.exp (-(B * ℓ ^ 2))
      ≤ |A| * Real.exp (ℓ * M + -(B * ℓ ^ 2)) := by
        rw [mul_assoc, ← Real.exp_add]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
    _ ≤ δ * Real.exp (B * ℓ ^ 2 - (M + K) * ℓ) * Real.exp (ℓ * M + -(B * ℓ ^ 2)) :=
        mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le
    _ = δ * Real.exp (ℓ * -K) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- The Jensen factor: `(e^{ℓ^D - ℓ^{D+1}})^{1/p} ≤ e^{-ℓ²/(2p)}` for `ℓ ≥ 2`, `D ≥ 1`. -/
theorem jensen_le {ℓ D p : ℝ} (hl : 2 ≤ ℓ) (hD : 1 ≤ D) (hp : 0 < p) :
    Real.exp (ℓ ^ D - ℓ ^ (D + 1)) ^ (1 / p) ≤ Real.exp (-(1 / (2 * p) * ℓ ^ 2)) := by
  rw [← Real.exp_mul, Real.exp_le_exp]
  have hl0 : 0 < ℓ := by linarith
  have h1 : ℓ ^ (D + 1) = ℓ ^ D * ℓ := Real.rpow_add_one hl0.ne' D
  have h2 : ℓ ≤ ℓ ^ D := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ ℓ) hD
  have h3 : ℓ ^ 2 / 2 ≤ ℓ ^ (D + 1) - ℓ ^ D := by rw [h1]; nlinarith
  have h4 : (ℓ ^ D - ℓ ^ (D + 1)) * (1 / p) ≤ -(ℓ ^ 2 / 2) * (1 / p) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  calc (ℓ ^ D - ℓ ^ (D + 1)) * (1 / p) ≤ -(ℓ ^ 2 / 2) * (1 / p) := h4
    _ = -(1 / (2 * p) * ℓ ^ 2) := by field_simp

theorem subPow_Pmb (cM Col : ℝ) (b : ℕ) (D : ℝ) (n : ℕ) (CY MR : ℝ) :
    Lib.Laplace.SubPow fun β => Pmb cM Col b D n CY MR β + 1 := by
  have hD := Lib.Laplace.SubPow.logpow D
  have h7 := Lib.Laplace.SubPow.logpow (2 * D + 7)
  have h1 : Lib.Laplace.SubPow fun β => PmBb cM Col b D β :=
    ((Lib.Laplace.SubPow.const cM⁻¹).mul (((Lib.Laplace.SubPow.const 2).mul h7).mul
      (Lib.Laplace.subPow_cnt ((hD.add (Lib.Laplace.SubPow.const 1)).mul (Lib.Laplace.SubPow.const (b : ℝ)))) |>.add
      ((Lib.Laplace.SubPow.const Col).mul (hD.mul (Lib.Laplace.subPow_cnt hD))))).congr fun x => by unfold PmBb; ring
  exact ((h1.add ((Lib.Laplace.SubPow.const (n : ℝ)).mul ((Lib.Laplace.SubPow.const CY).mul
    (((Lib.Laplace.SubPow.const 1).add ((Lib.Laplace.SubPow.const 2).mul h7)).pow (n + 2))))).add (Lib.Laplace.SubPow.const MR)).add
    (Lib.Laplace.SubPow.const 1) |>.congr fun x => by unfold Pmb; ring

/-- **The final inequality** `Q(β) ≤ β^{-(n+1)/2+ε}` for `β` large. -/
theorem ev_Qb {GS GT cF Cχ Kψ K₁ C1 cK CO CT D cM Col CY MR CJ p ε₁ : ℝ} (n : ℕ) (b : ℕ)
    (hGS : 0 ≤ GS) (hGT : 0 ≤ GT) (hcF : 0 < cF) (hCχ : 0 ≤ Cχ) (hKψ : 0 ≤ Kψ) (hK₁ : 0 ≤ K₁)
    (hC1 : 0 ≤ C1) (hcK : 0 < cK) (hD : 1 ≤ D) (hcM : 0 < cM)
    (hCol : 0 ≤ Col) (hCY : 0 ≤ CY) (hMR : 0 ≤ MR) (hp : 1 ≤ p) (hε₁ : 0 < ε₁) :
    ∀ᶠ β : ℝ in atTop, Qb GS GT cF Cχ Kψ
        (Real.exp (Real.log β ^ D - Real.log β ^ (D + 1)) ^ (1 / p))
        (etab Kψ K₁ C1 cK CO CT D n β)
        ((|CJ| * Real.exp (Real.log β ^ D - Real.log β ^ (D + 1))) ^ (1 / p))
        (Pmb cM Col b D n CY MR β) β ≤ β ^ (-((n : ℝ) + 1) / 2 + ε₁) := by
  have hp0 : 0 < p := by linarith
  set K := ((n : ℝ) + 1) / 2
  have hPol : Lib.Laplace.SubPow fun β => GS * Kψ * CO + GS * CT * (1 + 2 * Real.log β ^ (2 * D + 7)) ^ (n + 2) + 1 :=
    (((Lib.Laplace.SubPow.const _).add ((Lib.Laplace.SubPow.const _).mul (((Lib.Laplace.SubPow.const 1).add ((Lib.Laplace.SubPow.const 2).mul
      (Lib.Laplace.SubPow.logpow (2 * D + 7)))).pow (n + 2)))).add (Lib.Laplace.SubPow.const 1))
  filter_upwards [ev_gauss (GS * Cχ) (1 / 4) (1 / (2 * p)) 0 K (by norm_num) (by positivity),
    ev_gauss (GS * Kψ * (2 * K₁ * C1 + 2 / cK)) (1 / 4) (cK / 8) 1 K (by norm_num) (by positivity),
    ev_gauss (GS * Kψ * |CJ| ^ (1 / p)) (1 / 4) (1 / (2 * p)) 0 K (by norm_num) (by positivity),
    ev_gauss GT (1 / 4) (cF / 2) 1 K (by norm_num) (by positivity),
    subPow_Pmb cM Col b D n CY MR 1 one_pos, hPol ε₁ hε₁, Lib.Laplace.ev_log_ge 2, eventually_ge_atTop 1]
    with β a1 a2 a3 a4 hPm hP hl hβ
  set ℓ := Real.log β with hℓ
  have hb : 0 < β := by linarith
  have hl1 : 1 ≤ ℓ := by linarith
  set s := β ^ (-(1 / 2 : ℝ)) with hs
  set t := β ^ (-K) with ht
  have hs0 : 0 < s := Real.rpow_pos_of_pos hb _
  have hs1 : s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hβ (by norm_num)
  have ht0 : 0 < t := Real.rpow_pos_of_pos hb _
  have hst1 : s * β ^ (-((n : ℝ) / 2)) = t := by
    rw [hs, ht, ← Real.rpow_add hb]; congr 1; ring
  have hst2 : s ^ (n + 1) = t := by
    rw [hs, ht, ← Real.rpow_natCast, ← Real.rpow_mul hb.le]; congr 1; push_cast; ring
  have htarget : β ^ (-((n : ℝ) + 1) / 2 + ε₁) = t * β ^ ε₁ := by
    rw [ht, ← Real.rpow_add hb]; congr 1; ring
  rw [Real.rpow_zero, mul_one] at a1 a3
  rw [Real.rpow_one] at a2 a4
  have hl2 : ℓ ^ 2 ≤ ℓ ^ 4 := pow_le_pow_right₀ hl1 (by norm_num)
  have hl5 : ℓ ^ 2 ≤ ℓ ^ 5 := pow_le_pow_right₀ hl1 (by norm_num)
  -- the Jensen factors
  set E := Real.exp (ℓ ^ D - ℓ ^ (D + 1))
  have hxA : E ^ (1 / p) ≤ Real.exp (-(1 / (2 * p) * ℓ ^ 2)) := jensen_le hl hD hp0
  have hxB : (|CJ| * E) ^ (1 / p) ≤ |CJ| ^ (1 / p) * Real.exp (-(1 / (2 * p) * ℓ ^ 2)) := by
    rw [Real.mul_rpow (abs_nonneg _) (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left hxA (Real.rpow_nonneg (abs_nonneg _) _)
  have hxA0 : 0 ≤ E ^ (1 / p) := Real.rpow_nonneg (Real.exp_pos _).le _
  have hxB0 : 0 ≤ (|CJ| * E) ^ (1 / p) := Real.rpow_nonneg (by positivity) _
  -- the four small parts
  have b1 : GS * Cχ * E ^ (1 / p) ≤ 1 / 4 * t :=
    (mul_le_mul_of_nonneg_left hxA (by positivity)).trans a1
  have hDS : DSb cK K₁ C1 β ≤ (2 * K₁ * C1 + 2 / cK) * β * Real.exp (-(cK / 8 * ℓ ^ 2)) := by
    unfold DSb
    have h1 : Real.exp (-(cK * ℓ ^ 4 / 8)) ≤ Real.exp (-(cK / 8 * ℓ ^ 2)) := by
      have := mul_le_mul_of_nonneg_left hl2 hcK.le
      exact Real.exp_le_exp.2 (by linarith)
    have h2 : 2 * β * K₁ * C1 + 2 / cK ≤ (2 * K₁ * C1 + 2 / cK) * β := by
      have : 2 / cK ≤ 2 / cK * β := le_mul_of_one_le_right (by positivity) hβ
      nlinarith
    exact mul_le_mul h2 h1 (Real.exp_pos _).le (by positivity)
  have hDS0 : 0 ≤ DSb cK K₁ C1 β := DSb_nonneg hcK hK₁ hC1 hb.le
  have b2 : GS * (s * Kψ * DSb cK K₁ C1 β) ≤ 1 / 4 * t := by
    have h1 : GS * (s * Kψ * DSb cK K₁ C1 β) ≤ GS * (1 * Kψ * DSb cK K₁ C1 β) := by gcongr
    have h2 : GS * (1 * Kψ * DSb cK K₁ C1 β) ≤
        GS * (1 * Kψ * ((2 * K₁ * C1 + 2 / cK) * β * Real.exp (-(cK / 8 * ℓ ^ 2)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDS (by positivity)) hGS
    have h3 : GS * (1 * Kψ * ((2 * K₁ * C1 + 2 / cK) * β * Real.exp (-(cK / 8 * ℓ ^ 2)))) =
        GS * Kψ * (2 * K₁ * C1 + 2 / cK) * β * Real.exp (-(cK / 8 * ℓ ^ 2)) := by ring
    linarith
  have b3 : GS * (s * Kψ * (|CJ| * E) ^ (1 / p)) ≤ 1 / 4 * t := by
    have h1 : GS * (s * Kψ * (|CJ| * E) ^ (1 / p)) ≤ GS * (1 * Kψ * (|CJ| * E) ^ (1 / p)) := by gcongr
    have h2 : GS * (1 * Kψ * (|CJ| * E) ^ (1 / p)) ≤
        GS * (1 * Kψ * (|CJ| ^ (1 / p) * Real.exp (-(1 / (2 * p) * ℓ ^ 2)))) := by gcongr
    have h3 : GS * (1 * Kψ * (|CJ| ^ (1 / p) * Real.exp (-(1 / (2 * p) * ℓ ^ 2)))) =
        GS * Kψ * |CJ| ^ (1 / p) * Real.exp (-(1 / (2 * p) * ℓ ^ 2)) := by ring
    linarith
  have hPm' : Pmb cM Col b D n CY MR β + 1 ≤ β := by
    have := (le_abs_self _).trans hPm
    rwa [Real.rpow_one] at this
  have hPm0 : 0 ≤ Pmb cM Col b D n CY MR β := Pmb_nonneg hcM hCol b n hCY hMR (by linarith) D
  have b4 : GT * (Real.exp (-(cF / 2 * ℓ ^ 5)) * (Pmb cM Col b D n CY MR β + 1)) ≤ 1 / 4 * t := by
    have h1 : Real.exp (-(cF / 2 * ℓ ^ 5)) ≤ Real.exp (-(cF / 2 * ℓ ^ 2)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hl5 (by positivity)))
    have h2 : GT * (Real.exp (-(cF / 2 * ℓ ^ 5)) * (Pmb cM Col b D n CY MR β + 1)) ≤
        GT * (Real.exp (-(cF / 2 * ℓ ^ 2)) * β) := by gcongr
    have h3 : GT * (Real.exp (-(cF / 2 * ℓ ^ 2)) * β) = GT * β * Real.exp (-(cF / 2 * ℓ ^ 2)) := by ring
    linarith
  have hP' : GS * Kψ * CO + GS * CT * (1 + 2 * ℓ ^ (2 * D + 7)) ^ (n + 2) + 1 ≤ β ^ ε₁ :=
    (le_abs_self _).trans hP
  rw [htarget]
  unfold Qb etab
  rw [← hs]
  have he1 : GS * (s * Kψ * (CO * β ^ (-((n : ℝ) / 2)))) = t * (GS * Kψ * CO) := by
    rw [← hst1]; ring
  have he2 : GS * (CT * s ^ (n + 1) * (1 + 2 * ℓ ^ (2 * D + 7)) ^ (n + 2)) =
      t * (GS * CT * (1 + 2 * ℓ ^ (2 * D + 7)) ^ (n + 2)) := by
    rw [hst2]; ring
  have hsplit : GS * (Cχ * E ^ (1 / p) + (s * Kψ * DSb cK K₁ C1 β +
        s * Kψ * (CO * β ^ (-((n : ℝ) / 2))) + CT * s ^ (n + 1) * (1 + 2 * ℓ ^ (2 * D + 7)) ^ (n + 2)) +
        s * Kψ * (|CJ| * E) ^ (1 / p)) +
      GT * (Real.exp (-(cF / 2 * ℓ ^ 5)) * (Pmb cM Col b D n CY MR β + 1)) =
      GS * Cχ * E ^ (1 / p) + GS * (s * Kψ * DSb cK K₁ C1 β) + GS * (s * Kψ * (|CJ| * E) ^ (1 / p)) +
        GT * (Real.exp (-(cF / 2 * ℓ ^ 5)) * (Pmb cM Col b D n CY MR β + 1)) +
        GS * (s * Kψ * (CO * β ^ (-((n : ℝ) / 2)))) +
        GS * (CT * s ^ (n + 1) * (1 + 2 * ℓ ^ (2 * D + 7)) ^ (n + 2)) := by ring
  rw [hsplit, he1, he2]
  have := mul_le_mul_of_nonneg_left hP' ht0.le
  linarith

end YMFlow.M2.Proofs.BypartsP
