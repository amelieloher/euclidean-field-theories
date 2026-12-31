module

public import YMFlow.M2.Proofs.BypartsP.SetFar
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Taylor.Taylor01

/-!
# BypartsP, helper: the locality error of `∂S_m` as a function of `β`

For `R ≥ ℓ⁶/4` (`ℓ = log β ≥ 1`): the coefficient of `S_diff_le` is at most
`(2βK₁C₁ + 2/c) e^{-cℓ⁴/8}` (`e^{-cR/2} ≤ e^{-cℓ⁴/8}`, `e^{-cR/ℓ²} ≤ e^{-cℓ⁴/8}`,
`β^{-1-c}/τ ≤ β^{-1/2-c}/c ≤ 1/c`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.BypartsP

open YMFlow
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The bound of the locality error. -/
def DSb (c K₁ C1 β : ℝ) : ℝ :=
  (2 * β * K₁ * C1 + 2 / c) * Real.exp (-(c * Real.log β ^ 4 / 8))

theorem DSb_nonneg {c K₁ C1 β : ℝ} (hc : 0 < c) (hK : 0 ≤ K₁) (hC : 0 ≤ C1) (hβ : 0 ≤ β) :
    0 ≤ DSb c K₁ C1 β := by
  unfold DSb; positivity

theorem S_diff_le' (F : Flow K) (m : ℕ) (hm : F.Def m) {K₁ : ℝ} (hK₁ : 0 ≤ K₁)
    (htail : ∀ (Cj : ℕ → ℝ) (W : LocalTerms N K.c Cj) (R : ℕ),
      ∑' X : Finset (Link ℤ), (if R ≤ dOrigin X then (X.card : ℝ) else 0) * (cNorm (W.a X) X 1).toReal ≤
        K₁ * (ENNReal.ofReal (Cj 1)).toReal * Real.exp (-(K.c / 2 * R)))
    (hL1 : 1 ≤ Real.log (F.βs m)) (R : ℕ) (hR : Real.log (F.βs m) ^ 6 / 4 ≤ R)
    (U V : F.Fine m) (e : Link (Torus (F.side m))) (hUV : ∀ f, ldist e f < R → U f = V f) (Y : Lie N) :
    |fderiv ℝ (Lib.Taylor.mslice (F.S m hm) U e) 0 Y - fderiv ℝ (Lib.Taylor.mslice (F.S m hm) V e) 0 Y| ≤
      DSb K.c K₁ (ENNReal.ofReal (K.Cj 1)).toReal (F.βs m) * ‖Y‖ := by
  refine (S_diff_le F m hm U V e R hUV Y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  set ℓ := Real.log (F.βs m) with hℓ
  set β := F.βs m with hβdef
  set C1 := (ENNReal.ofReal (K.Cj 1)).toReal
  have hc := K.c_pos
  have hβ3 : 3 ≤ β := Lib.Misc.three_le_beta hm
  have hβ0 : 0 < β := by linarith
  have hC1 : 0 ≤ C1 := ENNReal.toReal_nonneg
  have hτ := tau_pos F m hm
  set τ := (F.adm m hm).τ
  have hl4 : ℓ ^ 4 ≤ ℓ ^ 6 := pow_le_pow_right₀ hL1 (by norm_num)
  have hl0 : 0 < ℓ := by linarith
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  set E := Real.exp (-(K.c * ℓ ^ 4 / 8))
  -- the tail
  have h1 : ∑' X : Finset (Link ℤ), (if R ≤ dOrigin X then (X.card : ℝ) else 0) *
      (cNorm ((F.adm m hm).W.a X) X 1).toReal ≤ K₁ * C1 * E := by
    refine (htail K.Cj (F.adm m hm).W R).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine Real.exp_le_exp.2 ?_
    nlinarith
  -- the terms `E_X`
  have hτinv : τ⁻¹ ≤ β ^ (1 / 2 : ℝ) / K.c := by
    have h := (F.adm m hm).tau_bounds.1
    have he : Real.exp (-(Real.log ℓ ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (Real.log ℓ)])
    have hb : 0 ≤ β ^ (1 / 2 : ℝ) := Real.rpow_nonneg hβ0.le _
    have h2 : K.c ≤ τ * β ^ (1 / 2 : ℝ) := by
      calc K.c ≤ τ * β ^ (1 / 2 : ℝ) * Real.exp (-(Real.log ℓ ^ 2)) := h
        _ ≤ τ * β ^ (1 / 2 : ℝ) * 1 := by gcongr
        _ = _ := mul_one _
    rw [le_div_iff₀ hc, inv_mul_eq_div, div_le_iff₀ hτ]
    linarith
  have h2 : β ^ (-1 - K.c) / (Real.exp (K.c * R / ℓ ^ 2) * τ) ≤ E / K.c := by
    have he1 : (Real.exp (K.c * R / ℓ ^ 2))⁻¹ ≤ E := by
      rw [← Real.exp_neg, Real.exp_le_exp, neg_le_neg_iff, le_div_iff₀ (by positivity)]
      have : ℓ ^ 6 = ℓ ^ 4 * ℓ ^ 2 := by ring
      nlinarith [sq_nonneg ℓ, pow_pos hl0 2, pow_pos hl0 4]
    have hb1 : β ^ (-1 - K.c) * β ^ (1 / 2 : ℝ) ≤ 1 := by
      rw [← Real.rpow_add hβ0]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hbp : 0 ≤ β ^ (-1 - K.c) := Real.rpow_nonneg hβ0.le _
    rw [div_eq_mul_inv, mul_inv]
    calc β ^ (-1 - K.c) * ((Real.exp (K.c * R / ℓ ^ 2))⁻¹ * τ⁻¹)
        = (Real.exp (K.c * R / ℓ ^ 2))⁻¹ * (β ^ (-1 - K.c) * τ⁻¹) := by ring
      _ ≤ E * (β ^ (-1 - K.c) * (β ^ (1 / 2 : ℝ) / K.c)) := by
          gcongr
      _ = E * (β ^ (-1 - K.c) * β ^ (1 / 2 : ℝ)) / K.c := by ring
      _ ≤ E * 1 / K.c := by gcongr
      _ = E / K.c := by ring
  unfold DSb
  have hE : 0 ≤ E := (Real.exp_pos _).le
  calc β * (2 * ∑' X : Finset (Link ℤ), (if R ≤ dOrigin X then (X.card : ℝ) else 0) *
          (cNorm ((F.adm m hm).W.a X) X 1).toReal) +
        2 * (β ^ (-1 - K.c) / (Real.exp (K.c * R / ℓ ^ 2) * τ))
      ≤ β * (2 * (K₁ * C1 * E)) + 2 * (E / K.c) := by gcongr
    _ = (2 * β * K₁ * C1 + 2 / K.c) * E := by ring

end YMFlow.M2.Proofs.BypartsP
