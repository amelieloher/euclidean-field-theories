module

public import YMFlow.M2.Proofs.KmAll.Setup
public import YMFlow.M1.Defs.Fourier
public import YMFlow.M1.Defs.GaussStep
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Misc.Misc12
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Misc.Misc30
import YMFlow.Lib.Resolvent.Resolvent09
import YMFlow.Lib.Series.Series01
import YMFlow.Lib.Torus.Torus06
import YMFlow.Lib.Torus.Torus08

/-!
# KmAll: the rate (iii) `‖K_{m+n} - K_m‖_ν ≤ C b^{-m}`

On the box, `K̂_m - K̂_{m+n} = K̂_{m+n}(C_{m+n} - C_m)K̂_m` (`C K̂ = K̂ C = Π`, `ΠK̂ = K̂Π = K̂`), so
`|K̂_{m+n} - K̂_m| ≤ A₁ b^{-2m}` by the rate of `Ĝ_m`; by Fourier inversion the coefficients of
`K_{m+n} - K_m` are at most `A₁ b^{-2m}`, and at most `2C_s e^{-3ν_s|e-e'|}`; the geometric mean is
`√(2A₁C_s) b^{-m} e^{-3ν|e-e'|}` (`ν_s = 8ν`), and `wnorm_le_of_decay` gives the rate (06:258).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.KmAll

open YMFlow Matrix
open scoped ComplexOrder MatrixOrder ENNReal

/-- `Y - X = X(C_X - C_Y)Y` for two symbols with transverse inverses. -/
theorem sym_diff {X Y Cx Cy : Matrix Dir Dir ℂ} {h : Dir → ℂ} (hXCx : X * Cx = piOf h)
    (hCyY : Cy * Y = piOf h) (hXP : X * piOf h = X) (hPY : piOf h * Y = Y) :
    Y - X = X * (Cx - Cy) * Y := by
  rw [Matrix.mul_sub, Matrix.sub_mul, hXCx, Matrix.mul_assoc X Cy Y, hCyY, hXP, hPY]

namespace Hyp

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} (H : Hyp K)

include H in
theorem tinv_m (m : ℕ) {k : Dir → ℝ} (hk : k ∈ kbox) (hk0 : k ≠ 0) :
    (Kseq K.params m).symbolK k * (Kseq K.params m).transInv k = piK k ∧
      (Kseq K.params m).transInv k * (Kseq K.params m).symbolK k = piK k ∧
      (Kseq K.params m).symbolK k * piK k = (Kseq K.params m).symbolK k ∧
      piK k * (Kseq K.params m).symbolK k = (Kseq K.params m).symbolK k := by
  have hv := Lib.Misc.hvec_ne_zero hk hk0
  obtain ⟨h1, h2, -⟩ := H.sym m k
  obtain ⟨-, a2, a3⟩ := tinv_of_bounds hv H.hc h1 h2
  obtain ⟨b1, b2, -, -⟩ := sym_of_bounds hv H.hc h1 h2
  obtain ⟨c1, c2⟩ := pi_sandwich b1 b2
  exact ⟨a3, a2, c2, c1⟩

/-- `|K̂_{m+n} - K̂_m| ≤ A₁ b^{-2m}` on the box. -/
theorem symbol_rate (m n : ℕ) {k : Dir → ℝ} (hk : k ∈ kbox) :
    mnorm ((Kseq K.params (m + n)).symbolK k - (Kseq K.params m).symbolK k) ≤
      H.A1 * ((K.b : ℝ)⁻¹) ^ (2 * m) := by
  have hβ : (0 : ℝ) ≤ ((K.b : ℝ)⁻¹) ^ (2 * m) := by positivity
  by_cases hk0 : k = 0
  · subst hk0
    rw [symbol_zero_of_maxwell (H.km (m + n)).2.1, symbol_zero_of_maxwell (H.km m).2.1, sub_zero]
    simpa [mnorm] using mul_nonneg H.hA1 hβ
  have hs : hsq k ≠ 0 := (Lib.Misc.hsq_pos_of_ne (Lib.Misc.hvec_ne_zero hk hk0)).ne'
  obtain ⟨x1, -, x3, -⟩ := H.tinv_m (m + n) hk hk0
  obtain ⟨-, y2, -, y4⟩ := H.tinv_m m hk hk0
  have e := sym_diff x1 y2 x3 y4
  have hX := (H.decay8 (m + n)).mnorm_symbol_le (by rw [H.h8ν]; exact H.hνs) k
  have hY := (H.decay8 m).mnorm_symbol_le (by rw [H.h8ν]; exact H.hνs) k
  rw [H.h8ν] at hX hY
  have hC : mnorm ((Kseq K.params (m + n)).transInv k - (Kseq K.params m).transInv k) ≤
      64 * (H.R * ((K.b : ℝ)⁻¹) ^ (2 * m)) := by
    rw [((H.km (m + n)).2.2.2 k hs).1, ((H.km m).2.2.2 k hs).1, ← Matrix.sub_mul, ← Matrix.mul_sub]
    have hg := ghat_rate K.b_odd K.r m n H.hCK.le (H.conj m)
      (fun u hu => ((H.km n).2.2.2 u hu).2.2.2) hs
    have h1 := Lib.Misc.mnorm_mul3_le (piK k) (Ghat K.b K.r (m + n) (realK k) - Ghat K.b K.r m (realK k))
      (piK k)
    have hp := Lib.Misc.mnorm_piK_le k
    have hp0 := Lib.Torus.mnorm_nonneg (piK k)
    have hg0 := Lib.Torus.mnorm_nonneg (Ghat K.b K.r (m + n) (realK k) - Ghat K.b K.r m (realK k))
    have hR' : 0 ≤ H.CS * H.CK * ((K.b : ℝ)⁻¹) ^ (2 * m) := mul_nonneg H.hR hβ
    unfold R
    calc _ ≤ _ := h1
      _ ≤ 16 * 2 * (H.CS * H.CK * ((K.b : ℝ)⁻¹) ^ (2 * m)) * 2 := by gcongr
      _ = _ := by ring
  rw [← Lib.Misc.mnorm_neg, neg_sub, e]
  refine (Lib.Misc.mnorm_mul3_le _ _ _).trans ?_
  have hX0 := Lib.Torus.mnorm_nonneg ((Kseq K.params (m + n)).symbolK k)
  have hC0 := Lib.Torus.mnorm_nonneg ((Kseq K.params (m + n)).transInv k - (Kseq K.params m).transInv k)
  calc _ ≤ 16 * H.Hs * (64 * (H.R * ((K.b : ℝ)⁻¹) ^ (2 * m))) * H.Hs := by
        have h1 : 0 ≤ H.Cs * geoT H.νs := H.hHs
        have h2 := H.hR
        have h3 := Lib.Torus.mnorm_nonneg ((Kseq K.params m).symbolK k)
        unfold Hs; gcongr
    _ = _ := by unfold A1; ring

/-- The coefficients of `K_{m+n} - K_m` are at most `A₁ b^{-2m}`. -/
theorem kern_rate (m n : ℕ) (e e' : Link ℤ) :
    |(Kseq K.params (m + n) - Kseq K.params m) e e'| ≤ H.A1 * ((K.b : ℝ)⁻¹) ^ (2 * m) := by
  have hμ : 0 < 8 * H.ν := by rw [H.h8ν]; exact H.hνs
  refine Lib.Resolvent.kern_le_of_symbol (Lib.Misc.transInv_sub_KmAll (H.strip (m + n)).1.2.1 (H.strip m).1.2.1)
    (fun i i' => ?_) (fun k hk i i' => ?_) e e'
  · refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => abs_sub _ _)
      (((H.decay8 (m + n)).summable_z hμ i i').add ((H.decay8 m).summable_z hμ i i'))
  · rw [(@Lib.Torus.symbolK_sub _ _ ((H.decay8 (m + n)).summable_z hμ) ((H.decay8 m).summable_z hμ))]
    exact (Lib.Misc.norm_entry_le_mnorm _ i i').trans (H.symbol_rate m n hk)

theorem geo_bound (m : ℕ) {x : ℝ} {d : ℝ} (hd : 0 ≤ d) (h1 : |x| ≤ H.A1 * ((K.b : ℝ)⁻¹) ^ (2 * m))
    (h2 : |x| ≤ 2 * H.Cs * Real.exp (-(3 * H.νs * d))) :
    |x| ≤ Real.sqrt (2 * H.A1 * H.Cs) * ((K.b : ℝ)⁻¹) ^ m * Real.exp (-(3 * H.ν * d)) := by
  have hβ : (0 : ℝ) ≤ (K.b : ℝ)⁻¹ := by positivity
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  have hA := H.hA1
  have hC := H.hCs
  have e1 : (Real.sqrt (2 * H.A1 * H.Cs) * ((K.b : ℝ)⁻¹) ^ m * Real.exp (-(3 * H.ν * d))) ^ 2 =
      (2 * H.A1 * H.Cs) * ((K.b : ℝ)⁻¹) ^ (2 * m) * Real.exp (-(6 * H.ν * d)) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm m 2, sq,
      ← Real.exp_add]
    congr 2; ring
  rw [e1, ← sq_abs]
  have hνs : H.νs = 8 * H.ν := H.h8ν.symm
  have hν := H.hν
  calc |x| ^ 2 = |x| * |x| := sq _
    _ ≤ (H.A1 * ((K.b : ℝ)⁻¹) ^ (2 * m)) * (2 * H.Cs * Real.exp (-(3 * H.νs * d))) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = (2 * H.A1 * H.Cs) * ((K.b : ℝ)⁻¹) ^ (2 * m) * Real.exp (-(3 * H.νs * d)) := by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        rw [hνs]; nlinarith

/-- `|K_{m+n} - K_m|(e,e') ≤ √(2A₁C_s) b^{-m} e^{-3ν|e-e'|}`. -/
theorem decay_diff (m n : ℕ) :
    Decay (Kseq K.params (m + n) - Kseq K.params m)
      (Real.sqrt (2 * H.A1 * H.Cs) * ((K.b : ℝ)⁻¹) ^ m) H.ν := fun e e' => by
  refine H.geo_bound m (Nat.cast_nonneg _) (H.kern_rate m n e e') ?_
  have a := (H.strip (m + n)).2 e e'
  have b := (H.strip m).2 e e'
  simp only [Pi.sub_apply]
  calc |Kseq K.params (m + n) e e' - Kseq K.params m e e'|
      ≤ |Kseq K.params (m + n) e e'| + |Kseq K.params m e e'| := abs_sub _ _
    _ ≤ _ := by linarith

theorem wnorm_of_decay {Y : Kern} {B : ℝ} (hY : Decay Y B H.ν) :
    Y.wnorm H.ν ≤ ENNReal.ofReal (B * H.W) := by
  refine (Lib.Series.wnorm_le_of_decay H.hν hY.nonneg hY).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul hY.nonneg, W, ENNReal.ofReal_toReal]
  exact ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top (Lib.Series.sgeo_lt_top H.hν).ne)

/-- **The rate (iii).** -/
theorem kseq_rate (m n : ℕ) :
    (Kseq K.params (m + n) - Kseq K.params m).wnorm H.ν ≤
      ENNReal.ofReal (H.C * ((K.b : ℝ)⁻¹) ^ m) := by
  refine (H.wnorm_of_decay (H.decay_diff m n)).trans (ENNReal.ofReal_le_ofReal ?_)
  have hβ : (0 : ℝ) ≤ ((K.b : ℝ)⁻¹) ^ m := by positivity
  calc Real.sqrt (2 * H.A1 * H.Cs) * ((K.b : ℝ)⁻¹) ^ m * H.W = H.R3 * ((K.b : ℝ)⁻¹) ^ m := by
        unfold R3; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right H.le_C_R3 hβ

end Hyp

end YMFlow.M2.Proofs.KmAll
