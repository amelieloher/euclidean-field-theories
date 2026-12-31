module

public import YMFlow.M1.Proofs.Fluctuation.Cub2
import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Misc.Misc21
import YMFlow.Lib.Misc.Misc30
import YMFlow.Lib.Torus.Torus06
import YMFlow.Lib.Torus.Torus13

/-!
# `|K̂' - K̂₀| ≤ C|k|³` on `[-π,π]⁴ \ {0}` (helper of Fluctuation)

`K̂' - K̂₀ = K̂'(|h|⁻²Π - Π(1+S)Π)K̂₀` with `K̂' = O(|k|²)`, `K̂₀ = O(|k|²)` and
`|h|⁻²Π - Π(1+S)Π = -Π - Π(S-G)Π - Π(G-|h|⁻²)Π = O(|k|⁻¹)`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow Matrix
open scoped ComplexOrder MatrixOrder

theorem mnorm_sandwich (P M : Matrix Dir Dir ℂ) (hP : mnorm P ≤ 1) :
    mnorm (P * M * P) ≤ 16 * mnorm M := by
  have := Lib.Torus.mnorm_nonneg M
  have := Lib.Torus.mnorm_nonneg P
  calc _ ≤ 4 * mnorm (P * M) * mnorm P := Lib.Misc.mnorm_mul _ _
    _ ≤ 4 * (4 * mnorm P * mnorm M) * mnorm P := by gcongr; exact Lib.Misc.mnorm_mul _ _
    _ ≤ 4 * (4 * 1 * mnorm M) * 1 := by gcongr
    _ = 16 * mnorm M := by ring

theorem mnorm_K0 {k : Dir → ℝ} (hh : hvec k ≠ 0) : mnorm (symbolK0 k) ≤ hsq k := by
  rw [Lib.Torus.symbolK0_eq hh]
  refine (Lib.Misc.mnorm_smul_Fluctuation _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Lib.Misc.hsq_pos_of_ne hh)]
  exact mul_le_of_le_one_right (Lib.Misc.hsq_pos_of_ne hh).le (mnorm_piOf _)

theorem decomp_X0 (P S G : Matrix Dir Dir ℂ) (a : ℂ) (hPP : P * P = P) :
    a • P - P * (1 + S) * P = -P - P * (S - G) * P - P * (G - a • 1) * P := by
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul, hPP]
  abel

theorem ident_Y {Y X P K0 : Matrix Dir Dir ℂ} {a : ℂ} (ha : a ≠ 0) (hY : Y.IsHermitian)
    (hX : X.IsHermitian) (hXY : X * Y = P) (hP : P.IsHermitian) (hYP : Y * P = Y)
    (hPP : P * P = P) (hK0 : K0 = a • P) :
    Y - K0 = Y * (a⁻¹ • P - X) * K0 := by
  have hYX : Y * X = P := by
    have := congrArg conjTranspose hXY
    rwa [conjTranspose_mul, hY.eq, hX.eq, hP.eq] at this
  rw [mul_sub, sub_mul, hYX, hK0]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hYP, hPP]
  rw [mul_inv_cancel₀ ha, one_smul]

namespace Setup

variable {p : BlockParams} {K : Kern} (D : Setup p K) (G : Lib.Misc.KData K)

include D G in
theorem cubic_in (H : SymbHyp p K) (hA : Symbols.Alias p.b p.r 1) {η ν : ℝ} (hη : 0 < η)
    (hν : 0 < ν) (hK : InClass η ν K) (hL : _root_.YMFlow.Legendre.Stmt) {cG CG : ℝ}
    (hcG : 0 < cG) (hCG : 0 < CG) (hG : Symbols.Green p.b p.r 1 cG CG)
    (hcub : ∀ q, mnorm (K.symbolK q - symbolK0 q) ≤ η⁻¹ * kEuc q ^ 3)
    {k : Dir → ℝ} (hk : k ∈ kbox) (hk0 : k ≠ 0) :
    mnorm ((K.prime p).symbolK k - symbolK0 k) ≤
      16 * ((η⁻¹ + 1) / cG) * (2 * Real.pi * (1 + 16 * CG) +
        256 * (2 ^ (4 * p.r) * p.b) ^ 2 * (η⁻¹ ^ 2 * Real.pi ^ 4) * (2 * p.b)) * kEuc k ^ 3 := by
  have hh := Lib.Misc.hvec_ne_zero hk hk0
  have hp := Lib.Misc.hsq_pos_of_ne hh
  have he := Lib.Misc.kEuc_pos hk0
  have hpi := Real.pi_pos
  have hc : (hsq k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hp.ne'
  set Y := (K.prime p).symbolK k
  set S := conjSymbol p.b p.r 1 K.transInv k
  have hSH : S.IsHermitian := conjSymbol_herm _ _ _ _ fun z hz => by
    rw [pow_one] at hz
    obtain ⟨-, -, -, -, h5, -⟩ := (hL η hη K (Lib.Misc.legHyp hη hν hK)).1 _
      (fineMom_mem H.odd hk hz) (fineMom_ne H.odd hk hk0 z)
    exact (Matrix.nonneg_iff_posSemidef.1 h5).isHermitian
  have hPH : (piK k).IsHermitian := Lib.Misc.piOf_herm _
  have hPP : piK k * piK k = piK k := Lib.Misc.piOf_idem _
  have hXH : (piK k * (1 + S) * piK k).IsHermitian := by
    have := isHermitian_mul_mul_conjTranspose (piK k) (isHermitian_one.add hSH)
    rwa [hPH.eq] at this
  have hYH := D.prime_herm G H k
  have hid := ident_Y hc hYH hXH (D.prime_X0 G H hk hk0) hPH
    (Lib.Misc.Y_mul_pi (D.prime_hvec G H k)) hPP (Lib.Torus.symbolK0_eq hh)
  rw [hid, decomp_X0 (piK k) S (Gsym p.b p.r k) ((hsq k : ℂ)⁻¹) hPP]
  -- the bounds of the three factors
  have hb := fun x => D.symb_prime_bounds G H hη hν hK hL hcG hCG hG hk hk0 x
  have hQ : 0 < (η⁻¹ + 1) / cG := by positivity
  have hYq : ∀ x, 0 ≤ Lib.Torus.qf Y x := fun x => by
    have h2 := (hb x).2
    have := mul_nonneg hp.le (Lib.Torus.nsq_nonneg (piK k *ᵥ x))
    by_contra hneg; push Not at hneg
    have : (16 + η⁻¹ * CG) * Lib.Torus.qf Y x < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
    linarith
  have mY : mnorm Y ≤ (η⁻¹ + 1) / cG * hsq k := by
    refine mnorm_psd (Lib.Torus.psd_of_qf hYH hYq) (by positivity) fun x => ?_
    have h1 := (hb x).1
    have h2 := Lib.Torus.nsq_piOf_le (hvec k) x
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h1
    have h3 : hsq k * Lib.Torus.nsq (piK k *ᵥ x) ≤ hsq k * Lib.Torus.nsq x := mul_le_mul_of_nonneg_left h2 hp.le
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hcG]
    nlinarith [mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ η⁻¹ + 1)]
  have mK := mnorm_K0 hh
  have mS := PSGP_bound H.odd H.proj hA hη hν hK hL hk hk0 hcub
  have mG : mnorm (piK k * (Gsym p.b p.r k - ((hsq k : ℂ)⁻¹) • 1) * piK k) ≤ 16 * CG :=
    (mnorm_sandwich _ _ (mnorm_piOf _)).trans
      (by have := (hG k hp.ne').2.2.2; gcongr; exact this)
  set P0 := 256 * (2 ^ (4 * p.r) * (p.b : ℝ)) ^ 2 * (η⁻¹ ^ 2 * Real.pi ^ 4) * (2 * p.b)
  have hP0 : 0 ≤ P0 := by positivity
  have mM : mnorm (-piK k - piK k * (S - Gsym p.b p.r k) * piK k -
      piK k * (Gsym p.b p.r k - ((hsq k : ℂ)⁻¹) • 1) * piK k) ≤ 1 + P0 * (kEuc k)⁻¹ + 16 * CG := by
    refine (Lib.Misc.mnorm_sub _ _).trans (add_le_add ((Lib.Misc.mnorm_sub _ _).trans (add_le_add ?_ mS)) mG)
    rw [Lib.Misc.mnorm_neg]; exact mnorm_piOf _
  have hk2 := Lib.Misc.hsq_le_kEuc k
  have hk3 := Lib.Misc.kEuc_le hk
  set M := -piK k - piK k * (S - Gsym p.b p.r k) * piK k -
    piK k * (Gsym p.b p.r k - ((hsq k : ℂ)⁻¹) • 1) * piK k
  have hR : 0 ≤ 1 + P0 * (kEuc k)⁻¹ + 16 * CG := by positivity
  have mY2 : mnorm Y ≤ (η⁻¹ + 1) / cG * kEuc k ^ 2 :=
    mY.trans (mul_le_mul_of_nonneg_left hk2 hQ.le)
  have mYM : mnorm (Y * M) ≤ 4 * ((η⁻¹ + 1) / cG * kEuc k ^ 2) * (1 + P0 * (kEuc k)⁻¹ + 16 * CG) :=
    (Lib.Misc.mnorm_mul _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left mY2 (by norm_num)) mM
      (Lib.Torus.mnorm_nonneg _) (by positivity))
  have mK2 : mnorm (symbolK0 k) ≤ kEuc k ^ 2 := mK.trans hk2
  calc _ ≤ 4 * mnorm (Y * M) * mnorm (symbolK0 k) := Lib.Misc.mnorm_mul _ _
    _ ≤ 4 * (4 * ((η⁻¹ + 1) / cG * kEuc k ^ 2) * (1 + P0 * (kEuc k)⁻¹ + 16 * CG)) *
        kEuc k ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left mYM (by norm_num)) mK2 (Lib.Torus.mnorm_nonneg _)
          (by positivity)
    _ = 16 * ((η⁻¹ + 1) / cG) * ((1 + 16 * CG) * kEuc k + P0) * kEuc k ^ 3 := by
        field_simp; ring
    _ ≤ 16 * ((η⁻¹ + 1) / cG) * (2 * Real.pi * (1 + 16 * CG) + P0) * kEuc k ^ 3 := by
        have h1 : (1 + 16 * CG) * kEuc k + P0 ≤ 2 * Real.pi * (1 + 16 * CG) + P0 := by
          nlinarith [mul_le_mul_of_nonneg_left hk3 (by positivity : (0 : ℝ) ≤ 1 + 16 * CG)]
        have h2 : 0 ≤ 16 * ((η⁻¹ + 1) / cG) := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h2)
          (pow_nonneg he.le 3)

end Setup

end YMFlow.M1.Fluctuation
