module

public import YMFlow.M1.Proofs.Km.Closed
public import Mathlib.Algebra.Order.Field.GeomSum
public import YMFlow.M1.Defs.Fourier
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.LinearAlgebra.Matrix.IsDiag
import YMFlow.Lib.Misc.Misc08
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Misc.Misc30
import YMFlow.Lib.Taylor.Taylor36
import YMFlow.Lib.Torus.Torus06
import YMFlow.Lib.Torus.Torus11

/-!
# The bounds on `Ĝ_m` uniform in `m` (helper of Km)

`Ĝ_m = Σ_{j<m} (T^j (T^*)^j)^ + (T^m G_0 (T^*)^m)^`, the first sum is positive and at most `C Σ b^{-2j}`
(Statement 4.5, `Conj`), the last term is bounded by `Green`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Km

open YMFlow Matrix
open scoped ComplexOrder MatrixOrder

theorem geom_bound {b : ℕ} (hb : 3 ≤ b) (m : ℕ) :
    ∑ j ∈ Finset.range m, (((b : ℝ) ^ j)⁻¹) ^ 2 ≤ 2 := by
  have hb' : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have h1 : ∀ j ∈ Finset.range m, (((b : ℝ) ^ j)⁻¹) ^ 2 ≤ (1 / 9 : ℝ) ^ j := fun j _ => by
    rw [inv_pow, ← pow_mul, mul_comm, pow_mul]
    rw [← inv_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ j
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by nlinarith)
  refine (Finset.sum_le_sum h1).trans ?_
  have := geom_sum_Ico_le_of_lt_one (m := 0) (n := m) (x := (1 / 9 : ℝ)) (by norm_num) (by norm_num)
  rw [← Finset.range_eq_Ico] at this
  have h2 : (1 / 9 : ℝ) ^ 0 / (1 - 1 / 9) = 9 / 8 := by norm_num
  rw [h2] at this
  linarith

theorem smul_one_le_smul_D {r s x : ℝ} (hx : 0 < x) (h : r * x ≤ s) :
    (r : ℂ) • (1 : Matrix Dir Dir ℂ) ≤ (s : ℂ) • (((x : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) := by
  refine Lib.Misc.diag_le_diag (isDiag_one.smul _) ((isDiag_one.smul _).smul _) fun i => ?_
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.real_le_real]
  rw [← div_eq_mul_inv, le_div_iff₀ hx]
  exact h

/-- The bounds on `Ĝ_m` in the box. -/
theorem gbounds_box {b r : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) {c0 C0 : ℝ} (hC0 : 0 < C0)
    (hj : ∀ j : ℕ, Symbols.Conj b r j C0 ∧ Symbols.Green b r j c0 C0) (m : ℕ) {k : Dir → ℝ}
    (hk : k ∈ kbox) (hs : hsq k ≠ 0) :
    (c0 : ℂ) • (((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) ≤ Ghat b r m (realK k) ∧
    Ghat b r m (realK k) ≤ ((33 * C0 : ℝ) : ℂ) • (((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) ∧
    mnorm (Ghat b r m (realK k) - ((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) ≤ 33 * C0 := by
  set A := ∑ j ∈ Finset.range m, conjSymbol b r j (fun _ => 1) k with hA
  set S := conjSymbol b r m (fun u => ((hsq u : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) k with hSdef
  set D : Matrix Dir Dir ℂ := ((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ) with hD
  have hG : Ghat b r m (realK k) = A + S := Lib.Torus.ghat_eq_conj hb r m k
  obtain ⟨hdiag, hS1, hS2, hS3⟩ := (hj m).2 k hs
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun j _ => Lib.Torus.conj_one_nonneg b r j k
  have hAd : A.IsDiag := Lib.Torus.isDiag_sum _ _ fun j _ => by
    rw [Lib.Torus.conjSymbol_diag hb r j _ (fun _ => isDiag_one) k]
    exact Lib.Torus.isDiag_sum _ _ fun z _ => by rw [Matrix.mul_one]; exact Lib.Torus.tjz_isDiag _ _ _ _ _
  have hAn : mnorm A ≤ 2 * C0 := by
    refine (Lib.Misc.mnorm_sum_le _ _ (fun j => C0 * (((b : ℝ) ^ j)⁻¹) ^ 2 * 1) fun j _ => ?_).trans ?_
    · exact (hj j).1.2 (fun _ => 1) 1 (fun _ _ => Lib.Misc.mnorm_one_le) k hk
    · have := geom_bound hb3 m
      calc ∑ j ∈ Finset.range m, C0 * (((b : ℝ) ^ j)⁻¹) ^ 2 * 1
          = C0 * ∑ j ∈ Finset.range m, (((b : ℝ) ^ j)⁻¹) ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ C0 * 2 := mul_le_mul_of_nonneg_left this hC0.le
        _ = 2 * C0 := by ring
  have hAle : A ≤ ((2 * C0 : ℝ) : ℂ) • (1 : Matrix Dir Dir ℂ) := by
    refine Lib.Misc.diag_le_diag hAd (isDiag_one.smul _) fun i => ?_
    have h0 : 0 ≤ A i i := (Matrix.nonneg_iff_posSemidef.1 hA0).diag_nonneg
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [Complex.le_def]
    refine ⟨?_, ?_⟩
    · simp only [Complex.ofReal_re]
      exact (Complex.re_le_norm _).trans ((Lib.Misc.norm_entry_le_mnorm A i i).trans hAn)
    · simp only [Complex.ofReal_im]
      exact (Complex.nonneg_iff.1 h0).2.symm
  have hpos : 0 < hsq k := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _)
    (Ne.symm hs)
  refine ⟨?_, ?_, ?_⟩
  · rw [hG]
    exact hS1.trans (le_add_of_nonneg_left hA0)
  · rw [hG]
    have h16 := smul_one_le_smul_D (r := 2 * C0) (s := 32 * C0) hpos (by nlinarith [Lib.Misc.hsq_le k])
    calc A + S ≤ ((32 * C0 : ℝ) : ℂ) • D + (C0 : ℂ) • D := add_le_add (hAle.trans h16) hS2
      _ = ((33 * C0 : ℝ) : ℂ) • D := by rw [← add_smul]; congr 1; push_cast; ring
  · rw [hG, show A + S - D = A + (S - D) by abel]
    refine (Lib.Misc.mnorm_add _ _).trans ?_
    linarith

/-- The bounds on `Ĝ_m` at every real `k` with `|h(k)|² ≠ 0`. -/
theorem gbounds {N : ℕ} {ε : ℝ} (K : Construction N ε) {c0 C0 : ℝ} (hC0 : 0 < C0)
    (hj : ∀ j : ℕ, Symbols.Conj K.b K.r j C0 ∧ Symbols.Green K.b K.r j c0 C0) (m : ℕ)
    (k : Dir → ℝ) (hs : hsq k ≠ 0) :
    (c0 : ℂ) • (((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) ≤ Ghat K.b K.r m (realK k) ∧
    Ghat K.b K.r m (realK k) ≤ ((33 * C0 : ℝ) : ℂ) • (((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) ∧
    mnorm (Ghat K.b K.r m (realK k) - ((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) ≤ 33 * C0 := by
  obtain ⟨n, hn⟩ := Lib.Misc.exists_reduce k
  have hk' : k = (k - Lib.Misc.shv n) + Lib.Misc.shv n := by simp
  set k' := k - Lib.Misc.shv n
  have hs' : hsq k' = hsq k := by
    have : hsq (k' + Lib.Misc.shv n) = hsq k' := Lib.Taylor.hsq_add_int k' n
    rw [← this, ← hk']
  have h := gbounds_box K.b_odd K.three_le_b hC0 hj m hn (by rw [hs']; exact hs)
  rw [hk', show Lib.Misc.shv n = fun α => 2 * Real.pi * (n α : ℝ) from rfl, Lib.Torus.ghat_shift K.b_odd, Lib.Taylor.hsq_add_int]
  exact h

end YMFlow.M1.Km
