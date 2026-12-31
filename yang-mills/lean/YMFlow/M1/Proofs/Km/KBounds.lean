module
public import YMFlow.M1.Defs.Fourier
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import YMFlow.M1.Defs.Aliases
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Misc.Misc08
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Misc.Misc30
public import YMFlow.Lib.Torus.Torus06
import YMFlow.Lib.Torus.Torus13

/-!
# From bounds on `C = Π Ĝ Π` to bounds on `K̂` (helper of Km)

`K̂`, `C` positive, `K̂ C = C K̂ = Π`: `C ≤ λ` gives `K̂ ≥ λ⁻¹ Π` and `C ≥ μ` on the complement
of `h` gives `K̂ ≤ μ⁻¹ Π`. Entries of a positive matrix.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Km

open YMFlow Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

theorem qf_C_Kh {Kh C : Matrix Dir Dir ℂ} {h : Dir → ℂ} (hKH : Kh.IsHermitian) (hKh : Kh *ᵥ h = 0)
    (hKC : Kh * C = piOf h) (x : Dir → ℂ) : Lib.Torus.qf C (Kh *ᵥ x) = Lib.Torus.qf Kh x := by
  rw [Lib.Torus.qf_congr, hKH.eq, hKC, Lib.Misc.pi_mul_Y hKH hKh]

/-- `C ≤ λ` gives `|Πx|² ≤ λ x*K̂x`. -/
theorem kh_lower {Kh C : Matrix Dir Dir ℂ} {h : Dir → ℂ} {lam : ℝ} (hKH : Kh.IsHermitian)
    (hC : C.PosSemidef) (hKh : Kh *ᵥ h = 0) (hKC : Kh * C = piOf h) (hCK : C * Kh = piOf h)
    (hCl : ∀ y, Lib.Torus.qf C y ≤ lam * Lib.Torus.nsq y) (x : Dir → ℂ) : Lib.Torus.nsq (piOf h *ᵥ x) ≤ lam * Lib.Torus.qf Kh x := by
  have h1 := Lib.Torus.nsq_mulVec_le hC hCl (Kh *ᵥ x)
  rw [mulVec_mulVec, hCK, qf_C_Kh hKH hKh hKC] at h1
  exact h1

/-- `C ≥ μ` on the complement of `h` gives `x*K̂x ≤ μ⁻¹|Πx|²`. -/
theorem kh_upper {Kh C : Matrix Dir Dir ℂ} {h : Dir → ℂ} {mu : ℝ} (hmu : 0 < mu)
    (hKP : Kh.PosSemidef) (hKh : Kh *ᵥ h = 0) (hKC : Kh * C = piOf h)
    (hCl : ∀ v, piOf h *ᵥ v = v → mu * Lib.Torus.nsq v ≤ Lib.Torus.qf C v) (x : Dir → ℂ) :
    Lib.Torus.qf Kh x ≤ mu⁻¹ * Lib.Torus.nsq (piOf h *ᵥ x) := by
  have hKH := hKP.1
  have hPK := Lib.Misc.pi_mul_Y hKH hKh
  have hKP' := Lib.Misc.Y_mul_pi hKh
  set w := piOf h *ᵥ x with hw
  have hqw : Lib.Torus.qf Kh x = Lib.Torus.qf Kh w := by
    rw [hw, Lib.Torus.qf_congr, Lib.Misc.piOf_herm, Matrix.mul_assoc, hKP', hPK]
  set v := Kh *ᵥ w with hv
  have hPv : piOf h *ᵥ v = v := by rw [hv, mulVec_mulVec, hPK]
  have h1 := hCl v hPv
  rw [hv, qf_C_Kh hKH hKh hKC] at h1
  have hq : 0 ≤ Lib.Torus.qf Kh w := (Complex.nonneg_iff.1 (hKP.dotProduct_mulVec_nonneg w)).1
  have hcs := Lib.Torus.re_dot_sq_le w v
  have hqe : (star w ⬝ᵥ v).re = Lib.Torus.qf Kh w := rfl
  rw [hqe] at hcs
  rw [hqw]
  have hw0 := Lib.Torus.nsq_nonneg w
  have hv0 := Lib.Torus.nsq_nonneg v
  rw [le_inv_mul_iff₀ hmu]
  by_cases hq0 : Lib.Torus.qf Kh w = 0
  · rw [hq0, mul_zero]; exact hw0
  · have hqp : 0 < Lib.Torus.qf Kh w := lt_of_le_of_ne hq (Ne.symm hq0)
    nlinarith [mul_le_mul_of_nonneg_left h1 hw0]

/-- The entries of a positive matrix with `x*Mx ≤ λ|x|²` are at most `λ`. -/
theorem mnorm_psd_le {M : Matrix Dir Dir ℂ} (hM : M.PosSemidef) {lam : ℝ}
    (hl : ∀ y, Lib.Torus.qf M y ≤ lam * Lib.Torus.nsq y) : mnorm M ≤ lam := by
  have hd : ∀ i, (star (Pi.single i (1 : ℂ) : Dir → ℂ) ⬝ᵥ (M *ᵥ Pi.single i 1)).re ≤ lam := fun i => by
    have := hl (Pi.single i 1)
    rw [Lib.Torus.nsq_single, mul_one] at this
    exact this
  have hlam : 0 ≤ lam := by
    have h0 := (Complex.nonneg_iff.1 (hM.dotProduct_mulVec_nonneg (Pi.single (0 : Dir) 1))).1
    exact h0.trans (hd 0)
  refine Lib.Misc.mnorm_le hlam fun i j => ?_
  have h := Lib.Misc.psd_cs hM (Pi.single i 1) (Pi.single j 1)
  have e : star (Pi.single i (1 : ℂ) : Dir → ℂ) ⬝ᵥ (M *ᵥ Pi.single j 1) = M i j := by
    simp
  rw [e] at h
  have h2 := mul_le_mul (hd i) (hd j) (by
    exact (Complex.nonneg_iff.1 (hM.dotProduct_mulVec_nonneg (Pi.single j 1))).1) hlam
  have : ‖M i j‖ ^ 2 ≤ lam ^ 2 := by nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hlam two_ne_zero).1 this

theorem piK_idem' (k : Dir → ℝ) : piK k * piK k = piK k := Lib.Misc.piOf_idem _

theorem qf_cD (c x : ℝ) (w : Dir → ℂ) :
    Lib.Torus.qf ((c : ℂ) • (((x : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ))) w = c * x⁻¹ * Lib.Torus.nsq w := by
  rw [← Complex.ofReal_inv, Lib.Torus.qf_smul, Lib.Torus.qf_smul, Lib.Torus.qf_one]; ring

theorem le_of_qf {A B : Matrix Dir Dir ℂ} (hH : (B - A).IsHermitian) (h : ∀ x, Lib.Torus.qf A x ≤ Lib.Torus.qf B x) :
    A ≤ B := by
  rw [Matrix.le_iff]
  refine Lib.Torus.psd_of_qf hH fun x => ?_
  rw [Lib.Torus.qf_sub]; linarith [h x]

/-- The bounds on `K̂` at one momentum, from those on `Ĝ`. -/
theorem kbounds_at {Kh C G : Matrix Dir Dir ℂ} {k : Dir → ℝ} (hv : hvec k ≠ 0)
    (hKP : Kh.PosSemidef) (hKh : Kh *ᵥ hvec k = 0) (hKC : Kh * C = piK k) (hCK : C * Kh = piK k)
    (hC : C.PosSemidef) (hCe : C = piK k * G * piK k) {c Cc : ℝ} (hc : 0 < c) (hCc : 0 < Cc)
    (hG1 : (c : ℂ) • (((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) ≤ G)
    (hG2 : G ≤ (Cc : ℂ) • (((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)))
    (hGn : mnorm (G - ((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) ≤ Cc) :
    (((1 / Cc : ℝ) : ℂ) • symbolK0 k ≤ Kh) ∧ (Kh ≤ ((1 / c : ℝ) : ℂ) • symbolK0 k) ∧
      mnorm (Kh - symbolK0 k) ≤ (256 * Cc / c) * kEuc k ^ 4 ∧ mnorm Kh ≤ hsq k / c := by
  have hs : 0 < hsq k := Lib.Misc.hsq_pos_of_ne hv
  have hKH := hKP.1
  have hqC : ∀ y, Lib.Torus.qf C y = Lib.Torus.qf G (piOf (hvec k) *ᵥ y) := fun y => by
    rw [hCe, Lib.Torus.qf_congr, piK, Lib.Misc.piOf_herm]
  have hlo : ∀ v, piOf (hvec k) *ᵥ v = v → (c / hsq k) * Lib.Torus.nsq v ≤ Lib.Torus.qf C v := fun v hv' => by
    have := Lib.Torus.qf_le_of_le hG1 v
    rw [qf_cD] at this
    rw [hqC, hv']
    calc c / hsq k * Lib.Torus.nsq v = c * (hsq k)⁻¹ * Lib.Torus.nsq v := by rw [div_eq_mul_inv]
      _ ≤ _ := this
  have hup : ∀ y, Lib.Torus.qf C y ≤ (Cc / hsq k) * Lib.Torus.nsq y := fun y => by
    have := Lib.Torus.qf_le_of_le hG2 (piOf (hvec k) *ᵥ y)
    rw [qf_cD] at this
    rw [hqC]
    have h2 := Lib.Torus.nsq_piOf_le (hvec k) y
    calc Lib.Torus.qf G (piOf (hvec k) *ᵥ y) ≤ Cc * (hsq k)⁻¹ * Lib.Torus.nsq (piOf (hvec k) *ᵥ y) := this
      _ ≤ Cc * (hsq k)⁻¹ * Lib.Torus.nsq y := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by rw [div_eq_mul_inv]
  have hK0 := Lib.Torus.symbolK0_herm hv
  have hlow := fun x => kh_lower hKH hC hKh hKC hCK hup x
  have hupp := fun x => kh_upper (div_pos hc hs) hKP hKh hKC hlo x
  have hK0P : (symbolK0 k).PosSemidef := Lib.Torus.psd_of_qf hK0 fun x => by
    rw [Lib.Torus.qf_K0 hv]; exact mul_nonneg hs.le (Lib.Torus.nsq_nonneg _)
  have hHc : ∀ a : ℝ, ((a : ℂ) • symbolK0 k).IsHermitian := fun a => by
    unfold Matrix.IsHermitian
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hK0.eq]
  have hmK : mnorm Kh ≤ hsq k / c := by
    refine mnorm_psd_le hKP fun y => ?_
    have h1 := hupp y
    rw [inv_div] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (Lib.Torus.nsq_piOf_le _ _) (by positivity))
  refine ⟨?_, ?_, ?_, hmK⟩
  · refine le_of_qf (hKH.sub (hHc _)) fun x => ?_
    rw [Lib.Torus.qf_smul, Lib.Torus.qf_K0 hv]
    have h1 := hlow x
    calc 1 / Cc * (hsq k * Lib.Torus.nsq (piK k *ᵥ x)) = (hsq k / Cc) * Lib.Torus.nsq (piOf (hvec k) *ᵥ x) := by
          rw [piK]; ring
      _ ≤ (hsq k / Cc) * (Cc / hsq k * Lib.Torus.qf Kh x) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = Lib.Torus.qf Kh x := by field_simp
  · refine le_of_qf ((hHc _).sub hKH) fun x => ?_
    rw [Lib.Torus.qf_smul, Lib.Torus.qf_K0 hv]
    have h1 := hupp x
    rw [inv_div] at h1
    calc Lib.Torus.qf Kh x ≤ hsq k / c * Lib.Torus.nsq (piOf (hvec k) *ᵥ x) := h1
      _ = 1 / c * (hsq k * Lib.Torus.nsq (piK k *ᵥ x)) := by rw [piK]; ring
  · have hs0 : (hsq k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
    have hmK0 : mnorm (symbolK0 k) ≤ hsq k := by
      refine mnorm_psd_le hK0P fun y => ?_
      rw [Lib.Torus.qf_K0 hv]
      exact mul_le_mul_of_nonneg_left (by rw [piK]; exact Lib.Torus.nsq_piOf_le _ _) hs.le
    have hPP : (piK k).PosSemidef := Lib.Torus.psd_of_qf (Lib.Misc.piOf_herm _) fun y => by
      rw [piK, Lib.Torus.qf_piOf]; exact Lib.Torus.nsq_nonneg _
    have hmP : mnorm (piK k) ≤ 1 := mnorm_psd_le hPP fun y => by
      rw [piK, Lib.Torus.qf_piOf, one_mul]; exact Lib.Torus.nsq_piOf_le _ _
    have hY : C - ((hsq k : ℂ)⁻¹) • piK k = piK k * (G - ((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) * piK k := by
      rw [hCe, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
        piK_idem' k]
    have hmY : mnorm (C - ((hsq k : ℂ)⁻¹) • piK k) ≤ 16 * Cc := by
      rw [hY]
      have h1 := Lib.Misc.mnorm_mul (piK k * (G - ((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ))) (piK k)
      have h2 := Lib.Misc.mnorm_mul (piK k) (G - ((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ))
      have := Lib.Torus.mnorm_nonneg (piK k)
      have := Lib.Torus.mnorm_nonneg (G - ((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ))
      nlinarith [mul_le_mul hmP hGn (Lib.Torus.mnorm_nonneg _) zero_le_one]
    have hid : Kh * (C - ((hsq k : ℂ)⁻¹) • piK k) * symbolK0 k = symbolK0 k - Kh := by
      have e1 : Kh * piK k = Kh := Lib.Misc.Y_mul_pi hKh
      have e2 : piK k * symbolK0 k = symbolK0 k := by
        rw [Lib.Torus.symbolK0_eq hv, Matrix.mul_smul, piK_idem']
      have e3 : Kh * symbolK0 k = (hsq k : ℂ) • Kh := by
        rw [Lib.Torus.symbolK0_eq hv, Matrix.mul_smul, e1]
      rw [Matrix.mul_sub, Matrix.sub_mul, hKC, e2, Matrix.mul_smul, Matrix.smul_mul, e1, e3,
        smul_smul, inv_mul_cancel₀ hs0, one_smul]
    have hKK : Kh - symbolK0 k = -(Kh * (C - ((hsq k : ℂ)⁻¹) • piK k) * symbolK0 k) := by
      rw [hid]; abel
    rw [hKK, Lib.Misc.mnorm_neg]
    have h1 := Lib.Misc.mnorm_mul (Kh * (C - ((hsq k : ℂ)⁻¹) • piK k)) (symbolK0 k)
    have h2 := Lib.Misc.mnorm_mul Kh (C - ((hsq k : ℂ)⁻¹) • piK k)
    have hn1 := Lib.Torus.mnorm_nonneg Kh
    have hn2 := Lib.Torus.mnorm_nonneg (C - ((hsq k : ℂ)⁻¹) • piK k)
    have hn3 := Lib.Torus.mnorm_nonneg (symbolK0 k)
    have hk4 : hsq k ^ 2 ≤ kEuc k ^ 4 := by
      have := Lib.Misc.hsq_le_kEuc k
      calc hsq k ^ 2 ≤ (kEuc k ^ 2) ^ 2 := pow_le_pow_left₀ hs.le this 2
        _ = kEuc k ^ 4 := by ring
    have hb1 : mnorm (Kh * (C - ((hsq k : ℂ)⁻¹) • piK k)) ≤ 4 * (hsq k / c) * (16 * Cc) := by
      refine h2.trans ?_
      have := mul_le_mul hmK hmY hn2 (by positivity)
      nlinarith
    have hb2 : mnorm (Kh * (C - ((hsq k : ℂ)⁻¹) • piK k) * symbolK0 k) ≤
        4 * (4 * (hsq k / c) * (16 * Cc)) * hsq k := by
      refine h1.trans ?_
      have := mul_le_mul hb1 hmK0 hn3 (by positivity)
      nlinarith
    calc _ ≤ 4 * (4 * (hsq k / c) * (16 * Cc)) * hsq k := hb2
      _ = (256 * Cc / c) * hsq k ^ 2 := by ring
      _ ≤ (256 * Cc / c) * kEuc k ^ 4 := mul_le_mul_of_nonneg_left hk4 (by positivity)

end YMFlow.M1.Km
