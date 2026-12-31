module

public import YMFlow.M1.Proofs.Analytic.Lower
public import YMFlow.M1.Proofs.Analytic.MatNorm
public import YMFlow.M1.Defs.Aliases
public import YMFlow.M1.Defs.Fourier
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.LinearAlgebra.Matrix.IsDiag
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc08
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Misc.Misc30
import YMFlow.Lib.Torus.Torus06

/-!
# The symbol away from `2πℤ⁴` (helper of Analytic)

`K^A = Ĝ⁻¹ - Ĝ⁻¹ȟȟᵀĜ⁻¹/(ȟᵀĜ⁻¹ȟ)` (the right side of (e.kcheck)) and its phase-twisted form
`K^A_h = e^{i(k_i-k_{i'})/2} K^A`. Since `Ĝ` is diagonal and periodic and `ȟ(k + 2πn) = (-1)^n ȟ(k)`,
`K^A_h` is `2πℤ⁴`-periodic everywhere; it is holomorphic and bounded where `Re Ĝ_ii ≥ c/32` and
`Re ȟᵀĜ⁻¹ȟ ≥ s₀/2`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Analytic

open YMFlow Matrix

/-- `Y ↦ e^{i(k_i-k_{i'})/2} Y_{ii'}`, the inverse of `checkMat`. -/
def uncheck (Y : Matrix Dir Dir ℂ) (k : Dir → ℂ) : Matrix Dir Dir ℂ :=
  Matrix.of fun i i' => Complex.exp (Complex.I * (k i - k i') / 2) * Y i i'

theorem uncheck_checkMat (Y : Matrix Dir Dir ℂ) (k : Dir → ℂ) : uncheck (checkMat Y k) k = Y := by
  ext i i'
  simp only [checkMat, uncheck, Matrix.of_apply, ← mul_assoc, ← Complex.exp_add]
  rw [show Complex.I * (k i - k i') / 2 + -(Complex.I * (k i - k i') / 2) = 0 by ring,
    Complex.exp_zero, one_mul]

theorem norm_phase_le {k : Dir → ℂ} (hk : ∀ α, |(k α).im| ≤ 1) (i i' : Dir) :
    ‖Complex.exp (Complex.I * (k i - k i') / 2)‖ ≤ 3 := by
  rw [Complex.norm_exp]
  have e : (Complex.I * (k i - k i') / 2).re = ((k i').im - (k i).im) / 2 := by
    simp [Complex.div_ofNat_re]
  rw [e]
  have h1 := hk i; have h2 := hk i'
  rw [abs_le] at h1 h2
  have : Real.exp (((k i').im - (k i).im) / 2) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
  linarith [Real.exp_one_lt_d9]

theorem mnorm_uncheck_le {k : Dir → ℂ} (hk : ∀ α, |(k α).im| ≤ 1) (Y : Matrix Dir Dir ℂ) :
    mnorm (uncheck Y k) ≤ 3 * mnorm Y :=
  Lib.Misc.mnorm_le (by have := Lib.Torus.mnorm_nonneg Y; positivity) fun i i' => by
    simp only [uncheck, Matrix.of_apply, norm_mul]
    exact mul_le_mul (norm_phase_le hk i i') (Lib.Misc.norm_entry_le_mnorm Y i i') (norm_nonneg _) (by norm_num)

theorem HoloAt.uncheck {F : (Dir → ℂ) → Matrix Dir Dir ℂ} {k : Dir → ℂ} (hF : HoloAt F k) :
    HoloAt (fun k => _root_.YMFlow.M1.Analytic.uncheck (F k) k) k := fun i i' => by
  simp only [_root_.YMFlow.M1.Analytic.uncheck, Matrix.of_apply]
  refine DifferentiableAt.mul ?_ (hF i i')
  refine DifferentiableAt.cexp ?_
  have h1 : DifferentiableAt ℂ (fun k : Dir → ℂ => Complex.I * (k i - k i')) k :=
    (((Lib.Misc.differentiable_coord i) k).sub ((Lib.Misc.differentiable_coord i') k)).const_mul Complex.I
  simp only [div_eq_mul_inv]
  exact h1.mul_const _

/-- `K^A = ` the right side of (e.kcheck) for `Ĝ_m(k)`, `ȟ(k)`. -/
def KA (b r m : ℕ) (k : Dir → ℂ) : Matrix Dir Dir ℂ := kcheckRHS (Ghat b r m k) (hcheck k)

/-- The phase-twisted `K^A`. -/
def KhA (b r m : ℕ) (k : Dir → ℂ) : Matrix Dir Dir ℂ := uncheck (KA b r m k) k

theorem ghat_isDiagC (b r m : ℕ) (k : Dir → ℂ) : (Ghat b r m k).IsDiag := by
  unfold Ghat
  refine (Lib.Torus.isDiag_sum _ _ fun j _ => Lib.Torus.isDiag_sum _ _ fun z _ => Lib.Torus.tjz_isDiag _ _ _ _ _).add ?_
  exact Lib.Torus.isDiag_sum _ _ fun z _ => (Lib.Torus.tjz_isDiag _ _ _ _ _).smul _

theorem ghat_inv_diag (b r m : ℕ) (k : Dir → ℂ) :
    ∃ δ : Dir → ℂ, (Ghat b r m k)⁻¹ = diagonal δ := by
  refine ⟨Ring.inverse (fun i => Ghat b r m k i i), ?_⟩
  conv_lhs => rw [← (ghat_isDiagC b r m k).diagonal_diag]
  exact Matrix.inv_diagonal _

theorem kcheck_diag {G : Matrix Dir Dir ℂ} {δ : Dir → ℂ} (hG : G⁻¹ = diagonal δ) (h : Dir → ℂ)
    (i j : Dir) : kcheckRHS G h i j =
      diagonal δ i j - (∑ l, h l * (δ l * h l))⁻¹ * (δ i * h i * (h j * δ j)) := by
  unfold kcheckRHS
  rw [hG]
  simp only [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, mulVec_diagonal,
    vecMul_diagonal, dotProduct, smul_eq_mul]

theorem hcheck_shift (k : Dir → ℂ) (n : Pt ℤ) (i : Dir) :
    hcheck (k + shc n) i = (-1 : ℂ) ^ (n i) * hcheck k i := by
  unfold hcheck shc
  simp only [Pi.add_apply]
  rw [show (k i + 2 * (Real.pi : ℂ) * ((n i : ℤ) : ℂ)) / 2 = k i / 2 + ((n i : ℤ) : ℂ) * Real.pi by
    ring, sin_add_int_mul_pi_c]
  ring

theorem phase_shift (k : Dir → ℂ) (n : Pt ℤ) (i j : Dir) :
    Complex.exp (Complex.I * ((k + shc n) i - (k + shc n) j) / 2) =
      Complex.exp (Complex.I * (k i - k j) / 2) * ((-1 : ℂ) ^ (n i) * (-1 : ℂ) ^ (n j)) := by
  unfold shc
  simp only [Pi.add_apply]
  have e : Complex.I * (k i + 2 * (Real.pi : ℂ) * ((n i : ℤ) : ℂ) -
      (k j + 2 * (Real.pi : ℂ) * ((n j : ℤ) : ℂ))) / 2 = Complex.I * (k i - k j) / 2 +
      ((n i : ℤ) : ℂ) * (Real.pi * Complex.I) + ((-n j : ℤ) : ℂ) * (Real.pi * Complex.I) := by
    push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul, Complex.exp_int_mul,
    Complex.exp_pi_mul_I, _root_.zpow_neg]
  have h := neg_one_zpow_mul_self (n j)
  have hinv : ((-1 : ℂ) ^ (n j))⁻¹ = (-1 : ℂ) ^ (n j) := by
    exact inv_eq_of_mul_eq_one_right h
  rw [hinv]; ring

theorem KhA_shift {b : ℕ} (hb : Odd b) (r m : ℕ) (k : Dir → ℂ) (n : Pt ℤ) :
    KhA b r m (k + shc n) = KhA b r m k := by
  obtain ⟨δ, hδ⟩ := ghat_inv_diag b r m k
  have hδ' : (Ghat b r m (k + shc n))⁻¹ = diagonal δ := by rw [Ghat_shiftC hb]; exact hδ
  ext i j
  simp only [KhA, KA, uncheck, Matrix.of_apply, kcheck_diag hδ', kcheck_diag hδ, phase_shift,
    hcheck_shift]
  have hs : ∀ l, (-1 : ℂ) ^ (n l) * (-1 : ℂ) ^ (n l) = 1 := fun l => neg_one_zpow_mul_self (n l)
  have hsum : ∑ l, (-1 : ℂ) ^ (n l) * hcheck k l * (δ l * ((-1 : ℂ) ^ (n l) * hcheck k l)) =
      ∑ l, hcheck k l * (δ l * hcheck k l) := Finset.sum_congr rfl fun l _ => by
    linear_combination (hcheck k l * (δ l * hcheck k l)) * hs l
  rw [hsum]
  set S := ∑ l, hcheck k l * (δ l * hcheck k l)
  by_cases hij : i = j
  · subst hij
    linear_combination (Complex.exp (Complex.I * (k i - k i) / 2) * diagonal δ i i -
      Complex.exp (Complex.I * (k i - k i) / 2) * S⁻¹ * (δ i * hcheck k i * (hcheck k i * δ i)) *
        ((-1 : ℂ) ^ (n i) * (-1 : ℂ) ^ (n i) + 1)) * hs i
  · rw [diagonal_apply_ne _ hij]
    linear_combination (-(Complex.exp (Complex.I * (k i - k j) / 2) * S⁻¹ *
      (δ i * hcheck k i * (hcheck k j * δ j)) * ((-1 : ℂ) ^ (n j) * (-1 : ℂ) ^ (n j)))) * hs i -
      (Complex.exp (Complex.I * (k i - k j) / 2) * S⁻¹ *
        (δ i * hcheck k i * (hcheck k j * δ j))) * hs j

theorem ghat_inv_eq {b r m : ℕ} {k : Dir → ℂ} (hne : ∀ i, Ghat b r m k i i ≠ 0) :
    (Ghat b r m k)⁻¹ = diagonal fun i => (Ghat b r m k i i)⁻¹ := by
  conv_lhs => rw [← (ghat_isDiagC b r m k).diagonal_diag]
  exact inv_diag_eq (g := (Ghat b r m k).diag) hne

theorem quad_eq_sfun {b r m : ℕ} {k : Dir → ℂ} (hne : ∀ i, Ghat b r m k i i ≠ 0) :
    hcheck k ⬝ᵥ ((Ghat b r m k)⁻¹ *ᵥ hcheck k) = sfun b r m k := by
  rw [ghat_inv_eq hne]
  unfold sfun dotProduct
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal]; ring

/-- The bound for `K^A_h`. -/
def BK (c s0 : ℝ) : ℝ := 3 * (32 / c + 2 / s0 * (512 / c) ^ 2)

/-- Holomorphy and the bound of `K^A_h` where `Re Ĝ_ii ≥ c/32` and `Re s ≥ s₀/2`. -/
theorem KhA_facts {b r m : ℕ} {k : Dir → ℂ} {c s0 : ℝ} (hc : 0 < c) (hs0 : 0 < s0)
    (hD : InDm b m k) (hg : ∀ i, c / 32 ≤ (Ghat b r m k i i).re)
    (hs : s0 / 2 ≤ (sfun b r m k).re) (him : ∀ α, |(k α).im| ≤ 1) :
    HoloAt (KhA b r m) k ∧ mnorm (KhA b r m k) ≤ BK c s0 := by
  have hgn : ∀ i, c / 32 ≤ ‖Ghat b r m k i i‖ := fun i => (hg i).trans (Complex.re_le_norm _)
  have hne : ∀ i, Ghat b r m k i i ≠ 0 := fun i h0 => by
    have := hgn i; rw [h0, norm_zero] at this; linarith
  have hsn : s0 / 2 ≤ ‖sfun b r m k‖ := hs.trans (Complex.re_le_norm _)
  have hq : hcheck k ⬝ᵥ ((Ghat b r m k)⁻¹ *ᵥ hcheck k) ≠ 0 := by
    rw [quad_eq_sfun hne]; intro h0; rw [h0, norm_zero] at hsn; linarith
  have hdet : (Ghat b r m k).det ≠ 0 := by
    conv_lhs => rw [← (ghat_isDiagC b r m k).diagonal_diag]
    rw [det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun i _ => hne i
  have hGi : HoloAt (fun k => (Ghat b r m k)⁻¹) k := HoloAt.inv (holoAt_ghat r m hD) hdet
  constructor
  · have hKA : HoloAt (fun k => (Ghat b r m k)⁻¹ - (hcheck k ⬝ᵥ ((Ghat b r m k)⁻¹ *ᵥ hcheck k))⁻¹ •
        vecMulVec ((Ghat b r m k)⁻¹ *ᵥ hcheck k) (hcheck k ᵥ* (Ghat b r m k)⁻¹)) k :=
      hGi.sub (HoloAt.smul ((diffAt_quad hGi).inv hq) (holoAt_vecMulVec hGi))
    exact HoloAt.uncheck (F := KA b r m) hKA
  · refine (mnorm_uncheck_le him _).trans ?_
    unfold BK
    have hh : ∀ i, ‖hcheck k i‖ ≤ 4 := norm_hcheck_le4 him
    have hGm : mnorm (Ghat b r m k)⁻¹ ≤ 32 / c := by
      rw [ghat_inv_eq hne]
      refine mnorm_diag_le (by positivity) fun i => ?_
      rw [norm_inv, inv_le_comm₀ (by linarith [hgn i]) (by positivity)]
      rw [inv_div]; exact hgn i
    have e : 16 * (32 / c) = 512 / c := by ring
    have hu : ∀ i, ‖((Ghat b r m k)⁻¹ *ᵥ hcheck k) i‖ ≤ 512 / c := fun i =>
      (Lib.Misc.norm_mulVec_le _ hh i).trans (by linarith)
    have hw : ∀ j, ‖(hcheck k ᵥ* (Ghat b r m k)⁻¹) j‖ ≤ 512 / c := fun j =>
      (norm_vecMul_le _ hh j).trans (by linarith)
    have hv := mnorm_vecMulVec_le hu hw (by positivity) (by positivity)
    have hqi : ‖(hcheck k ⬝ᵥ ((Ghat b r m k)⁻¹ *ᵥ hcheck k))⁻¹‖ ≤ 2 / s0 := by
      rw [quad_eq_sfun hne, norm_inv, inv_le_comm₀ (by linarith) (by positivity), inv_div]
      exact hsn
    unfold KA kcheckRHS
    refine mul_le_mul_of_nonneg_left ((Lib.Misc.mnorm_sub _ _).trans ?_) (by norm_num)
    rw [Lib.Misc.mnorm_smul]
    have := mul_le_mul hqi hv (Lib.Torus.mnorm_nonneg _) (by positivity)
    linarith

end YMFlow.M1.Analytic
