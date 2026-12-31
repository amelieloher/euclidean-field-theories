module

public import YMFlow.M1.Defs.Fourier
public import Mathlib.Analysis.Matrix.Order
import YMFlow.Lib.Misc.Misc04

@[expose] public section

noncomputable section

open Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder

namespace YMFlow.M1.Legendre

open YMFlow

theorem hs_real (h : Dir → ℂ) : star (star h ⬝ᵥ h) = star h ⬝ᵥ h := by
  conv_lhs => rw [Lib.Misc.dot_self_real h]
  conv_rhs => rw [Lib.Misc.dot_self_real h]
  simp

theorem projOf_herm (h : Dir → ℂ) : (projOf h).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, projOf, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, star_mul',
    star_star, smul_eq_mul, star_inv₀, hs_real]
  ring

theorem piOf_herm (h : Dir → ℂ) : (piOf h).IsHermitian :=
  Matrix.isHermitian_one.sub (projOf_herm h)

theorem piOf_mul_self {h : Dir → ℂ} (hh : h ≠ 0) : piOf h * piOf h = piOf h := by
  unfold piOf
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, one_mul, mul_one, one_mul, Lib.Misc.proj_mul_proj hh]
  abel

theorem vecMul_proj {h : Dir → ℂ} : star h ᵥ* projOf h = star h := by
  by_cases hh : h = 0
  · simp [hh]
  rw [Lib.Misc.vecMul_star_herm (projOf_herm h), projOf_mulVec_self hh]

theorem isUnit_det_of_coercive {Y : Matrix Dir Dir ℂ} {h : Dir → ℂ} {lam : ℝ} (hlam : 0 < lam)
    (hH : Y.IsHermitian) (hY : Y *ᵥ h = 0)
    (hc : ∀ w : Dir → ℂ, star h ⬝ᵥ w = 0 →
      lam * (star w ⬝ᵥ w).re ≤ (star w ⬝ᵥ (Y *ᵥ w)).re) :
    IsUnit (Y + projOf h).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  rw [← sub_eq_zero]
  set z := x - y with hz
  have hz0 : (Y + projOf h) *ᵥ z = 0 := by
    rw [hz, Matrix.mulVec_sub, hxy, sub_self]
  have h1 : star h ⬝ᵥ z = 0 := by
    have := congrArg (fun u => star h ⬝ᵥ u) hz0
    simp only [dotProduct_mulVec, Matrix.vecMul_add, Lib.Misc.vecMul_star_zero hH hY, vecMul_proj,
      zero_add, dotProduct_zero] at this
    exact this
  have h2 : projOf h *ᵥ z = 0 := by
    rw [Lib.Misc.projOf_mulVec, h1]; simp
  have h3 : Y *ᵥ z = 0 := by
    rw [Matrix.add_mulVec, h2, add_zero] at hz0
    exact hz0
  have h4 := hc z h1
  rw [h3] at h4
  simp only [dotProduct_zero, Complex.zero_re, mul_nonpos_iff] at h4
  have h5 : (star z ⬝ᵥ z).re = 0 := by
    have h6 : 0 ≤ (star z ⬝ᵥ z).re := by
      have := dotProduct_star_self_nonneg z
      exact (Complex.nonneg_iff.1 this).1
    rcases h4 with h4 | h4 <;> nlinarith [h4.1, h4.2]
  have : star z ⬝ᵥ z = 0 := by rw [Lib.Misc.dot_self_real z, h5]; simp
  exact dotProduct_star_self_eq_zero.1 this

theorem transInv_eq {Y : Matrix Dir Dir ℂ} {h : Dir → ℂ} (hh : h ≠ 0) :
    transInvMat Y h = (Y + projOf h)⁻¹ - projOf h := by
  rw [transInvMat, if_neg hh]

theorem transInv_herm {Y : Matrix Dir Dir ℂ} {h : Dir → ℂ} (hh : h ≠ 0) (hH : Y.IsHermitian) :
    (transInvMat Y h).IsHermitian := by
  rw [transInv_eq hh]
  exact (hH.add (projOf_herm h)).inv.sub (projOf_herm h)

theorem Y_mul_C {Y : Matrix Dir Dir ℂ} {h : Dir → ℂ} {lam : ℝ} (hlam : 0 < lam)
    (hh : h ≠ 0) (hH : Y.IsHermitian) (hY : Y *ᵥ h = 0)
    (hc : ∀ w : Dir → ℂ, star h ⬝ᵥ w = 0 →
      lam * (star w ⬝ᵥ w).re ≤ (star w ⬝ᵥ (Y *ᵥ w)).re) :
    Y * transInvMat Y h = piOf h := by
  have hu := isUnit_det_of_coercive hlam hH hY hc
  have h1 := transInvMat_mul hh hY (Lib.Misc.vecMul_star_zero hH hY) hu
  have h2 := congrArg Matrix.conjTranspose h1
  rw [Matrix.conjTranspose_mul, (transInv_herm hh hH).eq, hH.eq, (piOf_herm h).eq] at h2
  exact h2

theorem C_mulVec {Y : Matrix Dir Dir ℂ} {h : Dir → ℂ} {lam : ℝ} (hlam : 0 < lam)
    (hH : Y.IsHermitian) (hY : Y *ᵥ h = 0)
    (hc : ∀ w : Dir → ℂ, star h ⬝ᵥ w = 0 →
      lam * (star w ⬝ᵥ w).re ≤ (star w ⬝ᵥ (Y *ᵥ w)).re) :
    transInvMat Y h *ᵥ h = 0 :=
  transInvMat_mulVec_self hY (isUnit_det_of_coercive hlam hH hY hc)

theorem pi_mul_C {Y : Matrix Dir Dir ℂ} {h : Dir → ℂ} {lam : ℝ} (hlam : 0 < lam)
    (hh : h ≠ 0) (hH : Y.IsHermitian) (hY : Y *ᵥ h = 0)
    (hc : ∀ w : Dir → ℂ, star h ⬝ᵥ w = 0 →
      lam * (star w ⬝ᵥ w).re ≤ (star w ⬝ᵥ (Y *ᵥ w)).re) :
    piOf h * transInvMat Y h = transInvMat Y h := by
  have h0 := Lib.Misc.vecMul_star_zero (transInv_herm hh hH) (C_mulVec hlam hH hY hc)
  rw [piOf, Matrix.sub_mul, projOf_mul_eq_zero h0, sub_zero, Matrix.one_mul]

theorem C_mul_pi {Y : Matrix Dir Dir ℂ} {h : Dir → ℂ} {lam : ℝ} (hlam : 0 < lam)
    (hH : Y.IsHermitian) (hY : Y *ᵥ h = 0)
    (hc : ∀ w : Dir → ℂ, star h ⬝ᵥ w = 0 →
      lam * (star w ⬝ᵥ w).re ≤ (star w ⬝ᵥ (Y *ᵥ w)).re) :
    transInvMat Y h * piOf h = transInvMat Y h := by
  rw [piOf, Matrix.mul_sub, mul_projOf, C_mulVec hlam hH hY hc, Matrix.mul_one]
  simp

theorem congr_form (A B : Matrix Dir Dir ℂ) (x : Dir → ℂ) :
    star (B *ᵥ x) ⬝ᵥ (A *ᵥ (B *ᵥ x)) = star x ⬝ᵥ ((Bᴴ * A * B) *ᵥ x) := by
  simp only [star_mulVec, dotProduct_mulVec, vecMul_vecMul]

theorem pos_of_re {z : ℂ} (h1 : 0 ≤ z.re) (h2 : z.im = 0) : 0 ≤ z :=
  Complex.nonneg_iff.2 ⟨h1, h2.symm⟩

theorem Y_sub_pi_psd {Y : Matrix Dir Dir ℂ} {h : Dir → ℂ} {lam : ℝ}
    (hh : h ≠ 0) (hH : Y.IsHermitian) (hY : Y *ᵥ h = 0)
    (hc : ∀ w : Dir → ℂ, star h ⬝ᵥ w = 0 →
      lam * (star w ⬝ᵥ w).re ≤ (star w ⬝ᵥ (Y *ᵥ w)).re) :
    (Y - (lam : ℂ) • piOf h).PosSemidef := by
  have hPi := piOf_herm h
  have hHerm : (Y - (lam : ℂ) • piOf h).IsHermitian := by
    refine hH.sub ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hPi.eq]
    simp
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x => ?_
  have e1 : star x ⬝ᵥ (Y *ᵥ x) = star (piOf h *ᵥ x) ⬝ᵥ (Y *ᵥ (piOf h *ᵥ x)) := by
    rw [congr_form, hPi.eq, Lib.Misc.pi_mul_Y hH hY, Lib.Misc.Y_mul_pi hY]
  have e2 : star x ⬝ᵥ (piOf h *ᵥ x) = star (piOf h *ᵥ x) ⬝ᵥ (piOf h *ᵥ x) := by
    have := congr_form 1 (piOf h) x
    rw [Matrix.one_mulVec, Matrix.mul_one, hPi.eq, piOf_mul_self hh] at this
    exact this.symm
  have hw : star h ⬝ᵥ (piOf h *ᵥ x) = 0 := by
    rw [dotProduct_mulVec, piOf, Matrix.vecMul_sub, vecMul_proj, Matrix.vecMul_one, sub_self]
    simp
  have hz : star x ⬝ᵥ ((Y - (lam : ℂ) • piOf h) *ᵥ x) =
      star (piOf h *ᵥ x) ⬝ᵥ (Y *ᵥ (piOf h *ᵥ x)) -
        (lam : ℂ) * (star (piOf h *ᵥ x) ⬝ᵥ (piOf h *ᵥ x)) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, e1, e2]
    rfl
  rw [hz]
  have hre := hc _ hw
  have him1 := hH.im_star_dotProduct_mulVec_self (piOf h *ᵥ x)
  have him2 := congrArg Complex.im (Lib.Misc.dot_self_real (piOf h *ᵥ x))
  refine pos_of_re ?_ ?_
  · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    linarith
  · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero]
    rw [Complex.ofReal_im] at him2
    simp only [RCLike.im_to_complex] at him1
    rw [him1, him2]
    simp

/-- The transverse inverse is nonnegative and bounded by `lam⁻¹ Π`. -/
theorem transInv_bounds {Y : Matrix Dir Dir ℂ} {h : Dir → ℂ} {lam : ℝ} (hlam : 0 < lam)
    (hh : h ≠ 0) (hH : Y.IsHermitian) (hY : Y *ᵥ h = 0)
    (hc : ∀ w : Dir → ℂ, star h ⬝ᵥ w = 0 →
      lam * (star w ⬝ᵥ w).re ≤ (star w ⬝ᵥ (Y *ᵥ w)).re) :
    0 ≤ transInvMat Y h ∧ transInvMat Y h ≤ ((lam⁻¹ : ℝ) : ℂ) • piOf h := by
  set C := transInvMat Y h with hCdef
  have hCH : C.IsHermitian := transInv_herm hh hH
  have hCY : C * Y = piOf h := by
    have hu := isUnit_det_of_coercive hlam hH hY hc
    exact transInvMat_mul hh hY (Lib.Misc.vecMul_star_zero hH hY) hu
  have hYC : Y * C = piOf h := Y_mul_C hlam hh hH hY hc
  have hCP : C * piOf h = C := C_mul_pi hlam hH hY hc
  have hPC : piOf h * C = C := pi_mul_C hlam hh hH hY hc
  have hPi := piOf_herm h
  have hlamc : (0 : ℂ) ≤ (lam : ℂ) := Complex.zero_le_real.2 hlam.le
  have hYsub := Y_sub_pi_psd (lam := lam) hh hH hY hc
  have hYpsd : Y.PosSemidef := by
    have h1 : (piOf h).PosSemidef := by
      have := Matrix.posSemidef_conjTranspose_mul_self (piOf h)
      rwa [hPi.eq, piOf_mul_self hh] at this
    have := hYsub.add (h1.smul hlamc)
    rwa [sub_add_cancel] at this
  have hCYC : C * Y * C = C := by rw [hCY, hPC]
  have hC0 : C.PosSemidef := by
    have := hYpsd.conjTranspose_mul_mul_same C
    rwa [hCH.eq, hCYC] at this
  refine ⟨hC0.nonneg, ?_⟩
  rw [Matrix.le_iff]
  have h1 : (C - (lam : ℂ) • (C * C)).PosSemidef := by
    have := hYsub.conjTranspose_mul_mul_same C
    rw [hCH.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hCYC, hCP] at this
    exact this
  set W := piOf h - (lam : ℂ) • C with hW
  have hWH : Wᴴ = W := by
    rw [hW, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hPi.eq, hCH.eq]
    simp
  have h2 : (Wᴴ * W).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self W
  have h3 : W = (lam : ℂ) • (C - (lam : ℂ) • (C * C)) + Wᴴ * W := by
    rw [hWH, hW]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hPC, hCP,
      piOf_mul_self hh, smul_sub, smul_smul]
    abel
  have h4 : W.PosSemidef := by
    rw [h3]
    exact (h1.smul hlamc).add h2
  have h5 := h4.smul (Complex.zero_le_real.2 (inv_nonneg.2 hlam.le) : (0 : ℂ) ≤ ((lam⁻¹ : ℝ) : ℂ))
  have h6 : (((lam⁻¹ : ℝ) : ℂ)) • W = ((lam⁻¹ : ℝ) : ℂ) • piOf h - C := by
    rw [hW, smul_sub, smul_smul]
    have : ((lam⁻¹ : ℝ) : ℂ) * (lam : ℂ) = 1 := by
      rw [← Complex.ofReal_mul]
      rw [inv_mul_cancel₀ hlam.ne']
      simp
    rw [this, one_smul]
  rwa [h6] at h5

theorem projOf_conj (h : Dir → ℂ) :
    projOf (fun i => conj (h i)) = (projOf h).map (starRingEnd ℂ) := by
  have hs : star (fun i => conj (h i)) ⬝ᵥ (fun i => conj (h i)) = star h ⬝ᵥ h := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_conj]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  ext i j
  simp only [projOf, hs, Matrix.smul_apply, vecMulVec_apply, Matrix.map_apply, smul_eq_mul,
    Pi.star_apply, Complex.star_def, map_mul, Complex.conj_conj, map_inv₀]
  have := hs_real h
  rw [Complex.star_def] at this
  rw [this]

theorem transInvMat_conj {Y : Matrix Dir Dir ℂ} {h : Dir → ℂ}
    (hu : IsUnit (Y + projOf h).det) :
    transInvMat (Y.map (starRingEnd ℂ)) (fun i => conj (h i)) =
      (transInvMat Y h).map (starRingEnd ℂ) := by
  by_cases hh : h = 0
  · subst hh
    have : (fun i => conj ((0 : Dir → ℂ) i)) = 0 := by funext i; simp
    rw [this]
    simp [transInvMat]
  have hh' : (fun i => conj (h i)) ≠ 0 := fun h0 => hh (by
    funext i
    have := congrFun h0 i
    simpa using this)
  rw [transInv_eq hh, transInv_eq hh', projOf_conj]
  have h1 : (Y + projOf h)⁻¹.map (starRingEnd ℂ) * (Y.map (starRingEnd ℂ) +
      (projOf h).map (starRingEnd ℂ)) = 1 := by
    rw [← Matrix.map_add _ (fun a b => map_add (starRingEnd ℂ) a b), ← Matrix.map_mul,
      nonsing_inv_mul _ hu]
    simp
  rw [Matrix.inv_eq_left_inv h1, Matrix.map_sub _ (fun a b => map_sub (starRingEnd ℂ) a b)]

end YMFlow.M1.Legendre
