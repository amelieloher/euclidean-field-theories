module

public import SigmaModel.Statements.Compact.Kernels
public import SigmaModel.Proofs.Bg.Kernels.Resolvent.CombesThomas

/-! Real finite-matrix Combes–Thomas estimate, as used in P2:L1049.
The passage to complex matrices follows SigmaModel/Proofs/Obs/Window/Decay.lean. -/

public section

open SigmaModel.Compact
open scoped Matrix

namespace SigmaModel.CompactCovarianceAux

private theorem complexCoercive {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {a : ℝ} (hA : ∀ f, a * ∑ x, f x ^ 2 ≤ quadratic A f) :
    Bg.IsKernelCoercive (Complex.ofRealHom.mapMatrix A) a := by
  intro z
  have hre := hA (fun x => (z x).re)
  have him := hA (fun x => (z x).im)
  simp only [quadratic] at hre him
  simp only [Complex.sq_norm, Complex.normSq_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
    RingHom.mapMatrix_apply, Matrix.map_apply, Complex.re_sum, Complex.mul_re,
    Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.ofRealHom_eq_coe, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero, neg_mul, sub_neg_eq_add, Finset.sum_add_distrib]
  simp only [← pow_two, ← mul_assoc, mul_add]
  exact add_le_add hre him

/-- A coercive real matrix with exponentially decreasing entries has an inverse
with uniform exponential decay on finite metric spaces with a uniform mass bound. -/
theorem realCombesThomas (C δ a κ : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ) (ha : 0 < a)
    (hκ : 0 ≤ κ) :
    0 < Bg.combesThomasRate C δ a κ ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [PseudoMetricSpace ι]
      (A : Matrix ι ι ℝ),
      (∀ x y, |A x y| ≤ C * Real.exp (-δ * dist x y)) →
      (∀ x : ι, ∑ y, Real.exp (-(δ / 4) * dist x y) ≤ κ) →
      (∀ f, a * ∑ x, f x ^ 2 ≤ quadratic A f) →
      IsUnit A ∧ ∀ x y, |A⁻¹ x y| ≤
        2 * a⁻¹ * Real.exp (-Bg.combesThomasRate C δ a κ * dist x y) := by
  obtain ⟨hr, hct⟩ := Bg.CombesThomas.proof C δ a κ hC hδ ha hκ
  refine ⟨hr, fun ι _ _ _ A hA hmass hcoer => ?_⟩
  let Z := Complex.ofRealHom.mapMatrix A
  have hZ (x y : ι) : ‖Z x y‖ ≤ C * Real.exp (-δ * dist x y) := by
    simpa only [Z, RingHom.mapMatrix_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
      Complex.norm_real, Real.norm_eq_abs] using hA x y
  have h := hct ι Z hZ hmass (complexCoercive A hcoer) 0 le_rfl
  simp only [Complex.ofReal_zero, zero_smul, add_zero] at h
  obtain ⟨hu, hdecay⟩ := h
  have hdet : IsUnit A.det := by
    have hn := (Matrix.isUnit_iff_isUnit_det Z).mp hu
    rw [isUnit_iff_ne_zero, ← RingHom.map_det] at hn
    apply isUnit_iff_ne_zero.mpr
    intro h0
    exact hn (by simp [h0])
  refine ⟨(Matrix.isUnit_iff_isUnit_det A).mpr hdet, fun x y => ?_⟩
  have he : Z⁻¹ = Complex.ofRealHom.mapMatrix A⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [show Z = Complex.ofRealHom.mapMatrix A from rfl, ← map_mul,
      Matrix.mul_nonsing_inv _ hdet, map_one]
  have hd := hdecay x y
  rw [he] at hd
  simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Complex.norm_real, Real.norm_eq_abs] using hd

end SigmaModel.CompactCovarianceAux
