module

public import SigmaModel.Defs.Compact.Energy
import SigmaModel.Proofs.Bg.Kernels.Resolvent.CombesThomas
import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry

/-!
# Decay of the fine Gaussian covariance on a torus

For `RegularMapDecay` (P2:L2735–2736). A symmetric precision with smallest eigenvalue of size
`c / L^2` and a weighted second moment on the scale `L` has an inverse which decays on the scale
`L`, with a rate independent of `L` and of the side. This is the symmetric Combes–Thomas bound
(P2:L2334–L2341) applied to `L^2` times the precision.
-/

public section

namespace SigmaModel.RegularMapDecay

open SigmaModel.Compact SigmaModel.Bg
open scoped Matrix ComplexOrder

/-- The rate of the covariance. -/
@[expose] noncomputable def covarianceRate (c B a : ℝ) : ℝ :=
  min a (Real.sqrt (c / (2 * (B + 1))))

theorem covarianceRate_pos {c B a : ℝ} (hc : 0 < c) (hB : 0 ≤ B) (ha : 0 < a) :
    0 < covarianceRate c B a :=
  lt_min ha (Real.sqrt_pos.mpr (div_pos hc (by positivity)))

variable {R : ℕ} [NeZero R]

/-- A matrix with a coercive quadratic form is positive definite. -/
theorem posDef_of_coercive {X : Type*} [Fintype X] (A : Matrix X X ℝ) {l : ℝ} (hl : 0 < l)
    (hsym : A.transpose = A) (hco : ∀ f : X → ℝ, l * ∑ x, f x ^ 2 ≤ quadratic A f) :
    A.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun f hf => ?_
  · change A.conjTranspose = A
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial]
  have he : star f ⬝ᵥ A.mulVec f = quadratic A f := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, quadratic, Finset.mul_sum, mul_assoc]
  rw [he]
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hf
  refine lt_of_lt_of_le (mul_pos hl ?_) (hco f)
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨x, Finset.mem_univ x, sq_pos_of_ne_zero hx⟩

/-- Decay of the inverse of a precision on a square torus, on the scale `ℓ`. -/
theorem inverse_decay (A : Matrix (Site R R) (Site R R) ℝ) {c B a ℓ : ℝ} (hc : 0 < c)
    (hB : 0 ≤ B) (ha : 0 < a) (hℓ : 0 < ℓ) (hsym : A.transpose = A)
    (hco : ∀ f : Site R R → ℝ, c / ℓ ^ 2 * ∑ x, f x ^ 2 ≤ quadratic A f)
    (hrow : ∀ x, ∑ y, |A x y| * (siteDist x y : ℝ) ^ 2 *
      Real.exp (a * siteDist x y / ℓ) ≤ B) (x y : Site R R) :
    |A⁻¹ x y| ≤ 2 * ℓ ^ 2 / c * Real.exp (-(covarianceRate c B a) * (siteDist x y / ℓ)) := by
  classical
  let metric : PseudoMetricSpace (Site R R) :=
    { dist := fun x y => (siteDist x y : ℝ) / ℓ
      dist_self := fun x => by
        rw [(PathGeometry.dist_zero_iff x x).mpr rfl, Nat.cast_zero, zero_div]
      dist_comm := fun x y => by rw [PathGeometry.dist_comm]
      dist_triangle := fun x y z => by
        rw [← add_div]
        refine div_le_div_of_nonneg_right ?_ hℓ.le
        exact_mod_cast PathGeometry.dist_triangle x y z }
  have hpd : A.PosDef := posDef_of_coercive A (div_pos hc (pow_pos hℓ 2)) hsym hco
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hpd.isUnit
  set f : ℝ →+* ℂ := Complex.ofRealHom with hf
  set Ac : Matrix (Site R R) (Site R R) ℂ := (ℓ ^ 2 • A).map f with hAc
  have happ (u v) : Ac u v = ((ℓ ^ 2 * A u v : ℝ) : ℂ) := rfl
  have hsymm (u v : Site R R) : A v u = A u v := by
    conv_rhs => rw [← hsym]
    rfl
  have hherm : Ac.IsHermitian := by
    ext u v
    rw [Matrix.conjTranspose_apply, happ, happ, hsymm, Complex.star_def, Complex.conj_ofReal]
  have hcoer : IsKernelCoercive Ac c := by
    intro v
    have hsplit : (∑ u, star (v u) * (Ac *ᵥ v) u).re =
        ℓ ^ 2 * (quadratic A (fun u => (v u).re) + quadratic A (fun u => (v u).im)) := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Complex.re_sum, happ, quadratic]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hnorm : ∑ u, ‖v u‖ ^ 2 = (∑ u, (v u).re ^ 2) + ∑ u, (v u).im ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have h := mul_le_mul_of_nonneg_left
      (add_le_add (hco fun u => (v u).re) (hco fun u => (v u).im)) (sq_nonneg ℓ)
    rw [hsplit, hnorm]
    refine le_trans (le_of_eq ?_) h
    field_simp
  have hmoment (u : Site R R) :
      ∑ w, dist u w ^ 2 * Real.exp (a * dist u w) * ‖Ac u w‖ ≤ B := by
    refine le_of_eq_of_le (Finset.sum_congr rfl fun w _ => ?_) (hrow u)
    change ((siteDist u w : ℝ) / ℓ) ^ 2 * Real.exp (a * ((siteDist u w : ℝ) / ℓ)) *
      ‖Ac u w‖ = _
    rw [happ, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ℓ),
      mul_div_assoc]
    field_simp
  obtain ⟨_, hct⟩ := SymmetricCombesThomas.proof a c B ha hc hB
  have h := (hct (Site R R) Ac hherm hcoer hmoment 0 le_rfl).2 x y
  rw [Complex.ofReal_zero, zero_smul, add_zero, add_zero] at h
  have hinv : Ac⁻¹ = ((ℓ ^ 2)⁻¹ • A⁻¹).map f := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hAc, ← Matrix.map_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ (pow_ne_zero 2 hℓ.ne'), one_smul, Matrix.mul_nonsing_inv A hdet,
      Matrix.map_one f (map_zero f) (map_one f)]
  have hentry : ‖Ac⁻¹ x y‖ = (ℓ ^ 2)⁻¹ * |A⁻¹ x y| := by
    rw [hinv]
    change ‖(((ℓ ^ 2)⁻¹ * A⁻¹ x y : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (sq_nonneg ℓ))]
  rw [hentry] at h
  have h' := mul_le_mul_of_nonneg_left h (sq_nonneg ℓ)
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hℓ.ne'), one_mul] at h'
  refine h'.trans_eq ?_
  change _ = 2 * ℓ ^ 2 / c *
    Real.exp (-(min a (Real.sqrt (c / (2 * (B + 1))))) * ((siteDist x y : ℝ) / ℓ))
  change ℓ ^ 2 * (2 * c⁻¹ *
    Real.exp (-(min a (Real.sqrt (c / (2 * (B + 1))))) * ((siteDist x y : ℝ) / ℓ))) = _
  ring

end SigmaModel.RegularMapDecay
