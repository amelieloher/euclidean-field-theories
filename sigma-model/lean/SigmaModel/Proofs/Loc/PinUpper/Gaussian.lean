module

public import SigmaModel.Proofs.Bg.Gauss.Measure.ExponentialMoment
public import SigmaModel.Proofs.Bg.Gauss.Measure.Quadratic
public import SigmaModel.Proofs.Drift.Finite.PartitionGaussian
import all SigmaModel.Proofs.Drift.Finite.PartitionGaussian
import SigmaModel.Proofs.Bg.Gauss.Measure.PolynomialMoment
import SigmaModel.Proofs.Bg.Gauss.Measure.Density
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import SigmaModel.Defs.Density

/-! Gaussian Jacobian majorant for LocPinUpper (L3166–L3168).
The tangent coordinate frame is from this repository's Drift/Finite/PartitionGaussian.lean. -/

public section

open MeasureTheory Matrix ProbabilityTheory
open scoped Matrix Kronecker

namespace SigmaModel.LocPinUpperAux

theorem quadratic_le_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (x : ι → ℝ) :
    x ⬝ᵥ (S *ᵥ x) ≤ S.trace * (x ⬝ᵥ x) := by
  let h := hS.isHermitian
  let V := h.eigenvectorBasis
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  let L := Matrix.toEuclideanLin (𝕜 := ℝ) S
  have hL (j : ι) : L (V j) = h.eigenvalues j • V j := by
    apply WithLp.ofLp_injective
    exact h.mulVec_eigenvectorBasis j
  have hrepr (j : ι) : (V.repr (L v)).ofLp j = h.eigenvalues j * (V.repr v).ofLp j := by
    have hv := congrArg (fun w => (V.repr (L w)).ofLp j) (V.sum_repr v)
    simp only [map_sum, map_smul, hL] at hv
    rw [← hv]
    simp [Pi.single_apply, mul_comm]
  have hvv : inner ℝ v (L v) = x ⬝ᵥ (S *ᵥ x) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [v, L, dotProduct_comm]
  have hvn : inner ℝ v v = x ⬝ᵥ x := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [v]
  rw [← hvv, ← hvn, ← V.repr.inner_map_map v (L v), ← V.repr.inner_map_map v v]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, hrepr]
  rw [mul_comm S.trace, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have he : h.eigenvalues i ≤ S.trace := by
    rw [h.trace_eq_sum_eigenvalues]
    exact Finset.single_le_sum (fun j _ => hS.eigenvalues_nonneg j) (Finset.mem_univ i)
  nlinarith only [mul_le_mul_of_nonneg_right he (sq_nonneg ((V.repr v).ofLp i))]

private theorem gaussian_tilt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.PosDef) (hsmall : 4 * B⁻¹.trace ≤ 1) :
    let f := fun z : ι → ℝ =>
      Real.exp ((∑ j, z j ^ 2) - (z ⬝ᵥ (B *ᵥ z)) / 2)
    Integrable f ∧ (∫ z, f z) ≤ Real.exp (2 * B⁻¹.trace) *
      ((Real.sqrt B.det)⁻¹ * (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2)) := by
  intro f
  let S := B⁻¹
  let g := fun z : EuclideanSpace ℝ ι => Real.exp (‖z‖ ^ 2)
  let g' := fun z : ι → ℝ => Real.exp (∑ j, z j ^ 2)
  have hm := Bg.GaussianExponentialMoment.proof S S.trace 1 hB.inv.posSemidef
    hB.inv.posSemidef.trace_nonneg zero_le_one (by simpa using hsmall)
    (quadratic_le_trace hB.inv.posSemidef)
  have hg : Integrable g (multivariateGaussian 0 S) := by simpa [g] using hm.1
  have hgc : Continuous g' := by dsimp [g']; fun_prop
  have hg' : Integrable g' (Bg.gaussianCoords 0 S) := by
    unfold Bg.gaussianCoords
    apply (integrable_map_measure hgc.aestronglyMeasurable
      (by fun_prop : AEMeasurable WithLp.ofLp _)).mpr
    simpa [Function.comp_def, g', g, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using hg
  have he : (∫ z, g' z ∂Bg.gaussianCoords 0 S) ≤ Real.exp (2 * S.trace) := by
    unfold Bg.gaussianCoords
    rw [integral_map (by fun_prop : AEMeasurable WithLp.ofLp _)
      hgc.aestronglyMeasurable]
    simpa [g', EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using hm.2.2
  let p := fun z : ι → ℝ => Real.exp (-(z ⬝ᵥ (B *ᵥ z)) / 2)
  let k := Real.sqrt S.det * (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2)
  have hk : 0 < k := mul_pos (Real.sqrt_pos.mpr hB.inv.det_pos) (by positivity)
  have hν : Bg.gaussianCoords 0 S = volume.withDensity (fun z => ENNReal.ofReal (k⁻¹ * p z)) := by
    simpa only [k, p, S, Matrix.nonsing_inv_nonsing_inv _
      (isUnit_iff_ne_zero.mpr hB.det_pos.ne'), sub_zero] using Bg.GaussianDensity.proof 0 S hB.inv
  have hp : Measurable (fun z => ENNReal.ofReal (k⁻¹ * p z)) := by
    dsimp [p, dotProduct, mulVec]
    fun_prop
  have htop : ∀ᵐ z ∂volume, ENNReal.ofReal (k⁻¹ * p z) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [hν] at hg'
  have hi := (integrable_withDensity_iff_integrable_smul' hp htop).mp hg'
  have eq (z : ι → ℝ) : (ENNReal.ofReal (k⁻¹ * p z)).toReal • g' z = k⁻¹ * f z := by
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ k⁻¹ * p z), smul_eq_mul]
    dsimp [f, p, g']
    rw [Real.exp_sub, neg_div, Real.exp_neg, div_eq_mul_inv]
    ring
  simp_rw [eq] at hi
  have hfi := hi.const_mul k
  simp only [← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul] at hfi
  refine ⟨hfi, ?_⟩
  rw [hν, integral_withDensity_eq_integral_toReal_smul hp htop] at he
  simp_rw [eq] at he
  rw [integral_const_mul] at he
  have h := mul_le_mul_of_nonneg_left he hk.le
  rw [← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul] at h
  have hk' : k = (Real.sqrt B.det)⁻¹ * (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) := by
    simp [k, S, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, Real.sqrt_inv]
  rw [hk', mul_comm] at h
  exact h

/-- Integrating the quadratic energy with the exponential upper bound on the chart Jacobian. -/
theorem tangent_gaussian_tilt {ι : Type} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (e : Sph n) {A : Matrix ι ι ℝ} (hA : A.PosDef) {b : ℝ} (hb : 0 < b)
    (hsmall : 4 * ((n - 1 : ℕ) : ℝ) * A⁻¹.trace ≤ b) :
    let f := fun z : ι → Bg.SpinTangent e =>
      Real.exp ((∑ x, ‖z x‖ ^ 2) - b * (∑ x, ∑ y, A x y * inner ℝ (z x) (z y)) / 2)
    Integrable f ∧ (∫ z, f z) ≤
      Real.exp (2 * ((n - 1 : ℕ) : ℝ) * A⁻¹.trace / b +
        ((n - 1 : ℕ) : ℝ) / 2 *
          ((Fintype.card ι : ℝ) * Real.log (2 * Real.pi / b) - Real.log A.det)) := by
  intro f
  let d := n - 1
  let B := b • (A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))
  have hB : B.PosDef := (hA.kronecker PosDef.one).smul hb
  have hi : B⁻¹ = b⁻¹ • (A⁻¹ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    dsimp only [B]
    rw [← show ((Units.mk0 b hb.ne' : ℝˣ) : ℝ) = b from rfl]
    rw [show (↑(Units.mk0 b hb.ne') : ℝ) • (A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) =
      (Units.mk0 b hb.ne') • (A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) from rfl,
      Matrix.inv_smul' _ _ (isUnit_iff_ne_zero.mpr (hA.kronecker PosDef.one).det_pos.ne'),
      Matrix.inv_kronecker]
    simp only [inv_one]
    rfl
  have ht : B⁻¹.trace = b⁻¹ * (A⁻¹.trace * d) := by
    rw [hi, Matrix.trace_smul, Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin]
    rfl
  have hsmall' : 4 * B⁻¹.trace ≤ 1 := by
    rw [ht, ← div_eq_inv_mul, ← mul_div_assoc, div_le_one hb]
    dsimp [d]
    linarith only [hsmall]
  have h := gaussian_tilt hB hsmall'
  let E := DriftFinite.frameEquiv (ι := ι) e
  have hE := DriftFinite.frameEquiv_volume (ι := ι) e
  have hf (z : ι × Fin d → ℝ) : f (E z) =
      Real.exp ((∑ j, z j ^ 2) - (z ⬝ᵥ (B *ᵥ z)) / 2) := by
    have hn (x : ι) : ‖E z x‖ ^ 2 = ∑ j, z (x, j) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      exact DriftFinite.frame_inner e z x x |>.trans (by simp [d, pow_two])
    dsimp only [f]
    rw [Fintype.sum_prod_type, show (∑ x, ‖E z x‖ ^ 2) = _ from Finset.sum_congr rfl
      (fun x _ => hn x), DriftFinite.frame_quadratic]
    simp [B, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hf' : f ∘ E = _ := funext hf
  have hmf : Continuous f := by dsimp [f]; fun_prop
  refine ⟨(hE.integrable_comp hmf.aestronglyMeasurable).mp (by rw [hf']; exact h.1), ?_⟩
  rw [← hE.integral_comp E.measurableEmbedding f, show (fun z => f (E z)) = _ from hf']
  refine h.2.trans_eq ?_
  have hd : B.det = b ^ (Fintype.card ι * d) * A.det ^ d := by
    simp [B, Matrix.det_kronecker]
  rw [hd, Real.sqrt_mul (by positivity), mul_inv, ← Real.exp_log
    (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity : 0 < b ^ (Fintype.card ι * d)))),
    ← Real.exp_log (inv_pos.mpr (Real.sqrt_pos.mpr (pow_pos hA.det_pos d))),
    Real.rpow_def_of_pos (by positivity : 0 < 2 * Real.pi)]
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [Real.log_inv, Real.log_inv, Real.log_sqrt (by positivity),
    Real.log_sqrt (pow_nonneg hA.det_pos.le d),
    Real.log_pow, Real.log_pow, Real.log_div (by positivity) hb.ne', ht,
    Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  dsimp [d]
  ring

end SigmaModel.LocPinUpperAux
