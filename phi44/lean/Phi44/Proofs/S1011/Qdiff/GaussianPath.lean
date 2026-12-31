module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Phi44.Proofs.S8a.StepA.GaussianStiffness
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Ring

/-! Gaussian covariance differentiation along the segment of Lemma 11.6(b),
paper lines 3656–3658. -/

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology

namespace Phi44.Proofs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The segment from one covariance to another. -/
@[expose] public noncomputable def qdiffCovariance (C D : Matrix ι ι ℝ) (s : ℝ) :
    Matrix ι ι ℝ := (1 - s) • C + s • D

/-- The centered Gaussian law written on the Cartesian product. -/
@[expose] public noncomputable def qdiffGaussian (C : Matrix ι ι ℝ) : Measure (ι → ℝ) :=
  (multivariateGaussian 0 C).map WithLp.ofLp

omit [Fintype ι] [DecidableEq ι] in
public theorem qdiff_covariance_pos {C D : Matrix ι ι ℝ} (hC : C.PosDef) (hD : D.PosDef)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : (qdiffCovariance C D s).PosDef := by
  unfold qdiffCovariance
  rcases hs.1.eq_or_lt with he | hp
  · rw [← he, sub_zero, one_smul, zero_smul, add_zero]
    exact hC
  · exact Matrix.PosDef.posSemidef_add (hC.posSemidef.smul (sub_nonneg.mpr hs.2)) (hD.smul hp)

private theorem qdiff_inv_diff {A : ℝ → Matrix ι ι ℝ} {s : ℝ} (hA : (A s).PosDef)
    (hd : ∀ i j, DifferentiableAt ℝ (fun t => A t i j) s) (i j : ι) :
    DifferentiableAt ℝ (fun t => (A t)⁻¹ i j) s := by
  have det_diff {H : ℝ → Matrix ι ι ℝ}
      (h : ∀ i j, DifferentiableAt ℝ (fun t => H t i j) s) :
      DifferentiableAt ℝ (fun t => (H t).det) s := by
    simp only [Matrix.det_apply']
    exact DifferentiableAt.fun_sum fun π _ => (differentiableAt_const _).mul
      (DifferentiableAt.fun_finsetProd fun k _ => h (π k) k)
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  refine ((det_diff hd).inv hA.det_pos.ne').mul (det_diff fun i' j' => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact differentiableAt_const _
  · exact hd _ _

omit [Fintype ι] [DecidableEq ι] in
private theorem qdiff_covariance_diff {C D : Matrix ι ι ℝ} {p : ℝ → ℝ}
    {s p' : ℝ} (hp : HasDerivAt p p' s) (i j : ι) :
    HasDerivAt (fun t => qdiffCovariance C D (p t) i j) (p' * (D i j - C i j)) s := by
  have h := ((hp.const_sub (1 : ℝ)).mul_const (C i j)).add (hp.mul_const (D i j))
  simpa only [zero_sub, qdiffCovariance, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
    (show HasDerivAt (fun t => (1 - p t) * C i j + p t * D i j) _ s from h).congr_deriv (by ring)

/-- Gaussian differentiation along the covariance segment, with a
differentiable scalar parametrization. The affine case has (p'=1). -/
public theorem qdiff_covariance_average_deriv {C D : Matrix ι ι ℝ}
    {p : ℝ → ℝ} {s p' : ℝ} (hp : HasDerivAt p p' s)
    (hpos : ∀ᶠ t in 𝓝 s, (qdiffCovariance C D (p t)).PosDef)
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    {B a : ℝ} (hB : 0 ≤ B)
    (h₀ : ∀ x, ‖F x‖ ≤ B * Real.exp (a * ‖x‖))
    (h₁ : ∀ x, ‖fderiv ℝ F x‖ ≤ B * Real.exp (a * ‖x‖))
    (h₂ : ∀ x, ‖iteratedFDeriv ℝ 2 F x‖ ≤ B * Real.exp (a * ‖x‖)) :
    HasDerivAt (fun t => ∫ x, F x ∂qdiffGaussian (qdiffCovariance C D (p t)))
      (p' * (1 / 2 * ∑ i, ∑ j, (D i j - C i j) *
        ∫ x, iteratedFDeriv ℝ 2 F x ![Pi.single j 1, Pi.single i 1]
          ∂qdiffGaussian (qdiffCovariance C D (p s)))) s := by
  let A (t : ℝ) := qdiffCovariance C D (p t)
  have hc := fun i j => qdiff_covariance_diff (C := C) (D := D) hp i j
  have hCd : HasDerivAt (fun t => (A t : ι → ι → ℝ)) (fun i j => p' * (D i j - C i j)) s :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => hc i j
  have hAd : HasDerivAt (fun t => ((A t)⁻¹ : Matrix ι ι ℝ) : ℝ → ι → ι → ℝ)
      (fun i j => deriv (fun t => (A t)⁻¹ i j) s) s :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j =>
      (qdiff_inv_diff (A := A) (s := s) hpos.self_of_nhds (fun i' j' => (hc i' j').differentiableAt) i j).hasDerivAt
  refine (stepA_gaussian_covariance_deriv hpos hCd hAd hF hB h₀ h₁ h₂).congr_deriv ?_
  simp only [qdiffGaussian, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Gaussian comparison with the bound on the derivative insertion
given throughout the segment. We parametrize it by `sin²` so that
the differentiation argument also applies at both endpoints. -/
public theorem qdiff_gaussian_compare {C D : Matrix ι ι ℝ} (hC : C.PosDef) (hD : D.PosDef)
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    {B a E : ℝ} (hB : 0 ≤ B)
    (h₀ : ∀ x, ‖F x‖ ≤ B * Real.exp (a * ‖x‖))
    (h₁ : ∀ x, ‖fderiv ℝ F x‖ ≤ B * Real.exp (a * ‖x‖))
    (h₂ : ∀ x, ‖iteratedFDeriv ℝ 2 F x‖ ≤ B * Real.exp (a * ‖x‖))
    (hE : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |∑ i, ∑ j, (D i j - C i j) *
        ∫ x, iteratedFDeriv ℝ 2 F x ![Pi.single j 1, Pi.single i 1]
          ∂qdiffGaussian (qdiffCovariance C D s)| ≤ E) :
    |(∫ x, F x ∂qdiffGaussian D) - ∫ x, F x ∂qdiffGaussian C| ≤ 2 * E := by
  let p (u : ℝ) := Real.sin u ^ 2
  let G (u : ℝ) := ∫ x, F x ∂qdiffGaussian (qdiffCovariance C D (p u))
  let G' (u : ℝ) := (2 * Real.sin u * Real.cos u) * (1 / 2 * ∑ i, ∑ j, (D i j - C i j) *
    ∫ x, iteratedFDeriv ℝ 2 F x ![Pi.single j 1, Pi.single i 1]
      ∂qdiffGaussian (qdiffCovariance C D (p u)))
  have hp (u : ℝ) : p u ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨sq_nonneg _, ?_⟩
    dsimp only [p]
    linarith only [Real.sin_sq_add_cos_sq u, sq_nonneg (Real.cos u)]
  have hd (u : ℝ) : HasDerivAt G (G' u) u := by
    have h := (Real.hasDerivAt_sin u).pow 2
    have hh : HasDerivAt p (2 * Real.sin u * Real.cos u) u :=
      h.congr_deriv (by ring)
    exact qdiff_covariance_average_deriv hh
      (Eventually.of_forall fun t => qdiff_covariance_pos hC hD (hp t)) hF hB h₀ h₁ h₂
  have hbd (u : ℝ) : ‖G' u‖ ≤ E := by
    have hs : |Real.sin u * Real.cos u| ≤ 1 := by
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul (abs_le.mpr ⟨Real.neg_one_le_sin u, Real.sin_le_one u⟩)
        (abs_le.mpr ⟨Real.neg_one_le_cos u, Real.cos_le_one u⟩) (abs_nonneg _) zero_le_one
    dsimp only [G']
    rw [show ∀ z : ℝ, 2 * Real.sin u * Real.cos u * (1 / 2 * z) =
      (Real.sin u * Real.cos u) * z from fun z => by ring, Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul hs (hE (p u) (hp u)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hπ : 0 ≤ Real.pi / 2 := by positivity
  have hb := (convex_Icc 0 (Real.pi / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (hd u).hasDerivWithinAt) (fun u _ => hbd u)
    (show (0 : ℝ) ∈ Set.Icc 0 (Real.pi / 2) from ⟨le_rfl, hπ⟩)
    (show Real.pi / 2 ∈ Set.Icc 0 (Real.pi / 2) from ⟨hπ, le_rfl⟩)
  have h₀' : G 0 = ∫ x, F x ∂qdiffGaussian C := by
    simp only [G, p, Real.sin_zero, zero_pow (by decide : 2 ≠ 0), qdiffCovariance,
      sub_zero, one_smul, zero_smul, add_zero]
  have h₁' : G (Real.pi / 2) = ∫ x, F x ∂qdiffGaussian D := by
    simp only [G, p, Real.sin_pi_div_two, one_pow, qdiffCovariance, sub_self, zero_smul, one_smul, zero_add]
  rw [h₀', h₁', Real.norm_eq_abs, sub_zero, Real.norm_of_nonneg hπ] at hb
  have hE₀ := (norm_nonneg _).trans (hbd 0)
  rw [mul_comm 2]
  exact hb.trans (mul_le_mul_of_nonneg_left (by linarith only [Real.pi_le_four]) hE₀)

end Phi44.Proofs
