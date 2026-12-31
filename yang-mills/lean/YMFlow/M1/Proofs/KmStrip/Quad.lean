module

public import YMFlow.M1.Proofs.KmStrip.Inversion
public import Mathlib.Analysis.Matrix.Order
import YMFlow.Lib.Misc.Misc09

/-!
# KmStrip: the quadratic form of a kernel through its symbol

`Kern.quad Y A = fourierPair Y.symbolK A A` for kernels with summable rows (Fact 2.1), and the
comparison of two quadratic forms from the comparison (in the Loewner order) of the symbols at the
real `k ≠ 0`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.KmStrip

open YMFlow MeasureTheory Matrix
open scoped ENNReal NNReal ComplexOrder MatrixOrder

theorem quad_eq_sum (Y : Kern) (A : Link ℤ →₀ ℝ) (s : Finset (Pt ℤ))
    (hs : ∀ e ∈ A.support, e.1 ∈ s) :
    Y.quad A = ∑ i, ∑ i', ∑ x ∈ s, ∑ x' ∈ s, A (x, i) * A (x', i') * Y (x, i) (x', i') := by
  have hsub : A.support ⊆ s ×ˢ Finset.univ := fun e he =>
    Finset.mem_product.2 ⟨hs e he, Finset.mem_univ _⟩
  have h1 : ∑ e ∈ A.support, ∑ e' ∈ A.support, A e * Y e e' * A e' =
      ∑ e ∈ s ×ˢ Finset.univ, ∑ e' ∈ s ×ˢ Finset.univ, A e * A e' * Y e e' := by
    rw [Finset.sum_subset hsub (fun e _ he => ?_)]
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_subset hsub (fun e' _ he' => ?_)]
      · exact Finset.sum_congr rfl fun e' _ => by ring
      · have : A e' = 0 := by simpa using he'
        simp [this]
    · have : A e = 0 := by simpa using he
      simp [this]
  unfold Kern.quad
  rw [h1]
  simp only [Finset.sum_product]
  calc _ = ∑ i, ∑ x ∈ s, ∑ x' ∈ s, ∑ i', A (x, i) * A (x', i') * Y (x, i) (x', i') :=
        Finset.sum_comm
    _ = ∑ i, ∑ x ∈ s, ∑ i', ∑ x' ∈ s, A (x, i) * A (x', i') * Y (x, i) (x', i') :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem quad_eq_pair (hF : Facts.Fourier.Stmt) {Y : Kern} (hT : Y.TransInv)
    (hrow : ∀ i, Summable fun f => |Y (0, i) f|) (A : Link ℤ →₀ ℝ) :
    Y.quad A = fourierPair Y.symbolK (⇑A) (⇑A) := by
  have hs : ∀ e ∈ A.support, e.1 ∈ A.support.image Prod.fst := fun e he =>
    Finset.mem_image_of_mem _ he
  rw [fourierPair_eq_sum Y.symbolK (fun i j => (continuous_symbolK hrow i j).integrableOn_Icc)
    (⇑A) (A.support.image Prod.fst) (fun x i hx => by
      by_contra h
      exact hx (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.2 h))),
    quad_eq_sum Y A _ hs]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
  rw [covKernel_eq hF hT hrow]

/-- The integrand of `fourierPair`. -/
def gq (Y : (Dir → ℝ) → Matrix Dir Dir ℂ) (A : Link ℤ → ℝ) (k : Dir → ℝ) : ℂ :=
  star (fourierField A k) ⬝ᵥ (Y k *ᵥ fourierField A k)

theorem continuous_gq {Y : (Dir → ℝ) → Matrix Dir Dir ℂ} (hY : ∀ i j, Continuous fun k => Y k i j)
    (A : Link ℤ →₀ ℝ) : Continuous (gq Y (⇑A)) := by
  have hF : ∀ i, Continuous fun k => fourierField (⇑A) k i := fun i => by
    simp only [fourierField_eq_sum (⇑A) (A.support.image Prod.fst) (fun x i hx => by
      by_contra h
      exact hx (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.2 h))) _ i]
    exact continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_ewave x).star
  unfold gq
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  exact continuous_finsetSum _ fun i _ => (hF i).star.mul
    (continuous_finsetSum _ fun j _ => (hY i j).mul (hF j))

theorem pt_le {M N : Matrix Dir Dir ℂ} {c : ℝ} (h : (c : ℂ) • N ≤ M) (v : Dir → ℂ) :
    c * (star v ⬝ᵥ (N *ᵥ v)).re ≤ (star v ⬝ᵥ (M *ᵥ v)).re := by
  have h1 := (Matrix.le_iff.1 h).dotProduct_mulVec_nonneg v
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul] at h1
  have h2 := (Complex.nonneg_iff.1 h1).1
  simp only [Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at h2
  linarith

theorem pt_ge {M N : Matrix Dir Dir ℂ} {C : ℝ} (h : M ≤ (C : ℂ) • N) (v : Dir → ℂ) :
    (star v ⬝ᵥ (M *ᵥ v)).re ≤ C * (star v ⬝ᵥ (N *ᵥ v)).re := by
  have h1 := (Matrix.le_iff.1 h).dotProduct_mulVec_nonneg v
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul] at h1
  have h2 := (Complex.nonneg_iff.1 h1).1
  simp only [Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at h2
  linarith

theorem quad_bounds (hF : Facts.Fourier.Stmt) {Y Z : Kern} (hYT : Y.TransInv)
    (hYr : ∀ i, Summable fun f => |Y (0, i) f|) (hZT : Z.TransInv)
    (hZr : ∀ i, Summable fun f => |Z (0, i) f|) {c C : ℝ}
    (h : ∀ k : Dir → ℝ, k ≠ 0 →
      (c : ℂ) • Z.symbolK k ≤ Y.symbolK k ∧ Y.symbolK k ≤ (C : ℂ) • Z.symbolK k)
    (A : Link ℤ →₀ ℝ) : c * Z.quad A ≤ Y.quad A ∧ Y.quad A ≤ C * Z.quad A := by
  have key : ∀ W : Kern, fourierPair W.symbolK (⇑A) (⇑A) =
      ((2 * Real.pi) ^ 4)⁻¹ * (∫ k in kbox, gq W.symbolK (⇑A) k).re := fun W => rfl
  rw [quad_eq_pair hF hYT hYr, quad_eq_pair hF hZT hZr, key, key]
  have hgY := (continuous_gq (fun i j => continuous_symbolK hYr i j) A).integrableOn_Icc
    (μ := volume) (a := fun _ => -Real.pi) (b := fun _ => Real.pi)
  have hgZ := (continuous_gq (fun i j => continuous_symbolK hZr i j) A).integrableOn_Icc
    (μ := volume) (a := fun _ => -Real.pi) (b := fun _ => Real.pi)
  have hP : (0 : ℝ) < ((2 * Real.pi) ^ 4)⁻¹ := by positivity
  have eY := integral_re (𝕜 := ℂ) (μ := volume.restrict kbox) hgY
  have eZ := integral_re (𝕜 := ℂ) (μ := volume.restrict kbox) hgZ
  simp only [RCLike.re_to_complex] at eY eZ
  rw [← eY, ← eZ]
  have hre : ∀ g : (Dir → ℝ) → ℂ, Integrable g (volume.restrict kbox) →
      Integrable (fun k => (g k).re) (volume.restrict kbox) := fun g hg => hg.re
  have iY := hre _ hgY
  have iZ := hre _ hgZ
  constructor
  · have := integral_mono_ae (iZ.const_mul c) iY (by
      filter_upwards [Lib.Misc.ae_ne_zero_kbox] with k hk
      exact pt_le (h k hk).1 _)
    rw [integral_const_mul] at this
    nlinarith
  · have := integral_mono_ae iY (iZ.const_mul C) (by
      filter_upwards [Lib.Misc.ae_ne_zero_kbox] with k hk
      exact pt_ge (h k hk).2 _)
    rw [integral_const_mul] at this
    nlinarith

end YMFlow.M1.KmStrip
