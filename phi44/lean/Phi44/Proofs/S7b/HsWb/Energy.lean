module

public import Phi44.Defs.S7b.HelfferSjostrand
import Phi44.Proofs.S7b.HsInv.Coercivity
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Real.Sqrt

/-! Weighted radial test fields for the compact-test Helffer–Sjöstrand equation. -/

open MeasureTheory
open scoped ContDiff ENNReal

namespace Phi44.Proofs

variable {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}

private theorem hsWb_partial_const_mul (w : ℝ) (x : X) {f : (X → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    sitePartial x (fun y => w * f y) = fun y => w * sitePartial x f y := by
  rw [hs_sitePartial_mul contDiff_const hf]
  simp [sitePartial]

private theorem hsWb_partial_sum {ι : Type*} (s : Finset ι) (x : X)
    (f : ι → (X → ℝ) → ℝ) (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    sitePartial x (fun y => ∑ i ∈ s, f i y) = fun y => ∑ i ∈ s, sitePartial x (f i) y := by
  classical
  funext y
  unfold sitePartial
  rw [fderiv_fun_sum (fun i hi => (hf i hi).differentiable (by simp) y)]
  exact _root_.sum_apply _ _ _

omit [DecidableEq X] [Fintype X] in
private theorem hsWb_radial_nonneg {ι : Type*} [Fintype ι] (v z : ι → ℝ) (a b : ℝ)
    (ha : 0 ≤ a) (hab : 0 ≤ a + 2 * (∑ i, v i ^ 2) * b) :
    0 ≤ a * (∑ i, z i ^ 2) + 2 * b * (∑ i, v i * z i) ^ 2 := by
  by_cases hb : 0 ≤ b
  · positivity
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v z
  have h₁ := mul_le_mul_of_nonpos_left hc (show 2 * b ≤ 0 by linarith)
  have h₂ := mul_nonneg hab (show 0 ≤ ∑ i, z i ^ 2 by positivity)
  nlinarith only [h₁, h₂]

/-- Integration by parts with a radial multiplier of a diagonal conjugation.
The two sign conditions express positivity of the derivative of the radial test. -/
public theorem hsWb_compact_radial {W : (X → ℝ) → ℝ} (hP : IsProbabilityMeasure (gibbsLaw W))
    (hW : ContDiff ℝ ∞ W) (w : (Fin k → X) → ℝ) (lam : ℝ)
    (hH : ∀ y (v : (Fin k → X) → ℝ), lam * ∑ I, (w I * v I) ^ 2 ≤
      ∑ I, w I ^ 2 * v I * (∑ j, ∑ x, sitePartial (I j) (sitePartial x W) y *
        v (Function.update I j x)))
    (v : (X → ℝ) → (Fin k → X) → ℝ) (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v)
    (a a' : ℝ → ℝ)
    (ha : ∀ t ≥ 0, 0 ≤ a t) (hab : ∀ t ≥ 0, 0 ≤ a t + 2 * t * a' t)
    (hda : ∀ t ≥ 0, HasDerivAt a (a' t) t)
    (hs : ContDiff ℝ ∞ (fun y => a (∑ I, (w I * v y I) ^ 2))) :
    (∫ y, a (∑ I, (w I * v y I) ^ 2) * (lam * ∑ I, (w I * v y I) ^ 2) ∂gibbsLaw W) ≤
      ∫ y, ∑ I, a (∑ J, (w J * v y J) ^ 2) * (w I ^ 2 * v y I) *
        hsOperator W v y I ∂gibbsLaw W := by
  let := hP
  let μ := gibbsLaw W
  let Q (y : X → ℝ) : ℝ := ∑ I, (w I * v y I) ^ 2
  let z (y : X → ℝ) (I : Fin k → X) := a (Q y) * (w I ^ 2 * v y I)
  have hQ : ContDiff ℝ ∞ Q :=
    ContDiff.sum fun I _ => (contDiff_const.mul (smooth_component hv I)).pow 2
  have hQ₀ (y) : 0 ≤ Q y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change ContDiff ℝ ∞ (a ∘ Q) at hs
  have hz : ContDiff ℝ ∞ z :=
    (contDiff_pi).mpr fun I => hs.mul (contDiff_const.mul (smooth_component hv I))
  rw [show (fun y => ∑ I, a (∑ J, (w J * v y J) ^ 2) * (w I ^ 2 * v y I) *
      hsOperator W v y I) = (fun y => ∑ I, z y I * hsOperator W v y I) from rfl,
    hs_pair_eq hP hW hz hv hc]
  have hi₀ : Integrable (fun y => a (Q y) * (lam * Q y)) μ := by
    refine (hs.continuous.mul (continuous_const.mul hQ.continuous)).integrable_of_hasCompactSupport ?_
    apply HasCompactSupport.of_support_subset_isCompact hc.isCompact
    intro y hy
    by_contra hn
    have he : v y = 0 := image_eq_zero_of_notMem_tsupport hn
    exact hy (by simp [Q, he])
  have hiH : Integrable (fun y => ∑ I, z y I * (∑ j, ∑ x,
      sitePartial (I j) (sitePartial x W) y * v y (Function.update I j x))) μ := by
    apply integrable_finsetSum
    intro I _
    refine ((smooth_component hz I).continuous.mul (continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun x _ =>
        (contDiff_sitePartial (I j) (contDiff_sitePartial x hW)).continuous.mul
          (smooth_component hv (Function.update I j x)).continuous)).integrable_of_hasCompactSupport ?_
    apply HasCompactSupport.of_support_subset_isCompact hc.isCompact
    intro y hy
    by_contra hn
    have he : v y = 0 := image_eq_zero_of_notMem_tsupport hn
    exact hy (by simp [z, he])
  have hess : (∫ y, a (Q y) * (lam * Q y) ∂μ) ≤
      ∫ y, ∑ I, z y I * (∑ j, ∑ x, sitePartial (I j) (sitePartial x W) y *
        v y (Function.update I j x)) ∂μ := by
    refine integral_mono hi₀ hiH fun y => ?_
    simpa only [Q, z, Finset.mul_sum, mul_assoc] using
      mul_le_mul_of_nonneg_left (hH y (v y)) (ha (Q y) (hQ₀ y))
  refine hess.trans (le_add_of_nonneg_left (integral_nonneg fun y => ?_))
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun x _ => ?_
  let V (I : Fin k → X) := w I * v y I
  let D (I : Fin k → X) := w I * sitePartial x (fun z => v z I) y
  have hdQ : sitePartial x Q y = 2 * ∑ I, V I * D I := by
    change sitePartial x (fun z => ∑ I, (w I * v z I) ^ 2) y = _
    rw [hsWb_partial_sum _ _ _ (fun I _ => (contDiff_const.mul (smooth_component hv I)).pow 2),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    have hf := (smooth_component hv I).differentiable (by simp) y
    simp only [sitePartial, sq]
    rw [fderiv_fun_mul (hf.const_mul _) (hf.const_mul _), fderiv_const_mul hf]
    simp only [add_apply, smul_apply, smul_eq_mul, V, D, sitePartial]
    ring
  have hda : sitePartial x (a ∘ Q) y = a' (Q y) * sitePartial x Q y := by
    have hd := (hda _ (hQ₀ y)).comp_hasFDerivAt y (hQ.differentiable (by simp) y).hasFDerivAt
    rw [sitePartial, hd.fderiv]
    rfl
  have hform : (∑ I, sitePartial x (fun z' => z z' I) y *
      sitePartial x (fun z => v z I) y) =
      a (Q y) * (∑ I, D I ^ 2) + 2 * a' (Q y) * (∑ I, V I * D I) ^ 2 := by
    have he (I : Fin k → X) : sitePartial x (fun z' => z z' I) y *
        sitePartial x (fun z => v z I) y =
        a (Q y) * D I ^ 2 + (a' (Q y) * sitePartial x Q y) * (V I * D I) := by
      change sitePartial x (fun z => (a ∘ Q) z * (w I ^ 2 * v z I)) y * _ = _
      rw [hs_sitePartial_mul hs (contDiff_const.mul (smooth_component hv I)),
        hsWb_partial_const_mul _ _ (smooth_component hv I)]
      simp only [hda]
      dsimp [V, D, Function.comp_def]
      ring
    simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, hdQ]
    ring
  rw [hform]
  exact hsWb_radial_nonneg V D _ _ (ha _ (hQ₀ y)) (hab _ (hQ₀ y))

end Phi44.Proofs
