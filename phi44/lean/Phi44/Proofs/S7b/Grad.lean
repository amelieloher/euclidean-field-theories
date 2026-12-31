module

public import Phi44.Proofs.S7b.Grad.Tilt
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! The gradient of a block conditional expectation, as in (e.gradient), lines 1280–1284. -/

open MeasureTheory
open scoped ContDiff Matrix

namespace Phi44.Proofs

private theorem gradient_bounded_add {X : Type} [Fintype X] {f g : (X → ℝ) → ℝ}
    (hf : HasBoundedHigherDerivs f) (hg : HasBoundedHigherDerivs g) :
    HasBoundedHigherDerivs (f + g) := by
  refine ⟨hf.contDiff.add hg.contDiff, fun k hk => ?_⟩
  obtain ⟨C, hC⟩ := hf.bounded k hk
  obtain ⟨D, hD⟩ := hg.bounded k hk
  refine ⟨C + D, fun z => ?_⟩
  rw [iteratedFDeriv_add (hf.contDiff.of_le (by simp)) (hg.contDiff.of_le (by simp))]
  exact (norm_add_le _ _).trans (add_le_add (hC z) (hD z))

private theorem gradient_bounded_sum {X ι : Type} [Fintype X] [Fintype ι]
    {f : ι → (X → ℝ) → ℝ} (hf : ∀ i, HasBoundedHigherDerivs (f i)) :
    HasBoundedHigherDerivs (fun z => ∑ i, f i z) := by
  classical
  have aux (s : Finset ι) : HasBoundedHigherDerivs (∑ i ∈ s, f i) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      refine ⟨contDiff_const, fun k hk => ⟨0, fun z => ?_⟩⟩
      change ‖iteratedFDeriv ℝ k (fun _ : X → ℝ => (0 : ℝ)) z‖ ≤ 0
      rw [iteratedFDeriv_const_of_ne (by omega)]
      simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact gradient_bounded_add (hf i) ih
  have he : (∑ i, f i) = fun z => ∑ i, f i z := by
    funext z
    rw [Finset.sum_apply]
  rw [← he]
  exact aux Finset.univ

private theorem gradient_bounded_half_square {X : Type} [Fintype X] (L : (X → ℝ) →L[ℝ] ℝ) :
    HasBoundedHigherDerivs (fun z => 1 / 2 * (L z) ^ 2) := by
  have hs : ContDiff ℝ ∞ (fun r : ℝ => r ^ 2) := by fun_prop
  have hL : ContDiff ℝ ∞ (fun z => (L z) ^ 2) := hs.comp L.contDiff
  refine ⟨contDiff_const.mul hL, fun k hk => ⟨‖iteratedFDeriv ℝ k
    (fun z => 1 / 2 * (L z) ^ 2) 0‖, fun z => ?_⟩⟩
  have he (r : ℝ) : iteratedFDeriv ℝ k (fun t : ℝ => t ^ 2) r =
      iteratedFDeriv ℝ k (fun t : ℝ => t ^ 2) 0 := by
    apply ContinuousMultilinearMap.ext
    intro v
    simp only [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
    simp only [iteratedDeriv_pow, Nat.sub_eq_zero_of_le hk, pow_zero, mul_one]
  change ‖iteratedFDeriv ℝ k ((1 / 2 : ℝ) • fun z => (L z) ^ 2) z‖ ≤
    ‖iteratedFDeriv ℝ k ((1 / 2 : ℝ) • fun z => (L z) ^ 2) 0‖
  rw [iteratedFDeriv_const_smul_apply (hL.of_le (by simp)).contDiffAt,
    iteratedFDeriv_const_smul_apply (hL.of_le (by simp)).contDiffAt]
  change ‖(1 / 2 : ℝ) • iteratedFDeriv ℝ k ((fun r : ℝ => r ^ 2) ∘ L) z‖ ≤
    ‖(1 / 2 : ℝ) • iteratedFDeriv ℝ k ((fun r : ℝ => r ^ 2) ∘ L) 0‖
  rw [L.iteratedFDeriv_comp_right hs _ (by simp), L.iteratedFDeriv_comp_right hs _ (by simp),
    he (L z), he (L 0)]

private theorem gradient_const_partial {X : Type} [Fintype X] [DecidableEq X]
    (W : (X → ℝ) → ℝ) (a : ℝ) (x : X) :
    sitePartial x (fun z => W z + a) = sitePartial x W := by
  funext z
  rw [sitePartial, fderiv_add_const, ← sitePartial]

private theorem gradient_const_weight {X : Type} [Fintype X]
    (W : (X → ℝ) → ℝ) (a : ℝ) :
    (fun z => Real.exp (-(W z + a))) = fun z => Real.exp (-a) * Real.exp (-W z) := by
  funext z
  rw [neg_add, Real.exp_add, mul_comm]

private theorem gradient_const_law {X : Type} [Fintype X] (W : (X → ℝ) → ℝ) (a : ℝ) :
    gibbsLaw (fun z => W z + a) = gibbsLaw W := by
  unfold gibbsLaw Measure.tilted
  have hw (z : X → ℝ) := congrFun (gradient_const_weight W a) z
  simp_rw [hw, integral_const_mul, mul_div_mul_left _ _ (Real.exp_ne_zero _)]

/-- Specialise the linear tilt to the transpose of the block-average map. -/
public theorem conditionalExpectationGradient_of (h : Phi44.GibbsLaw.TiltGradient.Stmt) :
    Phi44.ConditionalExpectation.Gradient.Stmt := by
  intro b _ N' _ V c hc hV hH J hJ F hF
  classical
  let T := blockAvg b N'
  let W : TorusField (b * N') → ℝ := conditionalPotential b V 0
  let A := Tᵀ
  let a (ψ : TorusField N') := 1 / 2 * ∑ y, ψ y ^ 2
  have he (ψ : TorusField N') : conditionalPotential b V ψ =
      fun z => tiltedPotential W A ψ z + a ψ := by
    funext z
    simp only [conditionalPotential, tiltedPotential, W, A, Matrix.transpose_apply, Pi.zero_apply, sub_zero, a]
    rw [Finset.sum_comm (f := fun x y => z x * T y x * ψ y)]
    have hl (y : TorusSite N') : (∑ x, z x * T y x * ψ y) = (T *ᵥ z) y * ψ y := by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by ring
    simp_rw [hl]
    have hsq : ∑ y, ((T *ᵥ z) y - ψ y) ^ 2 =
        (∑ y, ((T *ᵥ z) y) ^ 2) - 2 * (∑ y, (T *ᵥ z) y * ψ y) + ∑ y, ψ y ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    change V z + 1 / 2 * (∑ y, ((T *ᵥ z) y - ψ y) ^ 2) = _
    rw [hsq]
    ring
  have hW : HasPolyHigherDerivs W := by
    let L (y : TorusSite N') : (TorusField (b * N') →L[ℝ] ℝ) :=
      ∑ x, T y x • ContinuousLinearMap.proj x
    have hL (y : TorusSite N') (z : TorusField (b * N')) : L y z = (T *ᵥ z) y := by
      simp [L, Matrix.mulVec, dotProduct]
    have hb := gradient_bounded_add hV
      (gradient_bounded_sum fun y => gradient_bounded_half_square (L y))
    have hw : W = V + (fun z => ∑ y, 1 / 2 * (L y z) ^ 2) := by
      funext z
      simp only [W, conditionalPotential, Pi.zero_apply, sub_zero, Pi.add_apply, Finset.mul_sum, hL, T]
    rw [hw]
    exact hb.hasPolyHigherDerivs
  have htrans (ψ : TorusField N') : IsTransferMatrix (tiltedPotential W A ψ) A (J ψ) := by
    have ht : IsTransferMatrix (conditionalPotential b V ψ) A (J ψ) := hJ ψ
    rw [he ψ] at ht
    refine ⟨ht.contDiff, ?_, ?_⟩
    · simpa only [gradient_const_law] using ht.memLp
    · simpa only [hsOperator, gradient_const_partial] using ht.equation
  have law (ψ : TorusField N') : conditionalLaw b V ψ = gibbsLaw (tiltedPotential W A ψ) := by
    rw [conditionalLaw, he, gradient_const_law]
  obtain ⟨hd, hi, hs, hp⟩ := h (TorusSite (b * N')) (TorusSite N') W A c hc hW (hH 0) J htrans F hF
  refine ⟨fun ψ => ?_, ?_, ?_, ?_⟩
  · rw [hasGibbsDensity_iff_integrable, he, gradient_const_weight]
    exact (hd ψ).1.const_mul _
  · simpa only [law] using hi
  · simpa only [law] using hs
  · simpa only [law] using hp

end Phi44.Proofs
