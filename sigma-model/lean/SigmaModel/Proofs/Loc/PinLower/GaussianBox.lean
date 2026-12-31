module

public import SigmaModel.Proofs.Bg.Gauss.Measure.CoordinateTail
public import SigmaModel.Proofs.Bg.Gauss.Measure.Density
public import SigmaModel.Proofs.Bg.Gauss.Measure.Quadratic
public import SigmaModel.Proofs.Bg.Gauss2.Pinned.Integral
public import Mathlib.Analysis.Matrix.Order

/-! Gaussian coordinate boxes for LocPinLower, L3170–L3177. -/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped Matrix ENNReal Kronecker

namespace SigmaModel.LocPin

theorem gaussian_box_integral {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (hA : A.PosDef) {V r ε : ℝ}
    (hV : 0 < V) (hr : 0 ≤ r) (hd : ∀ i, (A⁻¹) i i ≤ V)
    (he : 2 * (Fintype.card I : ℝ) * Real.exp (-(r ^ 2) / (2 * V)) ≤ ε)
    (hε : 0 ≤ ε) :
    let f (z : I → ℝ) := Real.exp (-(z ⬝ᵥ (A *ᵥ z)) / 2)
    let B : Set (I → ℝ) := {z | ∀ i, |z i| < r}
    (1 - ε) * (∫ z, f z) ≤ ∫ z in B, f z := by
  intro f B
  let μ := Bg.gaussianCoords 0 A⁻¹
  let k := (Real.sqrt (A⁻¹).det * (2 * Real.pi) ^ ((Fintype.card I : ℝ) / 2))⁻¹
  have hk : 0 < k := by dsimp [k]; positivity [hA.inv.det_pos]
  have hm : μ = volume.withDensity (fun z => ENNReal.ofReal (k * f z)) := by
    simpa only [μ, k, f, Matrix.nonsing_inv_nonsing_inv _
      (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), sub_zero] using
        Bg.GaussianDensity.proof 0 A⁻¹ hA.inv
  have hB : MeasurableSet B := by
    have heq : B = ⋂ i : I, {z : I → ℝ | |z i| < r} := by ext z; simp [B]
    rw [heq]
    exact MeasurableSet.iInter fun i =>
      (isOpen_lt (continuous_abs.comp (continuous_apply i)) continuous_const).measurableSet
  have hf : Integrable f := by
    have h := (Bg.GaussianQuadraticIntegral.proof A 0 hA).1
    simpa only [f, zero_dotProduct, add_zero] using h
  have hf0 (z : I → ℝ) : 0 ≤ f z := (Real.exp_pos _).le
  have hν : IsProbabilityMeasure μ := by
    unfold μ Bg.gaussianCoords
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have ht := Bg.GaussianCoordinateTail.proof A⁻¹ V r hA.inv.posSemidef hV hr hd
  have hbad : μ Bᶜ ≤ ENNReal.ofReal ε := by
    unfold μ Bg.gaussianCoords
    rw [Measure.map_apply (by fun_prop) hB.compl]
    apply le_trans _ (ENNReal.ofReal_le_ofReal he)
    have heq : WithLp.ofLp ⁻¹' Bᶜ =
        {x : EuclideanSpace ℝ I | ∃ i, r ≤ |x i|} := by
      ext z
      simp [B, not_lt]
    rwa [heq]
  have hprob : 1 - ε ≤ (μ B).toReal := by
    have hfin : μ B ≠ ⊤ := measure_ne_top _ _
    have hfin' : μ Bᶜ ≠ ⊤ := measure_ne_top _ _
    have hsum : μ B + μ Bᶜ = 1 := by rw [measure_add_measure_compl hB, measure_univ]
    have h := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add hfin hfin', ENNReal.toReal_one] at h
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad
    rw [ENNReal.toReal_ofReal hε] at hh
    linarith
  have hmass (S : Set (I → ℝ)) (hS : MeasurableSet S) :
      (μ S).toReal = k * ∫ z in S, f z := by
    rw [hm, withDensity_apply _ hS, ← ofReal_integral_eq_lintegral_ofReal
      ((hf.const_mul k).restrict) (ae_of_all _ fun z => mul_nonneg hk.le (hf0 z)),
      ENNReal.toReal_ofReal (integral_nonneg fun z => mul_nonneg hk.le (hf0 z)),
      integral_const_mul]
  have hu := hmass Set.univ MeasurableSet.univ
  rw [measure_univ, ENNReal.toReal_one, Measure.restrict_univ] at hu
  have hmul := hmass B hB
  apply (le_of_mul_le_mul_left _ hk)
  rw [← mul_assoc, mul_comm k (1 - ε), mul_assoc, ← hu, mul_one, ← hmul]
  exact hprob

end SigmaModel.LocPin
