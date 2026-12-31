module

public import Phi44Eps.Statements.Foundations.FndB.ForcedEquation
public import Phi44Eps.Proofs.S18A.Frozen.Noise
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One step of the diffusion and of the recursion with a frozen drift, for one path

Paper `paper/phi44eps.tex`, lines 7750–7768: "Subtracting (e.exist.chain) from the equation for `h(t)`". If `u` solves `du = (-u + M(u)) dt + √2 Bᵀ dw`, then
`u(σ) - (e^{-σ} u(0) + (1-e^{-σ}) M(u(0)) + ∫₀^σ e^{-(σ-s)} √2 Bᵀ dw(s)) = ∫₀^σ e^{-(σ-s)} (M(u(s)) - M(u(0))) ds`.
-/

public section

open MeasureTheory Set
open scoped NNReal Matrix

namespace Phi44Eps.Proofs.FrozenDrift

open Reversible Reversible.Wiener

/-- Variation of constants for one real equation `y(t) = y(0) + ∫₀ᵗ (-y + q) + f(t)`. -/
private theorem variation {y q f : ℝ → ℝ} (hy : Continuous y) (hq : Continuous q) (hf : Continuous f) (h : ∀ t, 0 ≤ t → y t = y 0 + (∫ s in (0 : ℝ)..t, (-y s + q s)) + f t) {σ : ℝ}
    (hσ : 0 ≤ σ) : y σ = Real.exp (-σ) * y 0 + (∫ s in (0 : ℝ)..σ, Real.exp (-(σ - s)) * q s) + (f σ - ∫ s in (0 : ℝ)..σ, Real.exp (-(σ - s)) * f s) := by
  have hE : Continuous fun s : ℝ => Real.exp (-(σ - s)) := by fun_prop
  let z (t : ℝ) : ℝ := y 0 + ∫ s in (0 : ℝ)..t, (-y s + q s)
  have hz (t : ℝ) : HasDerivAt z (-y t + q t) t := ((hy.neg.add hq).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _
  have hEd (t : ℝ) : HasDerivAt (fun s : ℝ => Real.exp (-(σ - s))) (Real.exp (-(σ - t))) t := by
    have h1 : HasDerivAt (fun t : ℝ => -(σ - t)) 1 t := by simpa only [neg_neg] using ((hasDerivAt_id' t).const_sub σ).fun_neg
    simpa only [mul_one] using h1.exp
  have hc : Continuous fun s => Real.exp (-(σ - s)) * z s + Real.exp (-(σ - s)) * (-y s + q s) :=
    (hE.mul (continuous_iff_continuousAt.2 fun t => (hz t).continuousAt)).add (hE.mul (hy.neg.add hq))
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := σ) (fun s _ => (hEd s).fun_mul (hz s)) (hc.intervalIntegrable _ _)
  have h2 : ∫ s in (0 : ℝ)..σ, (Real.exp (-(σ - s)) * z s + Real.exp (-(σ - s)) * (-y s + q s)) =
      (∫ s in (0 : ℝ)..σ, Real.exp (-(σ - s)) * q s) - ∫ s in (0 : ℝ)..σ, Real.exp (-(σ - s)) * f s := by
    have i1 : IntervalIntegrable (fun s => Real.exp (-(σ - s)) * q s) volume 0 σ := (hE.mul hq).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun s => Real.exp (-(σ - s)) * f s) volume 0 σ := (hE.mul hf).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub i1 i2]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hσ] at hs
    have h3 := h s hs.1
    simp only [z]
    linear_combination (-Real.exp (-(σ - s))) * h3
  rw [h2] at h1
  have h4 := h σ hσ
  simp only [z, sub_self, neg_zero, Real.exp_zero, one_mul, sub_zero, intervalIntegral.integral_same, add_zero] at h1
  linarith only [h1, h4]

variable {X : Type} [Fintype X]

/-- **One step** (lines 7750–7768), for one path of the noise. -/
theorem path_step {B : Matrix X X ℝ} {M : (X → ℝ) → X → ℝ} (hM : Continuous M) {u : ℝ≥0 → X → ℝ} {w : WienerPath X}
    (h : IsForcedPath (fun _ k => -k + M k) (fun t => √2 • (Bᵀ *ᵥ fun y => w t y)) u) {σ : ℝ} (hσ : 0 ≤ σ) (x : X) :
    u σ.toNNReal x - (Real.exp (-σ) * u 0 x + (1 - Real.exp (-σ)) * M (u 0) x + frozenNoise B σ w x) =
      ∫ s in (0 : ℝ)..σ, Real.exp (-(σ - s)) * (M (u s.toNNReal) x - M (u 0) x) := by
  have hE : Continuous fun s : ℝ => Real.exp (-(σ - s)) := by fun_prop
  have hu : Continuous fun s : ℝ => u s.toNNReal := h.continuous.comp continuous_real_toNNReal
  have hy : Continuous fun s : ℝ => u s.toNNReal x := (continuous_apply x).comp hu
  have hq : Continuous fun s : ℝ => M (u s.toNNReal) x := (continuous_apply x).comp (hM.comp hu)
  let f (t : ℝ) : ℝ := √2 * ∑ y, B y x * (w t.toNNReal y - w 0 y)
  have hf : Continuous f := continuous_const.mul (continuous_finsetSum _ fun y _ => continuous_const.mul (continuous_coord w y))
  have h1 := variation hy hq hf (fun t ht => by
    have h2 := h.integral_eq t.toNNReal x
    rw [Real.coe_toNNReal t ht] at h2
    simp only [Pi.add_apply, Pi.neg_apply] at h2
    rw [h2, Real.toNNReal_zero]
    congr 1
    simp only [f, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_sub, Finset.sum_sub_distrib]) hσ
  have h3 : ∫ s in (0 : ℝ)..σ, Real.exp (-(σ - s)) * f s = √2 * ∑ y, B y x * ∫ s in (0 : ℝ)..σ, Real.exp (-(σ - s)) * (w s.toNNReal y - w 0 y) := by
    have hi (y : X) : IntervalIntegrable (fun s => B y x * (Real.exp (-(σ - s)) * (w s.toNNReal y - w 0 y))) volume 0 σ :=
      (continuous_const.mul (hE.mul (continuous_coord w y))).intervalIntegrable _ _
    simp only [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_finsetSum fun y _ => hi y, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [f, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have h4 : f σ - ∫ s in (0 : ℝ)..σ, Real.exp (-(σ - s)) * f s = frozenNoise B σ w x := by
    rw [h3, frozenNoise, ← mul_sub, ← Finset.sum_sub_distrib]
    simp only [mul_sub]
  have h5 : ∫ s in (0 : ℝ)..σ, Real.exp (-(σ - s)) * M (u 0) x = (1 - Real.exp (-σ)) * M (u 0) x := by
    have hEd (t : ℝ) : HasDerivAt (fun s : ℝ => Real.exp (-(σ - s))) (Real.exp (-(σ - t))) t := by
      have h1 : HasDerivAt (fun t : ℝ => -(σ - t)) 1 t := by simpa only [neg_neg] using ((hasDerivAt_id' t).const_sub σ).fun_neg
      simpa only [mul_one] using h1.exp
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hEd s) (hE.intervalIntegrable _ _)]
    simp
  have i1 : IntervalIntegrable (fun s => Real.exp (-(σ - s)) * M (u s.toNNReal) x) volume 0 σ := (hE.mul hq).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun s => Real.exp (-(σ - s)) * M (u 0) x) volume 0 σ := (hE.mul continuous_const).intervalIntegrable _ _
  simp only [mul_sub]
  rw [intervalIntegral.integral_sub i1 i2, h5, h1, h4, Real.toNNReal_zero]
  ring

end Phi44Eps.Proofs.FrozenDrift
