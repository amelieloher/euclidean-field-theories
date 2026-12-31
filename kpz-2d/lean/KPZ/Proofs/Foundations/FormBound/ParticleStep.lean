module

public import KPZ.Proofs.Foundations.FormBound.HeatRepresentation
import KPZ.Proofs.Foundations.FormBound.SymmetricStep
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# A potential-weighted half step in particle space

In the particle coordinates of the form bound, the free half step of time
t / 2 gives the estimate for the multiplier 1 + t * V on a smooth compact test.
-/

open MeasureTheory
open KPZ.Ehrhard (shiftAverage)
open KPZ.Ehrhard.Gaussian (coordinateDerivative)

namespace KPZ.Foundations.FormBound

/-- The potential-weighted free half step in the coordinates of the Feynman–Kac kernel. -/
public theorem particle_half_step_weighted_sq {n : ℕ} {V : (Fin n → Plane) → ℝ}
    (hV : Measurable V) {K Λ : ℝ} (hK : ∀ x, |V x| ≤ K) (hΛ : 0 ≤ Λ)
    (hform : ∀ f : (Fin n → Plane) → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      (∫ x, V x * f x ^ 2) ≤ Λ * (∫ x, f x ^ 2) +
        (∫ x, ∑ i, ∑ j : Fin 2,
          (fderiv ℝ f x (Pi.single i (EuclideanSpace.single j (1 : ℝ)))) ^ 2) / 2)
    {f : (Fin n → Plane) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f)
    {t : ℝ} (ht : 0 < t) :
    let u (x : Fin n → Plane) := ∫ y, (∏ i, heatKernel (t / 2) (y i - x i)) * f y
    (∫ x, u x ^ 2) + t * (∫ x, V x * u x ^ 2) ≤ (1 + t * Λ) * ∫ x, f x ^ 2 := by
  let e := flatten n
  let W := V ∘ e.symm
  let F := f ∘ e.symm
  have heq (G : (Fin (n * 2) → ℝ) → ℝ) : ∫ x, G (e x) = ∫ z, G z :=
    (flatten_preserving n).integral_comp e.toHomeomorph.toMeasurableEquiv.measurableEmbedding G
  have hW : Measurable W := hV.comp e.symm.continuous.measurable
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := hf.comp e.symm.contDiff
  have hFs : HasCompactSupport F := hs.comp_homeomorph e.symm.toHomeomorph
  have htest (g : (Fin (n * 2) → ℝ) → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
      (hgs : HasCompactSupport g) :
      (∫ z, W z * g z ^ 2) ≤ Λ * (∫ z, g z ^ 2) +
        (∫ z, ∑ i, (coordinateDerivative g i z) ^ 2) / 2 := by
    let G := g ∘ e
    have hG : ContDiff ℝ (⊤ : ℕ∞) G := hg.comp e.contDiff
    have hGs : HasCompactSupport G := hgs.comp_homeomorph e.toHomeomorph
    have hpot := heq (fun z => W z * g z ^ 2)
    simp only [W, Function.comp_apply, e.symm_apply_apply] at hpot
    have hval := heq (fun z => g z ^ 2)
    have hgrad := heq (fun z => ∑ i, (coordinateDerivative g i z) ^ 2)
    change (∫ x, ∑ i, (coordinateDerivative g i (flatten n x)) ^ 2) =
      (∫ z, ∑ i, (coordinateDerivative g i z) ^ 2) at hgrad
    simp_rw [← particle_gradient_sq_comp_flatten (hg.differentiable (by simp))] at hgrad
    change (∫ x, V x * G x ^ 2) = (∫ z, W z * g z ^ 2) at hpot
    rw [← hpot, ← hval, ← hgrad]
    exact hform G hG hGs
  have h := half_step_weighted_sq hW (fun z => hK (e.symm z)) hΛ htest hF hFs ht
  dsimp only at h
  let u (x : Fin n → Plane) := ∫ y, (∏ i, heatKernel (t / 2) (y i - x i)) * f y
  let U (z : Fin (n * 2) → ℝ) := shiftAverage F z (Real.sqrt (t / 2))
  have hu (x : Fin n → Plane) : u x = U (e x) :=
    particle_heat_integral_eq_shiftAverage f hf.continuous.measurable x (by positivity)
  have hval := heq (fun z => U z ^ 2)
  have hpot := heq (fun z => W z * U z ^ 2)
  simp only [W, Function.comp_apply, e.symm_apply_apply] at hpot
  have hinit := heq (fun z => F z ^ 2)
  simp only [F, Function.comp_apply, e.symm_apply_apply] at hinit
  change (∫ x, u x ^ 2) + t * (∫ x, V x * u x ^ 2) ≤ (1 + t * Λ) * ∫ x, f x ^ 2
  simp_rw [hu]
  rw [hval, hpot, hinit]
  exact h

end KPZ.Foundations.FormBound
