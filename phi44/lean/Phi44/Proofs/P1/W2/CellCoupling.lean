module

public import Phi44.Proofs.P1.W2.ComplexCoupling
import Phi44.Proofs.P1.W2.CellIntegral

/-! Theorem C applied to cell-integrated complex weights (paper lines 3381–3387). -/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.W2

local notation "X" => Fin 4 → ℝ

private def supportedReal (S : Finset Site) (a : Site → ℝ) : Site →₀ ℝ :=
  Finsupp.onFinset S (fun y => if y ∈ S then a y else 0) fun y hy => by
    by_contra hn
    exact hy (ite_eq_right hn)

private theorem sum_supportedReal (S : Finset Site) (a : Site → ℝ) (b : Site → ℂ) :
    (supportedReal S a).sum (fun y r => (r : ℂ) * b y) =
      ∑ y ∈ S, (a y : ℂ) * b y := by
  unfold Finsupp.sum
  trans ∑ y ∈ S, ((supportedReal S a y : ℝ) : ℂ) * b y
  · apply Finset.sum_subset Finsupp.support_onFinset_subset
    intro y _ hy
    change y ∉ (supportedReal S a).support at hy
    simp only [Finsupp.notMem_support_iff.mp hy, Complex.ofReal_zero, zero_mul]
  · apply Finset.sum_congr rfl
    intro y hy
    simp only [supportedReal, Finsupp.onFinset_apply, ite_eq_left hy]

private theorem split_coefficients (S : Finset Site) (a b : Site → ℂ) :
    (∑ y ∈ S, b y * a y) =
      (supportedReal S (fun y => (a y).re)).sum (fun y r => (r : ℂ) * b y) +
      Complex.I * (supportedReal S (fun y => (a y).im)).sum (fun y r => (r : ℂ) * b y) := by
  simp only [sum_supportedReal, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  calc
    b y * a y = b y * ((a y).re + Complex.I * (a y).im) := by rw [mul_comm Complex.I, Complex.re_add_im]
    _ = _ := by ring

/-- A single coupling controls every integrable compactly supported complex
weight on the rescaled lattice field. Its spectral test is the Fourier
integral with the fractional-part phase of paper line 3383. -/
theorem gaussianCoupling_cellIntegral (h : GaussianCouplingBound.Stmt) :
    ∃ g₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ g : ℝ, 0 < g → g ≤ g₀ →
      CriticalObjectsWellDefined g ∧ ∃ P : Measure (Field × Field × Field),
        IsProbabilityMeasure P ∧ IsShiftInvariant P ∧ P.map Prod.fst = criticalLaw g ∧
        IsCenteredGaussianField (P.map fun t => t.2.1)
          (fun x y => (stiffness g)⁻¹ * latticeGreen (x - y)) ∧
        ∀ (R : ℝ) {f : X → ℂ}, Integrable f → HasCompactSupport f →
          (∀ φ : Field, Integrable (fun x => (φ (fun i => ⌊R * x i⌋) : ℂ) * f x)) ∧
          (∫⁻ t, ENNReal.ofReal
            (‖∫ x, ((t.1 - t.2.1) (fun i => ⌊R * x i⌋) : ℂ) * f x‖ ^ 2) ∂P) ≤
          ENNReal.ofReal C * ∫⁻ p in brillouinZone, ENNReal.ofReal
            (‖∫ x, Complex.exp (-(Complex.I * ((∑ i, p i * (R * x i) : ℝ) : ℂ))) *
              Complex.exp (Complex.I * ((∑ i, p i * Int.fract (R * x i) : ℝ) : ℂ)) * f x‖ ^ 2 /
                latticeSymbol p * ((g⁻¹ + Real.log (2 + (euclidNorm p)⁻¹)) ^ 2)⁻¹) := by
  obtain ⟨g₀, hg₀, C, hC, hbound⟩ := gaussianCoupling_complex h
  refine ⟨g₀, hg₀, C, hC, fun g hg hg' => ?_⟩
  obtain ⟨hd, P, hP, hs, hfirst, hfree, hb⟩ := hbound g hg hg'
  refine ⟨hd, P, hP, hs, hfirst, hfree, fun R {f} hf hc => ?_⟩
  obtain ⟨S, a, hfield, hfourier⟩ := exists_cellIntegral R hf hc
  let v := supportedReal S (fun y => (a y).re)
  let w := supportedReal S (fun y => (a y).im)
  have he (φ : Field) : (∫ x, (φ (fun i => ⌊R * x i⌋) : ℂ) * f x) =
      (finsuppPairing v φ : ℂ) + Complex.I * (finsuppPairing w φ : ℂ) := by
    rw [(hfield (fun y => (φ y : ℂ))).2, split_coefficients]
    unfold finsuppPairing Finsupp.sum
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, v, w]
  have hF (p : X) :
      (∫ x, Complex.exp (-(Complex.I * ((∑ i, p i * (R * x i) : ℝ) : ℂ))) *
        Complex.exp (Complex.I * ((∑ i, p i * Int.fract (R * x i) : ℝ) : ℂ)) * f x) =
      latticeFourier v p + Complex.I * latticeFourier w p := by
    rw [← hfourier p, split_coefficients]
    rfl
  refine ⟨fun φ => (hfield (fun y => (φ y : ℂ))).1, ?_⟩
  simp_rw [he, hF]
  exact hb v w

end Phi44.Proofs.W2
