module

public import SigmaModel.Proofs.Spin.Divergence.AuxiliaryIdentity
public import SigmaModel.Proofs.Spin.Divergence.WeightedKernels

/-!
# Uniform size of the finite inverse residual

L3354–L3356 and L3364. The chart law is a probability law and the finite
Neumann residual has the stated geometric size.
-/

public section

open MeasureTheory Matrix

namespace SigmaModel.SpinDivergence

open Bg

theorem inverse_residual_bound {I : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (m : I → ℝ) (W f : (I → ℝ) → ℝ)
    (hP : P.PosDef) (hW : ContDiff ℝ 1 W) (hf : Measurable f)
    (A D : ℝ) (s : I → ℝ) (hA : ∀ z, |f z| ≤ A) (hD : ∀ z, |W z| ≤ D)
    (hs : ∀ z i, |coordDeriv i W z| ≤ s i) (J : ℕ) :
    let μ := spinChartLaw P m W
    let K := ∑ i, s i * (Real.pi/2)*Real.sqrt (P i i)
    let ε := (spinInverseStep P m W)^[J+1] f
    IsProbabilityMeasure μ ∧ |∫ z, f z ∂μ| ≤ A ∧
      ∀ z, |ε z - ∫ w, ε w ∂μ| ≤ 2*A*K^(J+1) := by
  intro μ K ε
  have h := GaussianNeumannInverse.proof P m W f A D s J hP
    ((abs_nonneg _).trans (hA 0)) ((abs_nonneg _).trans (hD 0))
    (fun i => (abs_nonneg _).trans (hs 0 i)) hW hD hs hf hA
  let : IsProbabilityMeasure μ := h.1
  have hε : ∀ z, |ε z| ≤ A*K^(J+1) := h.2.2.2.2.1
  have hμ : μ.real Set.univ = 1 := by simp [Measure.real]
  have hmean : |∫ z, f z ∂μ| ≤ A := by
    rw [← Real.norm_eq_abs]
    simpa only [hμ,mul_one] using
      norm_integral_le_of_norm_le_const (f := f) (μ := μ)
        (ae_of_all μ fun z => by simpa [Real.norm_eq_abs] using hA z)
  have hεmean : |∫ z, ε z ∂μ| ≤ A*K^(J+1) := by
    rw [← Real.norm_eq_abs]
    simpa only [hμ,mul_one] using
      norm_integral_le_of_norm_le_const (f := ε) (μ := μ)
        (ae_of_all μ fun z => by simpa [Real.norm_eq_abs] using hε z)
  refine ⟨h.1,hmean,fun z => (abs_sub _ _).trans ?_⟩
  linarith [hε z,hεmean]

end SigmaModel.SpinDivergence
