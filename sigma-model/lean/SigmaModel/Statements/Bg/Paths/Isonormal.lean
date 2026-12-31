module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import Mathlib.MeasureTheory.Function.L2Space
public import SigmaModel.Defs.Spins

/-!
# b.isonormal

Theorem G and e.field.past use vector white noise on space-time, independent of
the spherical direction (L496–L504, L8148–L8153). The joint law also gives the
past/future splitting used at L8236.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.Bg

/-- The scalar isonormal family, with its L² linear isometry and zero mean.
Ported from the formalization of the KPZ papers, `lean/KPZ/Proofs/Foundations/Noise/Isonormal.lean:exists_isonormal`
(Apache-2.0, `LICENSE`). Orthogonal families are independent by Mathlib's
`IsGaussianProcess.indepFun_of_covariance_eq_zero`. -/
def GaussianIsometry.Stmt : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H],
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (U : H →ₗᵢ[ℝ] Lp ℝ 2 P),
      IsProbabilityMeasure P ∧ IsGaussianProcess (fun h ω => U h ω) P ∧
      (∀ h, ∫ ω, U h ω ∂P = 0) ∧
      ∀ h h', ∫ ω, U h ω * U h' ω ∂P = inner ℝ h h'

/-- A raw-profile interface for Theorem G. Take a product with `sphUnif n`,
and use `GaussianIsometry.Stmt` on space-time vector L². The normalization
`isProbabilityMeasure_sphUnif` needs `0 < n`. The premises on the profiles are
supplied by e.field.past (L8148–L8153), including bounded nonsmooth tests.
The covariance gives the L² continuity used at L8297. The mixed functional
matches `IsLimitData` in Dynamics.lean. -/
def Isonormal.Stmt : Prop :=
  ∀ n : ℕ, 0 < n →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (E : Ω → Amb n) (W : (ℝ × Amb 2 → ℝ) → Ω → Amb n),
      IsProbabilityMeasure P ∧ Measurable E ∧
      P.map E = (sphUnif n).map Subtype.val ∧
      let Test := {a : ℝ × Amb 2 → ℝ // MemLp a 2 (volume : Measure (ℝ × Amb 2))}
      (∀ a, MemLp a 2 (volume : Measure (ℝ × Amb 2)) →
        Measurable (W a) ∧ MemLp (W a) 2 P ∧ (∫ o, W a o ∂P) = 0) ∧
      IsGaussianProcess (fun a : Test => W a.val) P ∧
      IndepFun E (fun o (a : Test) => W a.val o) P ∧
      (∀ (a b : Test) (v w : Amb n),
        (∫ o, inner ℝ v (W a.val o) * inner ℝ w (W b.val o) ∂P) =
          inner ℝ v w * ∫ z, a.val z * b.val z) ∧
      ∀ (m : ℕ) (a : Fin m → ℝ × Amb 2 → ℝ) (ξ : Fin m → Amb n) (φ : Amb n → ℂ),
        (∀ j, MemLp (a j) 2 (volume : Measure (ℝ × Amb 2))) →
        Measurable φ → (∃ C : ℝ, ∀ z, ‖φ z‖ ≤ C) →
        (∫ o, φ (E o) *
            Complex.exp (Complex.I * ((∑ j, inner ℝ (ξ j) (W (a j) o) : ℝ) : ℂ)) ∂P) =
          (∫ o, φ (E o) ∂P) *
            Complex.exp ((-(1 / 2) * ∑ j, ∑ k,
              inner ℝ (ξ j) (ξ k) * ∫ z, a j z * a k z : ℝ) : ℂ)

/-- Everything that the characteristic functional of `IsLimitData` (L496-L497) says about a given noise.
It holds for each realisation, as needed for the rates (L8243-L8261). -/
def NoiseOfCharFun.Stmt : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
    (E : Ω → Amb n) (W : (ℝ × Amb 2 → ℝ) → Ω → Amb n), Measurable E →
    (∀ a, MemLp a 2 (volume : Measure (ℝ × Amb 2)) → Measurable (W a)) →
    (∀ (m : ℕ) (a : Fin m → ℝ × Amb 2 → ℝ) (ξ : Fin m → Amb n) (φ : Amb n → ℂ),
      (∀ j, MemLp (a j) 2 (volume : Measure (ℝ × Amb 2))) →
      Measurable φ → (∃ C : ℝ, ∀ z, ‖φ z‖ ≤ C) →
      (∫ o, φ (E o) *
          Complex.exp (Complex.I * ((∑ j, inner ℝ (ξ j) (W (a j) o) : ℝ) : ℂ)) ∂P) =
        (∫ o, φ (E o) ∂P) *
          Complex.exp ((-(1 / 2) * ∑ j, ∑ k,
            inner ℝ (ξ j) (ξ k) * ∫ z, a j z * a k z : ℝ) : ℂ)) →
    let Test := {a : ℝ × Amb 2 → ℝ // MemLp a 2 (volume : Measure (ℝ × Amb 2))}
    IsGaussianProcess (fun a : Test => W a.val) P ∧
    IndepFun E (fun o (a : Test) => W a.val o) P ∧
    (∀ a : Test, MemLp (W a.val) 2 P ∧ (∫ o, W a.val o ∂P) = 0) ∧
    (∀ (a b : Test) (v w : Amb n),
      (∫ o, inner ℝ v (W a.val o) * inner ℝ w (W b.val o) ∂P) =
        inner ℝ v w * ∫ z, a.val z * b.val z) ∧
    (∀ (a b : Test) (c : ℝ),
      W (fun z => a.val z + c * b.val z) =ᵐ[P] fun o => W a.val o + c • W b.val o) ∧
    ∀ a b : Test, a.val =ᵐ[volume] b.val → W a.val =ᵐ[P] W b.val

end SigmaModel.Bg
