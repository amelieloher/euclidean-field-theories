module

public import Phi44Eps.Proofs.Foundations.Reversible.Energy.Calculus
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-!
# The scalar Gibbs form on compact tests

The integration by parts for the generator and the Gibbs law, with integrability of the density and without a
strictly positive lower bound of the curvature.

Background for the finite reversible diffusions (paper `paper/phi44eps.tex`, lines 5673, 6137). Ported from
the formalization of the four-dimensional model, `Phi44/Proofs/S1314/TorusRev`.
-/

public section

open MeasureTheory InnerProductSpace Filter
open scoped Gradient Laplacian

namespace Phi44Eps.Proofs.Reversible.Flow

open Energy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ψ : E → ℝ}

private theorem semigroupGeneratorDirectional (hΨ : ContDiff ℝ 1 Ψ)
    (hZ : Integrable (fun x => Real.exp (-Ψ x))) {f g : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) (hfc : HasCompactSupport f) (v : E) :
    (∫ x, g x * (dd v (dd v f) x - dd v Ψ x * dd v f x) ∂gibbs Ψ) =
      -(∫ x, dd v g x * dd v f x ∂gibbs Ψ) := by
  let : IsProbabilityMeasure (gibbs Ψ) := isProbabilityMeasure_tilted hZ
  have hf₁ := contDiff_dd hf (m := 1) (by norm_num) v
  have hfc₁ := compact_dd hfc v
  let φ (x : E) := g x * dd v f x
  have hφ : ContDiff ℝ 1 φ := hg.mul hf₁
  have hφc : HasCompactSupport φ := hfc₁.mul_left
  have he (x : E) : dd v φ x = dd v g x * dd v f x + g x * dd v (dd v f) x := by
    have h : HasFDerivAt φ _ x := ((hg.differentiable (by simp) x).hasFDerivAt.mul
      (hf₁.differentiable (by simp) x).hasFDerivAt)
    rw [dd, h.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, dd]
    ring
  have h₁ : Integrable (fun x => dd v g x * dd v f x) (gibbs Ψ) :=
    ((contDiff_dd hg (m := 0) (by norm_num) v).continuous.mul hf₁.continuous).integrable_of_hasCompactSupport hfc₁.mul_left
  have h₂ : Integrable (fun x => g x * dd v (dd v f) x) (gibbs Ψ) :=
    (hg.continuous.mul (contDiff_dd hf₁ (m := 0) (by norm_num) v).continuous).integrable_of_hasCompactSupport (compact_dd hfc₁ v).mul_left
  have h₃ : Integrable (fun x => g x * (dd v Ψ x * dd v f x)) (gibbs Ψ) :=
    (hg.continuous.mul ((contDiff_dd hΨ (m := 0) (by norm_num) v).continuous.mul hf₁.continuous)).integrable_of_hasCompactSupport hfc₁.mul_left.mul_left
  have h := integral_dd_gibbs hΨ hφ hφc v
  have hr (x : E) : dd v Ψ x * φ x = g x * (dd v Ψ x * dd v f x) := by dsimp [φ]; ring
  rw [integral_congr_ae (ae_of_all _ he), integral_congr_ae (ae_of_all _ hr),
    integral_add h₁ h₂] at h
  simp_rw [mul_sub]
  rw [integral_sub h₂ h₃]
  linarith only [h]

/-- The nonpositive scalar generator has Dirichlet form
`∫ ⟪∂g,∂f⟫ dμ` on compactly supported smooth tests. -/
theorem conditionalDerivativeFlow_generatorForm (hΨ : ContDiff ℝ 1 Ψ)
    (hZ : Integrable (fun x => Real.exp (-Ψ x))) {f g : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) (hfc : HasCompactSupport f) :
    Integrable (fun x => g x * generator Ψ f x) (gibbs Ψ) ∧
    Integrable (fun x => ⟪∇ g x, ∇ f x⟫_ℝ) (gibbs Ψ) ∧
    (∫ x, g x * generator Ψ f x ∂gibbs Ψ) = -(∫ x, ⟪∇ g x, ∇ f x⟫_ℝ ∂gibbs Ψ) := by
  let : IsProbabilityMeasure (gibbs Ψ) := isProbabilityMeasure_tilted hZ
  let b := stdOrthonormalBasis ℝ E
  have hsc (v : E) : Continuous (dd v (dd v f)) :=
    (contDiff_dd (contDiff_dd hf (m := 1) (by norm_num) v) (m := 0) (by norm_num) v).continuous
  have hdf (v : E) : Continuous (dd v f) := (contDiff_dd hf (m := 0) (by norm_num) v).continuous
  have hΨv (v : E) : Continuous (dd v Ψ) := (contDiff_dd hΨ (m := 0) (by norm_num) v).continuous
  have hcontf : Continuous (∇ f) := (contDiff_gradient hf (m := 0) (by norm_num)).continuous
  have hcontg : Continuous (∇ g) := (contDiff_gradient hg (m := 0) (by norm_num)).continuous
  have hfgradc : HasCompactSupport (∇ f) :=
    (hfc.fderiv (𝕜 := ℝ)).comp_left (map_zero (toDual ℝ E).symm)
  refine ⟨(hg.continuous.mul (continuous_generator hΨ hf)).integrable_of_hasCompactSupport
    (compact_generator Ψ hfc).mul_left,
    (hcontg.inner hcontf).integrable_of_hasCompactSupport
      (hfgradc.mono fun x hx h => hx (by simp [h])), ?_⟩
  have hinner (x : E) : ⟪∇ g x, ∇ f x⟫_ℝ = ∑ i, dd (b i) g x * dd (b i) f x := by
    rw [← b.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_gradient_dd, real_inner_comm (∇ f x) (b i), inner_gradient_dd]
  have h₁ (i) : Integrable (fun x => dd (b i) g x * dd (b i) f x) (gibbs Ψ) :=
    ((contDiff_dd hg (m := 0) (by norm_num) (b i)).continuous.mul (hdf (b i))).integrable_of_hasCompactSupport (compact_dd hfc (b i)).mul_left
  have h₂ (i) : Integrable (fun x => g x * (dd (b i) (dd (b i) f) x -
      dd (b i) Ψ x * dd (b i) f x)) (gibbs Ψ) :=
    (hg.continuous.mul ((hsc (b i)).sub ((hΨv (b i)).mul (hdf (b i))))).integrable_of_hasCompactSupport (((compact_dd (compact_dd hfc (b i)) (b i)).sub
        (compact_dd hfc (b i)).mul_left).mul_left)
  simp_rw [generator_eq_sum b Ψ hf, smul_eq_mul, Finset.mul_sum, hinner]
  rw [integral_finsetSum _ (fun i _ => h₂ i), integral_finsetSum _ (fun i _ => h₁ i), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => semigroupGeneratorDirectional hΨ hZ hf hg hfc (b i)

end Phi44Eps.Proofs.Reversible.Flow
