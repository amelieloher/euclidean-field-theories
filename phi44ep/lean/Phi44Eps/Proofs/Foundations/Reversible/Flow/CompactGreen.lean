module

public import Phi44Eps.Proofs.Foundations.Reversible.Energy.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Unnormalized compact-test Gibbs Green identity

The integration by parts holds against compact tests before the Gibbs density is normalized. This version
also applies to the localized drift.

Background for the finite reversible diffusions (paper `paper/phi44eps.tex`, lines 5673, 6137). Ported from
the formalization of the four-dimensional model, `Phi44/Proofs/S1314/TorusRev`.
-/

public section

open MeasureTheory InnerProductSpace

open scoped Gradient Laplacian

namespace Phi44Eps.Proofs.Reversible.Flow

open Energy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  {Ψ f g : E → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem semigroupWeightedTest_gradient (hΨ : ContDiff ℝ 1 Ψ) (hg : ContDiff ℝ 1 g)
    (x : E) :
    ∇ (fun y => Real.exp (-Ψ y) * g y) x =
      Real.exp (-Ψ x) • ∇ g x - (Real.exp (-Ψ x) * g x) • ∇ Ψ x := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt, map_sub, map_smul, map_smul, toDual_gradient, toDual_gradient]
  have h := ((hΨ.differentiable (by simp) x).hasFDerivAt.neg.exp).mul
    (hg.differentiable (by simp) x).hasFDerivAt
  convert h using 1
  ext u
  simp only [sub_apply, smul_apply, smul_eq_mul, add_apply, neg_apply, Pi.neg_apply]
  ring

omit [CompleteSpace E] in
private theorem semigroupCompactGreen_direction (hΨ : ContDiff ℝ 1 Ψ) (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) (v : E) :
    (∫ x, Real.exp (-Ψ x) * f x * (dd v (dd v g) x - dd v Ψ x * dd v g x)) =
      -(∫ x, Real.exp (-Ψ x) * dd v f x * dd v g x) := by
  let d (x : E) := Real.exp (-Ψ x)
  let q (x : E) := d x * dd v g x
  have hd : ContDiff ℝ 1 d := hΨ.neg.exp
  have hdd := contDiff_dd hg (m := 1) (by norm_num) v
  have hq : ContDiff ℝ 1 q := hd.mul hdd
  have hqc : HasCompactSupport q := (compact_dd hgc v).mul_left
  have hφ : ContDiff ℝ 1 (fun x => f x * q x) := hf.mul hq
  have hφc : HasCompactSupport (fun x => f x * q x) := hqc.mul_left
  have hdq (x : E) : dd v q x = d x * (dd v (dd v g) x - dd v Ψ x * dd v g x) := by
    have h := ((hΨ.differentiable (by simp) x).hasFDerivAt.neg.exp).mul
      ((hdd.differentiable (by simp) x).hasFDerivAt)
    rw [dd, show fderiv ℝ q x = _ from h.fderiv]
    simp only [d, add_apply, smul_apply, smul_eq_mul, neg_apply, dd, Pi.neg_apply]
    ring
  have hp (x : E) : dd v (fun x => f x * q x) x = f x * dd v q x + dd v f x * q x := by
    have h : HasFDerivAt (fun x => f x * q x) _ x :=
      ((hf.differentiable (by simp) x).hasFDerivAt).mul
        ((hq.differentiable (by simp) x).hasFDerivAt)
    rw [dd, h.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, dd]
    ring
  have hi₁ : Integrable (fun x => f x * dd v q x) :=
    (hf.continuous.mul (contDiff_dd hq (m := 0) (by norm_num) v).continuous).integrable_of_hasCompactSupport
      (compact_dd hqc v).mul_left
  have hi₂ : Integrable (fun x => dd v f x * q x) :=
    ((contDiff_dd hf (m := 0) (by norm_num) v).continuous.mul hq.continuous).integrable_of_hasCompactSupport
      hqc.mul_left
  have h := integral_dd_eq_zero hφ hφc v
  simp_rw [hp] at h
  rw [integral_add hi₁ hi₂] at h
  have h₁ (x : E) : f x * dd v q x =
      Real.exp (-Ψ x) * f x * (dd v (dd v g) x - dd v Ψ x * dd v g x) := by
    rw [hdq]
    dsimp only [d]
    ring
  have h₂ (x : E) : dd v f x * q x = Real.exp (-Ψ x) * dd v f x * dd v g x := by
    dsimp only [q, d]
    ring
  simp_rw [h₁, h₂] at h
  linarith only [h]

theorem semigroupCompactGreen (hΨ : ContDiff ℝ 1 Ψ) (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) :
    (∫ x, Real.exp (-Ψ x) * f x * generator Ψ g x) =
      -(∫ x, Real.exp (-Ψ x) * ⟪∇ f x, ∇ g x⟫_ℝ) := by
  let b := stdOrthonormalBasis ℝ E
  let d (x : E) := Real.exp (-Ψ x)
  have hc : Continuous d := Real.continuous_exp.comp hΨ.continuous.neg
  have hg₁ (v : E) := contDiff_dd hg (m := 1) (by norm_num) v
  have hgc₁ (v : E) := compact_dd hgc v
  have hU (i : _) : Integrable (fun x => d x * f x *
      (dd (b i) (dd (b i) g) x - dd (b i) Ψ x * dd (b i) g x)) :=
    ((hc.mul hf.continuous).mul
      ((contDiff_dd (hg₁ (b i)) (m := 0) (by norm_num) (b i)).continuous.sub
      ((contDiff_dd hΨ (m := 0) (by norm_num) (b i)).continuous.mul (hg₁ (b i)).continuous))).integrable_of_hasCompactSupport
      (((compact_dd (hgc₁ (b i)) (b i)).sub (hgc₁ (b i)).mul_left).mul_left)
  have hV (i : _) : Integrable (fun x => d x * (dd (b i) f x * dd (b i) g x)) :=
    (hc.mul ((contDiff_dd hf (m := 0) (by norm_num) (b i)).continuous.mul
      (hg₁ (b i)).continuous)).integrable_of_hasCompactSupport (hgc₁ (b i)).mul_left.mul_left
  have he (x : E) : ⟪∇ f x, ∇ g x⟫_ℝ = ∑ i, dd (b i) f x * dd (b i) g x := by
    rw [← b.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc
      _ = ⟪∇ f x, b i⟫_ℝ * ⟪∇ g x, b i⟫_ℝ :=
        congrArg (fun r : ℝ => ⟪∇ f x, b i⟫_ℝ * r) (real_inner_comm _ _)
      _ = _ := by rw [inner_gradient_dd, inner_gradient_dd]
  simp_rw [generator_eq_sum b Ψ hg, smul_eq_mul, he, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hU i), integral_finsetSum _ (fun i _ => hV i),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    simpa only [mul_assoc] using semigroupCompactGreen_direction hΨ hf hg hgc (b i)

/-- The heat contribution on the weighted test and the drift contribution
combine into the scalar generator acting on the compact test. -/
theorem semigroupCompactGreen_weighted_initial (hΨ : ContDiff ℝ 1 Ψ) (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) :
    -(∫ x, ⟪∇ (fun y => Real.exp (-Ψ y) * g y) x, ∇ f x⟫_ℝ) +
      (∫ x, (Real.exp (-Ψ x) * g x) * -⟪∇ f x, ∇ Ψ x⟫_ℝ) =
        ∫ x, Real.exp (-Ψ x) * f x * generator Ψ g x := by
  let a (x : E) := Real.exp (-Ψ x) * g x
  have hg₁ : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have ha := hΨ.neg.exp.mul hg₁
  have hac : HasCompactSupport a := hgc.mul_left
  have hgradac : HasCompactSupport (∇ a) :=
    (hac.fderiv (𝕜 := ℝ)).comp_left (map_zero (toDual ℝ _).symm)
  have hfcont := (contDiff_gradient hf (m := 0) (by simp)).continuous
  have hΨcont := (contDiff_gradient hΨ (m := 0) (by simp)).continuous
  have h₁ : Integrable (fun x => ⟪∇ a x, ∇ f x⟫_ℝ) :=
    ((contDiff_gradient ha (m := 0) (by simp)).continuous.inner hfcont).integrable_of_hasCompactSupport
      (hgradac.mono fun x hx hx₀ => hx (by simp [hx₀]))
  have h₂ : Integrable (fun x => a x * -⟪∇ f x, ∇ Ψ x⟫_ℝ) :=
    (ha.continuous.mul (hfcont.inner hΨcont).neg).integrable_of_hasCompactSupport hac.mul_right
  change -(∫ x, ⟪∇ a x, ∇ f x⟫_ℝ) + (∫ x, a x * -⟪∇ f x, ∇ Ψ x⟫_ℝ) = _
  have hsum : (∫ x, -⟪∇ a x, ∇ f x⟫_ℝ + a x * -⟪∇ f x, ∇ Ψ x⟫_ℝ) =
      (∫ x, -⟪∇ a x, ∇ f x⟫_ℝ) + ∫ x, a x * -⟪∇ f x, ∇ Ψ x⟫_ℝ :=
    integral_add h₁.neg h₂
  rw [← integral_neg, ← hsum, semigroupCompactGreen hΨ hf hg hgc, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only [a]
  rw [semigroupWeightedTest_gradient hΨ (hg.of_le (by norm_num)), inner_sub_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_comm (∇ Ψ x), real_inner_comm (∇ g x)]
  ring

end Phi44Eps.Proofs.Reversible.Flow
