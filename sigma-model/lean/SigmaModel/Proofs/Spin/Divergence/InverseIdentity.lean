module

public import SigmaModel.Proofs.Spin.Divergence.InverseRegularity
public import SigmaModel.Proofs.Spin.Divergence.DensityDivergence
public import SigmaModel.Defs.Spin.Chart

/-!
# Pointwise Neumann divergence identity

L3354–L3356 and L3364. The pointwise identity is obtained from the
finite weak Gaussian inverse, so that no diffusion is required.
-/

public section

open MeasureTheory
open scoped Matrix

namespace SigmaModel.SpinDivergence

open Bg Bg.GaussianInverse

variable {I : Type} [Fintype I] [DecidableEq I]

theorem inverse_pointwise (P : Matrix I I ℝ) (m : I → ℝ)
    (W f : (I → ℝ) → ℝ) (hP : P.PosDef)
    (hW : ContDiff ℝ 2 W) (hf : ContDiff ℝ 1 f)
    (A D : ℝ) (s a : I → ℝ) (H : Matrix I I ℝ)
    (hA : ∀ z, |f z| ≤ A) (hD : ∀ z, |W z| ≤ D)
    (hs : ∀ z i, |coordDeriv i W z| ≤ s i)
    (hH : ∀ z i j, |coordDeriv j (coordDeriv i W) z| ≤ H i j)
    (ha : ∀ z i, |coordDeriv i f z| ≤ a i) (J : ℕ) :
    let μ := spinChartLaw P m W
    let T := spinInverseStep P m W
    let u := fun z i => spinInverse P m W f J z i
    let ε := T^[J + 1] f
    ∀ z, coordDiv (fun z i => gaussianScore m P z i + coordDeriv i W z) u z =
      (f z - ∫ y, f y ∂μ) - (ε z - ∫ y, ε y ∂μ) := by
  intro μ T u ε
  have hu := spin_inverse_cOne P m W f hP hW hf A D s a H hA hD hs hH ha J
  have hε := (GaussianNeumannEnvelope.proof P m W f a s H hP hW hf hs hH ha (J+1)).1
  have hInv := GaussianNeumannInverse.proof P m W f A D s J hP
    ((abs_nonneg _).trans (hA 0)) ((abs_nonneg _).trans (hD 0))
    (fun i => (abs_nonneg _).trans (hs 0 i)) (hW.of_le (by decide)) hD hs
    hf.continuous.measurable hA
  have hZ : 0 < ∫ z, Real.exp (-W z) ∂gaussianCoords m P := by
    have hi : Integrable (fun z => Real.exp (-W z)) (gaussianCoords m P) :=
      Integrable.of_bound (Real.continuous_exp.comp hW.continuous.neg).aestronglyMeasurable
        (Real.exp D)
        (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr ((neg_le_abs _).trans (hD z)))
    exact integral_pos_iff_support_of_nonneg (fun z => (Real.exp_pos _).le) hi |>.mpr
      (by simp [Function.support, Real.exp_ne_zero])
  exact tilted_divergence_of_weak P m hP W (hW.of_le (by decide)) u
    (contDiff_pi.mp hu) _ ((hf.continuous.sub continuous_const).sub
      (hε.continuous.sub continuous_const)) hZ
    (fun φ hφ => (hInv.2.2.2.2.2.2 φ hφ).2.2)

end SigmaModel.SpinDivergence
