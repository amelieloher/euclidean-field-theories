module

public import YMFlow.M2.Proofs.GaussEquation.GenV
public import YMFlow.M1.Statements.Compare
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import YMFlow.M1.Statements.Facts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import YMFlow.M1.Statements.Gauss
public import Mathlib.Analysis.Matrix.Order
public import YMFlow.Paper.Defs.S9
public import YMFlow.Lib.Taylor.Taylor02
public import YMFlow.Lib.Taylor.Taylor09
public import YMFlow.Lib.Taylor.Taylor12

/-!
# x.gaussequation, helper: the interpolated gradient `Gh` of a `C²` function is `C¹`

For `h` of class `C²` with polynomial bounds, `G1 h (Lam N L e) = ∂_e h = Lam e ∘ Dh` is `C¹` with polynomial bounds, and the
interpolated gradient `Gh μ h J T e = ∫_0^1 E[∂_e h(X_θ)] dθ` (M1 `Gh`) is `C¹`: its derivative is
`∫_0^1 E[θ D(∂_e h)(X_θ)] dθ`, continuous in `A`, with polynomial bounds.
-/

@[expose] public section

noncomputable section

open YMFlow MeasureTheory ProbabilityTheory Set
open scoped Interval

namespace YMFlow.M2.Proofs.GaussEquation

section Generic

variable {W V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- `P ↦ Λ (Dh(P))`; for `Λ = Lam e` this is the gradient `∂_e h`. -/
def G1 (h : W → ℝ) (Λ : (W →L[ℝ] ℝ) →L[ℝ] V) : W → V := fun P => Λ (fderiv ℝ h P)

variable {h : W → ℝ} {C : ℝ} {q : ℕ} {Λ : (W →L[ℝ] ℝ) →L[ℝ] V}

theorem contDiff_G1 (hh : ContDiff ℝ 2 h) : ContDiff ℝ 1 (G1 h Λ) :=
  Λ.contDiff.comp (hh.fderiv_right (m := 1) (by norm_num))

theorem hasFDerivAt_G1 (hh : ContDiff ℝ 2 h) (P : W) :
    HasFDerivAt (G1 h Λ) (Λ.comp (fderiv ℝ (fderiv ℝ h) P)) P := by
  have hdd : DifferentiableAt ℝ (fderiv ℝ h) P :=
    ((hh.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) P
  exact Λ.hasFDerivAt.comp P hdd.hasFDerivAt

theorem fderiv_G1 (hh : ContDiff ℝ 2 h) (P : W) :
    fderiv ℝ (G1 h Λ) P = Λ.comp (fderiv ℝ (fderiv ℝ h) P) :=
  (hasFDerivAt_G1 hh P).fderiv

theorem PB_G1 {k : ℝ} (hk0 : 0 ≤ k) (hk : ∀ φ, ‖Λ φ‖ ≤ k * ‖φ‖) (h1 : Lib.Taylor.PB (fderiv ℝ h) C q) :
    Lib.Taylor.PB (G1 h Λ) (k * C) q := fun P => by
  calc ‖G1 h Λ P‖ ≤ k * ‖fderiv ℝ h P‖ := hk _
    _ ≤ k * (C * (1 + ‖P‖) ^ q) := mul_le_mul_of_nonneg_left (h1 P) hk0
    _ = k * C * (1 + ‖P‖) ^ q := by ring

theorem PB_fderiv_G1 {k : ℝ} (hk0 : 0 ≤ k) (hk : ∀ φ, ‖Λ φ‖ ≤ k * ‖φ‖) (hh : ContDiff ℝ 2 h)
    (h2 : Lib.Taylor.PB2 h C q) (hC : 0 ≤ C) : Lib.Taylor.PB (fderiv ℝ (G1 h Λ)) (k * C) q := fun P => by
  rw [fderiv_G1 hh P]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  rw [ContinuousLinearMap.comp_apply]
  refine (hk _).trans ?_
  have hD : ‖fderiv ℝ (fderiv ℝ h) P u‖ ≤ C * (1 + ‖P‖) ^ q * ‖u‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have := h2 P u v
    calc ‖fderiv ℝ (fderiv ℝ h) P u v‖ ≤ C * ‖u‖ * ‖v‖ * (1 + ‖P‖) ^ q := this
      _ = C * (1 + ‖P‖) ^ q * ‖u‖ * ‖v‖ := by ring
  calc k * ‖fderiv ℝ (fderiv ℝ h) P u‖ ≤ k * (C * (1 + ‖P‖) ^ q * ‖u‖) :=
        mul_le_mul_of_nonneg_left hD hk0
    _ = k * C * (1 + ‖P‖) ^ q * ‖u‖ := by ring

theorem continuous_fderiv_G1 (hh : ContDiff ℝ 2 h) : Continuous (fderiv ℝ (G1 h Λ)) :=
  (contDiff_G1 hh).continuous_fderiv one_ne_zero

end Generic

variable {N : ℕ} {L : ℕ+} {ι : Type} [Fintype ι]
variable {h : Field (Torus L) (Lie N) → ℝ} {C : ℝ} {q : ℕ}

theorem kLam_nonneg (e : Link (Torus L)) : 0 ≤ Lib.Taylor.kLam N L e :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem coordGrad_eq_G1 (hh : ContDiff ℝ 2 h) (P : Field (Torus L) (Lie N)) (e : Link (Torus L)) :
    coordGrad h P e = G1 h (Lib.Taylor.Lam N L e) P :=
  Lib.Taylor.coordGrad_eq_Lam ((hh.differentiable (by norm_num)) P) e

omit [Fintype ι] in
/-- `Gh` written with `G1`. -/
theorem Gh_eq (μ : Measure (EuclideanSpace ℝ ι)) (hh : ContDiff ℝ 2 h)
    (J : Field (Torus L) (Lie N)) (T : EuclideanSpace ℝ ι →L[ℝ] Field (Torus L) (Lie N))
    (e : Link (Torus L)) :
    Lib.Taylor.Gh μ h J T e = fun A => ∫ θ in (0 : ℝ)..1, ∫ x, G1 h (Lib.Taylor.Lam N L e) (Lib.Taylor.XX A J T θ x) ∂μ := by
  funext A
  unfold Lib.Taylor.Gh
  simp_rw [coordGrad_eq_G1 hh]

/-- The derivative of `Gh` in `A`. -/
theorem hasFDerivAt_Gh' (μ : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ] (hh : ContDiff ℝ 2 h)
    (h1 : Lib.Taylor.PB (fderiv ℝ h) C q) (h2 : Lib.Taylor.PB2 h C q) (hC : 0 ≤ C) (J : Field (Torus L) (Lie N))
    (T : EuclideanSpace ℝ ι →L[ℝ] Field (Torus L) (Lie N)) (e : Link (Torus L))
    (A0 : Field (Torus L) (Lie N)) :
    HasFDerivAt (Lib.Taylor.Gh μ h J T e)
      (∫ θ in (0 : ℝ)..1, ∫ x, θ • fderiv ℝ (G1 h (Lib.Taylor.Lam N L e)) (Lib.Taylor.XX A0 J T θ x) ∂μ) A0 := by
  rw [Gh_eq μ hh]
  exact hasFDerivAt_gintV μ (contDiff_G1 hh) (PB_G1 (kLam_nonneg e) (Lib.Taylor.norm_Lam_le e) h1) (PB_fderiv_G1 (kLam_nonneg e) (Lib.Taylor.norm_Lam_le e) hh h2 hC) J T A0

/-- `Gh` is `C¹`. -/
theorem contDiff_Gh (μ : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ] (hh : ContDiff ℝ 2 h)
    (h1 : Lib.Taylor.PB (fderiv ℝ h) C q) (h2 : Lib.Taylor.PB2 h C q) (hC : 0 ≤ C) (J : Field (Torus L) (Lie N))
    (T : EuclideanSpace ℝ ι →L[ℝ] Field (Torus L) (Lie N)) (e : Link (Torus L)) :
    ContDiff ℝ 1 (Lib.Taylor.Gh μ h J T e) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun A => (hasFDerivAt_Gh' μ hh h1 h2 hC J T e A).differentiableAt, ?_⟩
  have : fderiv ℝ (Lib.Taylor.Gh μ h J T e) =
      fun A => ∫ θ in (0 : ℝ)..1, ∫ x, θ • fderiv ℝ (G1 h (Lib.Taylor.Lam N L e)) (Lib.Taylor.XX A J T θ x) ∂μ :=
    funext fun A => (hasFDerivAt_Gh' μ hh h1 h2 hC J T e A).fderiv
  rw [this]
  exact continuous_dint_A μ (continuous_fderiv_G1 hh) (PB_fderiv_G1 (kLam_nonneg e) (Lib.Taylor.norm_Lam_le e) hh h2 hC) J T

theorem norm_Gh_le (μ : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ] (hh : ContDiff ℝ 2 h)
    (h1 : Lib.Taylor.PB (fderiv ℝ h) C q) (J : Field (Torus L) (Lie N))
    (T : EuclideanSpace ℝ ι →L[ℝ] Field (Torus L) (Lie N)) (e : Link (Torus L))
    (A : Field (Torus L) (Lie N)) :
    ‖Lib.Taylor.Gh μ h J T e A‖ ≤ Lib.Taylor.kLam N L e * C * (1 + (‖J‖ + ‖T‖)) ^ q * Mq μ q * (1 + ‖A‖) ^ q := by
  rw [Gh_eq μ hh]
  exact norm_iint_le μ (PB_G1 (kLam_nonneg e) (Lib.Taylor.norm_Lam_le e) h1) J T A

theorem norm_fderiv_Gh_le (μ : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ] (hh : ContDiff ℝ 2 h)
    (h1 : Lib.Taylor.PB (fderiv ℝ h) C q) (h2 : Lib.Taylor.PB2 h C q) (hC : 0 ≤ C) (J : Field (Torus L) (Lie N))
    (T : EuclideanSpace ℝ ι →L[ℝ] Field (Torus L) (Lie N)) (e : Link (Torus L))
    (A : Field (Torus L) (Lie N)) :
    ‖fderiv ℝ (Lib.Taylor.Gh μ h J T e) A‖ ≤
      Lib.Taylor.kLam N L e * C * (1 + (‖J‖ + ‖T‖)) ^ q * Mq μ q * (1 + ‖A‖) ^ q := by
  rw [(hasFDerivAt_Gh' μ hh h1 h2 hC J T e A).fderiv]
  exact norm_dint_le μ (PB_fderiv_G1 (kLam_nonneg e) (Lib.Taylor.norm_Lam_le e) hh h2 hC) J T A

end YMFlow.M2.Proofs.GaussEquation
