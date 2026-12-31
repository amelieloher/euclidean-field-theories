module

public import Phi44.Proofs.S12.Metric.MeanInputs
public import Phi44.Proofs.S12.Metric.FieldSize
public import Phi44.Proofs.S12.Metric.Induction
public import Phi44.Proofs.S12.Metric.HessianGrowth

/-!
# Fine-field factors under the joint law

For paper lines 3980 and 3986, the fine marginal transfers the
(S3) moments to the joint measure. The centered transported form
and Hessian error then have localized joint second moments.
-/

open Filter MeasureTheory Finset Matrix Real
open scoped ENNReal ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]
variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {τ : Measure Ω₀}
variable {μ : Measure (TorusField N)}

omit [NeZero N] in
/-- Moments of functions of one coordinate are the moments under
the corresponding marginal of the joint measure. -/
public theorem metric_marginal_second {z : Ω₀ → TorusField N} (hz : Measurable z)
    (hμ : τ.map z = μ) {F : TorusField N → ℝ} (hF : Measurable F) (h : MemLp F 2 μ) :
    MemLp (F ∘ z) 2 τ ∧ lpNorm (F ∘ z) 2 τ = lpNorm F 2 μ := by
  rw [← hμ] at h ⊢
  have hh := eLpNorm_map_measure (μ := τ) (p := 2) hF.aestronglyMeasurable hz.aemeasurable
  exact ⟨(memLp_map_measure_iff hF.aestronglyMeasurable hz.aemeasurable).mp h,
    congrArg ENNReal.toReal hh.symm⟩

/-- The fine form fluctuation has a joint second norm proportional
to the old derivative amplitude, retaining exponential decay. -/
public theorem metric_joint_form_fluctuation [IsProbabilityMeasure μ]
    {r C B E₁ E₂ : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂)
    (Q : TorusField N → Matrix (TorusSite N) (TorusSite N) ℝ)
    (hQ : ∀ x y, Differentiable ℝ (fun φ => Q φ x y))
    (hDer : ∀ φ u x y, |sitePartial u (fun w => Q w x y) φ| ≤
      B * envGrowth r 1 ![u, x, y] (fun w => φ w / 2))
    (hExp : ∀ u : TorusSite N, Integrable (fun φ => exp |φ u|) μ ∧ ∫ φ, exp |φ u| ∂μ ≤ E₁)
    (hExp₂ : ∀ u : TorusSite N, MemLp (fun φ => exp |φ u|) 2 μ ∧
      lpNorm (fun φ => exp |φ u|) 2 μ ≤ E₂)
    {z : Ω₀ → TorusField N} (hz : Measurable z) (hμ : τ.map z = μ) (x y : TorusSite N) :
    let F := fun w => Q (z w) x y - metric_mean_form μ Q x y
    let A := (2 * convexExpMass r * (1 + E₁ * convexExpMass r * convexExpMass (r / 2))) * B
    MemLp F 2 τ ∧ lpNorm F 2 τ ≤
      (A * (coerciveExpMass (r / 8) * (coerciveExpMass (r / 4) * E₂))) *
        exp (-(r / 8) * torusDist x y) := by
  intro F A
  have hsize := (metric_fine_field_size (μ := μ) hr hB hE₁ hC x y
    (fun φ => Q φ x y) (hQ x y) (fun φ u => hDer φ u x y)
    (fun u => (hExp u).1) (fun u => (hExp u).2)).2.1
  have hsite (u : TorusSite N) : MemLp (fun w => exp |z w u|) 2 τ ∧
      lpNorm (fun w => exp |z w u|) 2 τ ≤ E₂ := by
    have hh := metric_marginal_second hz hμ
      (continuous_exp.measurable.comp (continuous_abs.measurable.comp (measurable_pi_apply u)))
      (hExp₂ u).1
    exact ⟨hh.1, hh.2.trans_le (hExp₂ u).2⟩
  have hA : 0 ≤ A := by
    have he := (convexExpMass_pos hr).le
    have he' := (convexExpMass_pos (half_pos hr)).le
    dsimp only [A]
    positivity
  have hFm : AEStronglyMeasurable F τ :=
    (((hQ x y).continuous.measurable.comp hz).sub measurable_const).aestronglyMeasurable
  have hh := metric_joint_fine_entry (ν := τ) (r := r / 4) (A := A) (by positivity)
    hA hE₂ x y z F hFm hsite (fun w => hsize (z w))
  simpa only [show r / 4 / 2 = r / 8 by ring] using hh

/-- The Hessian error also has a localized joint second moment, using
the profile in twice the fine field. -/
public theorem metric_joint_hessian_fluctuation
    {r D A M : ℝ} (hr : 0 < r) (hD : 0 ≤ D) (hA : 0 ≤ A) (hM : 0 ≤ M)
    {V : TorusField N → ℝ} (hV : ContDiff ℝ ∞ V) (P : Matrix (TorusSite N) (TorusSite N) ℝ)
    (hzero : ∀ x y, |hessian V 0 x y - P x y| ≤ A * env r 1 ![x, y])
    (hthird : ∀ φ xs, |derivEntry 3 V φ xs| ≤ D * envGrowth r 1 xs φ)
    (hExp : ∀ u : TorusSite N, MemLp (fun φ => exp (2 * |φ u|)) 2 μ ∧
      lpNorm (fun φ => exp (2 * |φ u|)) 2 μ ≤ M)
    {z : Ω₀ → TorusField N} (hz : Measurable z) (hμ : τ.map z = μ)
    (x y : TorusSite N) :
    let F := fun w => hessian V (z w) x y - P x y
    let K := convexExpMass r * D + A
    MemLp F 2 τ ∧ lpNorm F 2 τ ≤
      (K * (coerciveExpMass (r / 2) * (coerciveExpMass r * M))) * exp (-(r / 2) * torusDist x y) := by
  intro F K
  have hdiff := hV.differentiable_iteratedFDeriv (m := 2)
    (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 2))
  have hcont : Continuous (fun φ => hessian V φ x y) :=
    (hdiff.continuousMultilinear_apply_const (fun i => Pi.single (![x, y] i) (1 : ℝ))).continuous
  have hFm : AEStronglyMeasurable F τ :=
    ((hcont.measurable.comp hz).sub measurable_const).aestronglyMeasurable
  have hK : 0 ≤ K := add_nonneg (mul_nonneg (convexExpMass_pos hr).le hD) hA
  have hsite (u : TorusSite N) : MemLp (fun w => exp |2 * z w u|) 2 τ ∧
      lpNorm (fun w => exp |2 * z w u|) 2 τ ≤ M := by
    have hm : Measurable (fun φ : TorusField N => exp (2 * |φ u|)) :=
      continuous_exp.measurable.comp (measurable_const.mul
        (continuous_abs.measurable.comp (measurable_pi_apply u)))
    have hh := metric_marginal_second hz hμ hm (hExp u).1
    simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact ⟨hh.1, hh.2.trans_le (hExp u).2⟩
  exact metric_joint_fine_entry hr hK hM x y (fun w u => 2 * z w u)
    F hFm hsite (fun w => metric_hessian_growth hr hD hA hV P hzero hthird (z w) x y)

end Phi44.Proofs
