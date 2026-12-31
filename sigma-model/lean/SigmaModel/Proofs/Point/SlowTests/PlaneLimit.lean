module

public import SigmaModel.Proofs.Point.SlowTests.Moments
public import SigmaModel.Proofs.Point.SlowTests.Transfer
public import SigmaModel.Proofs.Reflection.Limits.Convergence
public import SigmaModel.Proofs.Reflection.Limits.Symmetry

/-! The local plane limit of the slow tests, L7392. -/

public section

open MeasureTheory Filter
open scoped Topology

namespace SigmaModel.PointSlow

open ModelClosable

variable {n : ℕ} {β : ℝ} {μ : Measure (Config (Site 0 0) n)} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private theorem moment_limit (hμ : IsPlaneLimit β μ) (F : LocalFun (Site 0 0) n)
    (φ : ℂ → ℝ) (hφ : Continuous φ) :
    Tendsto (fun R : ℕ => ∫ q, φ (F.val (q ∘ toTorus (R + 3)))
      ∂torusLaw β (R + 3) (R + 3) n) atTop (𝓝 (∫ q, φ (F.val q) ∂μ)) :=
  hμ F.sites ⟨fun q => φ (F.toFun (fun x => (q x : Amb n))),
    hφ.comp (F.smooth.continuous.comp (continuous_pi fun x =>
      continuous_subtype_val.comp (continuous_apply x)))⟩

private theorem mean_limit (hμ : IsPlaneLimit β μ) (F : LocalFun (Site 0 0) n) :
    Tendsto (fun R : ℕ => ∫ q, F.val (q ∘ toTorus (R + 3))
      ∂torusLaw β (R + 3) (R + 3) n) atTop (𝓝 (∫ q, F.val q ∂μ)) := by
  have h₁ := moment_limit hμ F Complex.re Complex.continuous_re
  have h₂ := moment_limit hμ F Complex.im Complex.continuous_im
  have hi (R : ℕ) : Integrable (fun q : Config (Site (R + 3) (R + 3)) n =>
      F.val (q ∘ toTorus (R + 3))) (torusLaw β (R + 3) (R + 3) n) :=
    ((continuous_val F).comp (continuous_pi fun x =>
      continuous_apply (toTorus (R + 3) x))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hp := continuous_integrable μ (continuous_val F)
  have hr (R : ℕ) : (∫ q, (F.val (q ∘ toTorus (R + 3))).re
      ∂torusLaw β (R + 3) (R + 3) n) =
      (∫ q, F.val (q ∘ toTorus (R + 3)) ∂torusLaw β (R + 3) (R + 3) n).re :=
    Complex.reCLM.integral_comp_comm (hi R)
  have hm (R : ℕ) : (∫ q, (F.val (q ∘ toTorus (R + 3))).im
      ∂torusLaw β (R + 3) (R + 3) n) =
      (∫ q, F.val (q ∘ toTorus (R + 3)) ∂torusLaw β (R + 3) (R + 3) n).im :=
    Complex.imCLM.integral_comp_comm (hi R)
  have hpr : (∫ q, (F.val q).re ∂μ) = (∫ q, F.val q ∂μ).re :=
    Complex.reCLM.integral_comp_comm hp
  have hpm : (∫ q, (F.val q).im ∂μ) = (∫ q, F.val q ∂μ).im :=
    Complex.imCLM.integral_comp_comm hp
  simp only [hr, hpr] at h₁
  simp only [hm, hpm] at h₂
  have hc₁ := Complex.continuous_ofReal.continuousAt.tendsto.comp h₁
  have hc₂ := Complex.continuous_ofReal.continuousAt.tendsto.comp h₂
  simpa only [Function.comp_apply, Complex.re_add_im] using hc₁.add (hc₂.mul_const Complex.I)

/-- A fixed smooth cylinder's variance converges along the periodic limit. -/
theorem variance_limit (hn : 0 < n) (hμ : IsPlaneLimit β μ) (F : LocalFun (Site 0 0) n) :
    Tendsto (fun R : ℕ => varL2 (torusLaw β (R + 3) (R + 3) n)
      (fun q => F.val (q ∘ toTorus (R + 3)))) atTop (𝓝 (varL2 μ F.val)) := by
  let (R : ℕ) : IsProbabilityMeasure (torusLaw β (R + 3) (R + 3) n) :=
    isProbabilityMeasure_torusLaw hn β _ _
  have hv (R : ℕ) : varL2 (torusLaw β (R + 3) (R + 3) n)
      (fun q => F.val (q ∘ toTorus (R + 3))) =
      (∫ q, ‖F.val (q ∘ toTorus (R + 3))‖ ^ 2 ∂torusLaw β (R + 3) (R + 3) n) -
      ‖∫ q, F.val (q ∘ toTorus (R + 3)) ∂torusLaw β (R + 3) (R + 3) n‖ ^ 2 :=
    variance_moment _ ((continuous_val F).comp
      (continuous_pi fun x => continuous_apply (toTorus (R + 3) x)))
  simp only [hv, variance_moment μ (continuous_val F)]
  exact (moment_limit hμ F (fun z => ‖z‖ ^ 2) (continuous_norm.pow 2)).sub
    ((mean_limit hμ F).norm.pow 2)

omit [IsProbabilityMeasure μ] in
/-- Weak finite-site convergence suffices for convergence of the cylinder energy. -/
theorem energy_limit (hμ : IsPlaneLimit β μ) (F : LocalFun (Site 0 0) n) (v : Sph n) :
    Tendsto (fun R : ℕ => ∫ q, ∑ x ∈ F.sites, ‖F.grad (q ∘ toTorus (R + 3)) x‖ ^ 2
      ∂torusLaw β (R + 3) (R + 3) n) atTop
      (𝓝 (∫ q, ∑ x ∈ F.sites, ‖F.grad q x‖ ^ 2 ∂μ)) := by
  have ht := hμ F.sites (energyTest F v)
  simpa only [← Function.comp_apply (g := toTorus _), energyTest_apply] using ht

/-- The full periodic limit has simultaneous orthogonal symmetry. -/
theorem plane_preserving (hn : 0 < n) (hμ : IsPlaneLimit β μ)
    (A : Amb n ≃ₗᵢ[ℝ] Amb n) : MeasurePreserving (rotConfig A) μ μ := by
  let P : ProbabilityMeasure (Config (Site 0 0) n) := ⟨μ, inferInstance⟩
  exact DyadicPlaneSpinSymmetry.proof n hn β P
    (PlaneLimitAlongDyadic.proof n hn β P hμ) A

end SigmaModel.PointSlow
