module

public import SigmaModel.Proofs.Drift.TorusMatch.SampleCongr
public import SigmaModel.Proofs.Drift.TorusMatch.JointSample
public import SigmaModel.Proofs.Drift.TorusMatch.DiagonalTaylor
import all SigmaModel.Proofs.Drift.TorusMatch.AnchorFrame
import all SigmaModel.Proofs.Drift.TorusMatch.SampleCongr
import all SigmaModel.Proofs.Drift.TorusMatch.JointSample

/-!
# Taylor comparison of common and moving-anchor sample polynomials,
L2231–L2236
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical Filter Asymptotics LowExpansionAux
open scoped Topology

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y] {n : ℕ}

omit [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y] in
private theorem moving_legs_smooth (e : Amb n) (v : Y → Amb n) (Z : X → Amb n)
    (o : Y) (a : Leg X Y) : ContDiffAt ℝ 16 (fun g => movingLegs e v Z o g a) 0 := by
  cases a with
  | pole => exact chartSpin_smooth e (v o) 16
  | out y => exact anchorField_smooth e (v o) (v y) 16
  | noise x => exact contDiffAt_const

omit [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y] in
private theorem moving_pole_norm (e : Amb n) (he : ‖e‖ = 1)
    (v : Y → Amb n) (Z : X → Amb n) (o : Y) :
    ‖movingLegs e v Z o 0 Leg.pole‖ = 1 := by
  change ‖chartSpin e (v o) 0‖ = 1
  rw [chartSpin_zero,he]

noncomputable def samplePolynomial (I : FormalInput X Y)
    (φ : ℝ → Leg X Y → Amb n) (y : Y) (g : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 7, g^j * (PowerSeries.coeff j (I.exponentAt y)).eval (φ g)

private theorem sample_polynomial_remainder (I : FormalInput X Y)
    (hM : FormalInput.FieldMass I) (hO : OriginStencils I)
    (φ : ℝ → Leg X Y → Amb n)
    (hφ : ∀ a, ContDiffAt ℝ 16 (fun z => φ z a) 0)
    (he₀ : ‖φ 0 Leg.pole‖ = 1)
    (hframe : ∀ᶠ g : ℝ in 𝓝 0, inner ℝ (φ g Leg.pole) (φ g Leg.pole) = 1 ∧
      ∀ z, inner ℝ (φ g Leg.pole) (φ g (.out z)) = 0) (y : Y) :
    (fun g : ℝ => FormalInput.pathNumerator I (φ g) y g -
      samplePolynomial I φ y g) =O[𝓝 0] (fun g : ℝ => g^7) := by
  let H (t x : ℝ) : ℝ := FormalInput.pathNumerator I (φ x) y t
  have hH : ContDiffAt ℝ (6+1 : ℕ) (Function.uncurry H) (0,0) :=
    (joint_numerator_smooth I hM hO φ hφ he₀ y).of_le (by norm_num)
  have h := diagonal_taylor_remainder hH
  refine h.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [hframe] with g hg
  obtain ⟨he,ht⟩ := hg
  have htaylor := FormalInput.numerator_taylor I (φ g) (finite_field_stencils I) hM hO he ht y
  unfold samplePolynomial
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ 7 := by have := Finset.mem_range.mp hk; omega
  rw [(htaylor.coeff k hk').2]
  unfold H
  ring

/-- Moving the pole to one output site leaves every sample numerator
coefficient through degree six unchanged after the moving substitution. -/
theorem moving_sample_remainder (I : FormalInput X Y)
    (hM : FormalInput.FieldMass I) (hO : OriginStencils I)
    (e : Amb n) (he : ‖e‖ = 1) (v : Y → Amb n)
    (hv : ∀ y, inner ℝ e (v y) = 0) (Z : X → Amb n) (o y : Y) :
    (fun g => samplePolynomial I (fun _ => legValue e v Z) y g -
      samplePolynomial I (movingLegs e v Z o) y g) =O[𝓝 0] (fun g : ℝ => g^7) := by
  have he' : inner ℝ e e = 1 := by simp [he]
  have h₁ := sample_polynomial_remainder I hM hO (fun _ => legValue e v Z)
    (fun _ => contDiffAt_const) he (Filter.Eventually.of_forall fun _ => ⟨he',hv⟩) y
  have h₂ := sample_polynomial_remainder I hM hO (movingLegs e v Z o)
    (moving_legs_smooth e v Z o) (moving_pole_norm e he v Z o)
    (moving_legs_tangent e he' v hv Z o) y
  refine (h₂.sub h₁).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [moving_numerator_germ I e he' v hv Z o y] with g hg
  rw [← hg]
  ring

end SigmaModel.DriftTorusMatch
