module

public import KPZ.Proofs.Foundations.Flow.Mass.Representation
import KPZ.Proofs.Foundations.Flow.Mass.Bridge
import KPZ.Proofs.Foundations.Flow.Mass.Calculus
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-!
# Differentiating the mass of the flow

The identification of the mass in Section 8.2 gives the logarithm
of a moment-generating function along a line in the space of initial heights.
Its derivative and variance bound give the derivative (8.5) and the
quadratic remainder in the fixed statement.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations

open FlowMassProof HeightHeat

private theorem lintegral_normalised_mass {ρ f : Plane → ℝ≥0∞}
    (hρ : Measurable ρ) (hf : Measurable f) :
    (∫⁻ x, f x ∂((∫⁻ x, ρ x)⁻¹ • (volume : Measure Plane).withDensity ρ)) =
      (∫⁻ x, ρ x)⁻¹ * ∫⁻ x, ρ x * f x := by
  rw [lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ hρ hf]
  rfl

private theorem flow_log_mass_cgf {l : ℝ≥0∞} {F : Height → ℝ} {k : Plane → ℝ≥0∞}
    (hm : Measurable k)
    (hF : ∀ g : Height, IsPeriodic l g →
      (∫⁻ x, k x * ENNReal.ofReal (Real.exp (g x))) = ENNReal.ofReal (Real.exp (F g)))
    {g : Height} (hg : IsPeriodic l g) {Q : Measure Plane}
    (hQ : Q = (∫⁻ x, k x * ENNReal.ofReal (Real.exp (g x)))⁻¹ •
      volume.withDensity (fun x => k x * ENNReal.ofReal (Real.exp (g x))))
    [IsProbabilityMeasure Q] {u : Height} (hu : IsPeriodic l u)
    {a : ℝ} (ha : ∀ x, |u x| ≤ a) (r : ℝ) :
    F (g + r • u) = F g + cgf u Q r := by
  have hp : IsPeriodic l (g + r • u : Height) := by
    intro z hz x
    change g (x + z) + r * u (x + z) = g x + r * u x
    rw [hg z hz x, hu z hz x]
  have hi := integrable_exp_direction (μ := Q) u.continuous.measurable ha r
  have he : ENNReal.ofReal (mgf u Q r) =
      ENNReal.ofReal (Real.exp (F (g + r • u) - F g)) := by
    rw [mgf, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le), hQ,
      lintegral_normalised_mass (ρ := fun x => k x * ENNReal.ofReal (Real.exp (g x))) (hm.mul g.continuous.measurable.exp.ennreal_ofReal)
        (u.continuous.measurable.const_mul r).exp.ennreal_ofReal]
    have hmul (x : Plane) :
        k x * ENNReal.ofReal (Real.exp (g x)) * ENNReal.ofReal (Real.exp (r * u x)) =
          k x * ENNReal.ofReal (Real.exp ((g + r • u : Height) x)) := by
      change _ = k x * ENNReal.ofReal (Real.exp (g x + r * u x))
      rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    simp_rw [hmul]
    rw [hF g hg, hF _ hp, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.exp_pos _).le), ← Real.exp_neg, ← Real.exp_add]
    congr 2
    ring
  have hr := (ENNReal.ofReal_eq_ofReal_iff (mgf_pos hi).le (Real.exp_pos _).le).1 he
  rw [cgf, hr, Real.log_exp]
  ring

public theorem flowDerivative_of (h : FlowBasic.Stmt) : FlowDerivative.Stmt := by
  intro η d v l hd hv hdl hlt Ω _ P _ ξ hξ s t b hst hb y
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hme := measurable_massKernel (η := η) (s := s) hd hv hl hξ.measurable_uncurry
    (show t ≤ t + b by linarith)
  filter_upwards [ae_smoothed_flow_exp (η := η) h hd hv hdl hlt hξ hst hb y] with ω hF g hg
  let k (x : Plane) := transitionKernel η d v ξ (Icc s t) s (t + b) x y ω
  let F (u : Height) := smoothedHeight b (flow η d v ξ s t u ω) y
  let ρ (x : Plane) := k x * ENNReal.ofReal (Real.exp (g x))
  let M := ∫⁻ x, ρ x
  let Q := M⁻¹ • (volume : Measure Plane).withDensity ρ
  change 0 < M ∧ M < ⊤ ∧ IsProbabilityMeasure Q ∧
    (∀ φ : Height, IsPeriodic l φ →
      HasDerivAt (fun ε : ℝ => F (g + ε • φ)) (∫ x, φ x ∂Q) 0) ∧
    ∀ (u : Height) (a : ℝ), IsPeriodic l u → (∀ x, |u x| ≤ a) →
      |F (g + u) - F g - (∫ x, u x ∂Q)| ≤ a ^ 2 / 2
  have hω : Measurable (fun p : Plane × Plane =>
      transitionKernel η d v ξ (Icc s t) s (t + b) p.1 p.2 ω) :=
    Measurable.of_uncurry_right (f := fun p : Plane × Plane => fun w =>
      transitionKernel η d v ξ (Icc s t) s (t + b) p.1 p.2 w) hme
  have hk : Measurable k :=
    Measurable.of_uncurry_right (f := fun x z =>
      transitionKernel η d v ξ (Icc s t) s (t + b) x z ω) hω
  have hM : M = ENNReal.ofReal (Real.exp (F g)) := hF g hg
  have hp : 0 < M := by rw [hM]; exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have ht : M < ⊤ := by rw [hM]; exact ENNReal.ofReal_lt_top
  let hQ : IsProbabilityMeasure Q := ⟨by
    change (M⁻¹ • (volume : Measure Plane).withDensity ρ) univ = 1
    rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact ENNReal.inv_mul_cancel hp.ne' ht.ne⟩
  refine ⟨hp, ht, hQ, ?_, ?_⟩
  · intro φ hφ
    obtain ⟨a, ha⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := φ) hφ
    have hc := hasDerivAt_cgf_direction (μ := Q) φ.continuous.measurable ha
    have he (r : ℝ) : F (g + r • φ) = F g + cgf φ Q r :=
      flow_log_mass_cgf (F := F) (Q := Q) hk hF hg rfl hφ ha r
    rw [show (fun r : ℝ => F (g + r • φ)) = (fun r => F g + cgf φ Q r) from funext he]
    exact hc.const_add (F g)
  · intro u a hu ha
    have he : F (g + u) = F g + cgf u Q 1 := by
      simpa only [one_smul] using flow_log_mass_cgf (F := F) (Q := Q) hk hF hg rfl hu ha 1
    rw [he, add_sub_cancel_left]
    exact abs_cgf_sub_mean_le u.continuous.measurable ha

end KPZ.Foundations
