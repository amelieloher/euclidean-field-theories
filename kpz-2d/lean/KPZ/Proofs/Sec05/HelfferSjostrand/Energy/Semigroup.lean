module

public import KPZ.Proofs.Sec05.HelfferSjostrand.Energy.Increment

/-!
# The derivative of the conditional mean

The derivative entering (2.5) has a uniform operator bound. Its evaluation is jointly
continuous in the time, the height and the direction.
-/

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology KPZ.Foundations.SemigroupDerivative

namespace KPZ.HelfferSjostrand.Energy

variable {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {ξ : NoiseSpace l → Ω → ℝ} {η : Mollifier} {d v : ℝ}

/-- The conditional expectation `U_q(g) = E[Φ(H_q) | H_0 = g]` as a function on `C(𝕋_l)`. -/
@[expose] public noncomputable def average (η : Mollifier) (d v : ℝ) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) (Φ : Height → ℝ) (q : ℝ) : PeriodicHeight l → ℝ :=
  onTorus l (fun g => ∫ ω, Φ (flow η d v ξ 0 q g ω) ∂P)

/-- The derivative of the semigroup average in (2.5). -/
@[expose] public noncomputable def averageDeriv (η : Mollifier) (d v : ℝ) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) (Φ : Height → ℝ) (q : ℝ) (g : PeriodicHeight l) :
    PeriodicHeight l →L[ℝ] ℝ := fderiv ℝ (average η d v P ξ Φ q) g

/-- At a periodic initial height, the derivative of the average is the field derivative. -/
private theorem averageDeriv_eq_fieldDeriv (Φ : Height → ℝ) (q : ℝ) (g : PeriodicHeight l) :
    averageDeriv η d v P ξ Φ q g = fieldDeriv η d v P ξ q Φ g.1.toContinuousMap := by
  rw [fieldDeriv]
  exact congrArg (fderiv ℝ (average η d v P ξ Φ q)) (PeriodicHeight.toPeriodic_coe g).symm

/-- The differentiability of `U_q`, its `K`-Lipschitz bound, and the bound `‖n_q‖ ≤ K`. The
derivative is jointly continuous on fixed directions, and its variation in height is locally
uniform in time. -/
public theorem average_derivative_properties [IsProbabilityMeasure P]
    (h2 : Foundations.SemigroupDerivative.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) {Φ : Height → ℝ} (hΦ : ContDiff ℝ 1 (onTorus l Φ))
    {K : ℝ≥0} (hK : LipschitzWith K (onTorus l Φ)) :
    let U := average η d v P ξ Φ
    let N := averageDeriv η d v P ξ Φ
    (∀ q : ℝ, 0 ≤ q → ∀ g, HasFDerivAt (U q) (N q g) g) ∧
    (∀ q : ℝ, 0 ≤ q → ∀ g, ‖N q g‖ ≤ K) ∧
    (∀ q : ℝ, 0 ≤ q → LipschitzWith K (U q)) ∧
    (∀ a, ContinuousOn (fun p : ℝ × PeriodicHeight l => N p.1 p.2 a) (Ici 0 ×ˢ univ)) ∧
    (∀ q : ℝ, 0 ≤ q → ∀ g₀ : PeriodicHeight l,
      Tendsto (fun p : ℝ × PeriodicHeight l => ‖N p.1 p.2 - N p.1 g₀‖)
        (𝓝[Ici 0] q ×ˢ 𝓝 g₀) (𝓝 0)) := by
  have hb : ∃ (C : ℝ) (n : ℕ), ∀ g, ‖fderiv ℝ (onTorus l Φ) g‖ ≤ C * (1 + ‖g‖) ^ n := by
    refine ⟨K, 0, fun g => ?_⟩
    simpa only [pow_zero, mul_one] using norm_fderiv_le_of_lipschitz ℝ hK (x₀ := g)
  obtain ⟨hU, _, hN, hcont, hmix⟩ := h2 η d v l hd hv hdl hlt Ω P ξ hξ Φ hΦ hb
  have hD (q : ℝ) (hq : 0 ≤ q) (g : PeriodicHeight l) :
      HasFDerivAt (average η d v P ξ Φ q) (averageDeriv η d v P ξ Φ q g) g :=
    (((hU q hq).1.differentiable (by decide)) g).hasFDerivAt
  have hbound (q : ℝ) (hq : 0 ≤ q) (g : PeriodicHeight l) :
      ‖averageDeriv η d v P ξ Φ q g‖ ≤ K := by
    rw [averageDeriv_eq_fieldDeriv]
    exact hN K hK q hq _ g.isPeriodic
  refine ⟨hD, hbound, fun q hq => lipschitzWith_of_nnnorm_fderiv_le
    (fun g => (hD q hq g).differentiableAt) (hbound q hq), ?_, ?_⟩
  · intro a
    simpa only [averageDeriv_eq_fieldDeriv] using hcont a
  · intro q hq g
    simpa only [averageDeriv_eq_fieldDeriv] using hmix q hq g

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Joint evaluation is continuous when evaluations at fixed directions are continuous and
the functional norms are bounded. -/
public theorem continuous_eval_family {A : Type*} [TopologicalSpace A]
    (N : A → E →L[ℝ] ℝ) {K : ℝ} (hN : ∀ a, ‖N a‖ ≤ K)
    (hC : ∀ z, Continuous (fun a => N a z)) :
    Continuous (fun p : A × E => N p.1 p.2) := by
  apply continuous_iff_continuousAt.2
  intro p
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have hb : Tendsto (fun q : A × E => K * ‖q.2 - p.2‖ + ‖N q.1 p.2 - N p.1 p.2‖)
      (𝓝 p) (𝓝 0) := by
    have hc : Continuous (fun q : A × E => K * ‖q.2 - p.2‖ + ‖N q.1 p.2 - N p.1 p.2‖) :=
      (continuous_const.mul (continuous_snd.sub continuous_const).norm).add
        (((hC p.2).comp continuous_fst).sub continuous_const).norm
    simpa only [sub_self, norm_zero, mul_zero, add_zero] using hc.tendsto p
  refine squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) hb
  have he : N q.1 q.2 - N p.1 p.2 =
      N q.1 (q.2 - p.2) + (N q.1 p.2 - N p.1 p.2) := by
    rw [map_sub]
    ring
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add
    (((N q.1).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hN q.1) (norm_nonneg _))) le_rfl)

end KPZ.HelfferSjostrand.Energy
