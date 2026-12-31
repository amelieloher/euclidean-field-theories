module

public import Phi44Eps.Proofs.Foundations.DiffusionGradient.Average
public import Phi44Eps.Proofs.Foundations.Reversible.Wiener.Basic
import Phi44Eps.Proofs.Foundations.DiffusionGradient.Solution
import Phi44Eps.Proofs.Foundations.DiffusionGradient.TimeDerivative
import Phi44Eps.Proofs.Foundations.DiffusionPath.ExistsUnique
import Phi44Eps.Proofs.Foundations.Reversible.Flow.Invariance
import Phi44Eps.Proofs.Foundations.Reversible.Flow.WeakEvolution
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The flow of a diffusion as a function of the initial value and the noise

`exists_randomFlow`: for an energy `U` as in `IsGibbsEnergy` and an invertible `B` there is a flow `S t u w`, a function of the initial
value `u` and the path `w` of the noise, which is a `RandomFlow` for the law `e^{-U}` and the Wiener measure, gives every solution of
`du = -Bᵀ B ∂U(u) dt + √2 Bᵀ dw`, and satisfies `d/dt ∫ g P_t f e^{-U} = -∫ ⟨B ∂g, B ∂P_t f⟩ e^{-U}` for functions with compact support.
In the variable `y = (Bᵀ)⁻¹ u` this is the gradient diffusion with the energy `U(Bᵀ y)` of `Reversible/Flow`.

Background for paper `paper/phi44eps.tex`, lines 5673, 5747, 6137, 6512, 6592, 8136.
-/

open MeasureTheory ProbabilityTheory InnerProductSpace Set
open scoped NNReal Matrix Gradient

namespace Phi44Eps.Proofs.DiffusionGradient

open Reversible

variable {X : Type} [Fintype X] [DecidableEq X]

section Transfer

variable {W : Type*} [TopologicalSpace W] {B : Matrix X X ℝ} {D : EuclideanSpace ℝ X → W → EuclideanSpace ℝ X}

private theorem continuous_transfer (hD : Continuous fun q : EuclideanSpace ℝ X × W => D q.1 q.2) :
    Continuous fun p : (X → ℝ) × W => pull B (D (push B p.1) p.2) :=
  (pull B).continuous.comp (hD.comp (((push B).continuous.comp continuous_fst).prodMk continuous_snd))

variable [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W]

/-- An invariant law `ν` of the kernel of `D` gives an invariant law of the flow `Bᵀ D((Bᵀ)⁻¹ u, w)`. -/
private theorem invariant_transfer (hB : IsUnit B.det) (hD : Continuous fun q : EuclideanSpace ℝ X × W => D q.1 q.2) {m : Measure W} [IsProbabilityMeasure m]
    {μ : Measure (X → ℝ)} [IsProbabilityMeasure μ] {ν : Measure (EuclideanSpace ℝ X)} (hν : μ.map (push B) = ν)
    {κ : Kernel (EuclideanSpace ℝ X) (EuclideanSpace ℝ X)} (hκ : ∀ y, κ y = m.map (D y)) (hinv : κ.Invariant ν) :
    (μ.prod m).map (fun p => pull B (D (push B p.1) p.2)) = μ := by
  have hpm : Measurable (push B) := (push B).continuous.measurable
  have hSm := (continuous_transfer (B := B) hD).measurable
  refine Measure.ext fun A hA => ?_
  have hA' : MeasurableSet (pull B ⁻¹' A) := (pull B).continuous.measurable hA
  have hpre : push B ⁻¹' (pull B ⁻¹' A) = A := by
    ext u
    simp only [mem_preimage, pull_push hB]
  have h1 (u : X → ℝ) : m (Prod.mk u ⁻¹' ((fun p : (X → ℝ) × W => pull B (D (push B p.1) p.2)) ⁻¹' A)) = κ (push B u) (pull B ⁻¹' A) := by
    have hc : Continuous (D (push B u)) := hD.comp (continuous_const.prodMk continuous_id)
    rw [hκ, Measure.map_apply hc.measurable hA']
    rfl
  rw [Measure.map_apply hSm hA, Measure.prod_apply (hSm hA), lintegral_congr h1,
    ← lintegral_map (Kernel.measurable_coe κ hA') hpm, hν, ← Measure.bind_apply hA' κ.aemeasurable, hinv.def, ← hν, Measure.map_apply hpm hA', hpre]

end Transfer

section Construction

variable {B : Matrix X X ℝ} {U : (X → ℝ) → ℝ}

/-- The gradient diffusion with the energy `U(Bᵀ y)`, from the initial value `y`. -/
private noncomputable def pathE (B : Matrix X X ℝ) (hU : ContDiff ℝ 2 U) (K : ℝ)
    (hess : ∀ y v : EuclideanSpace ℝ X, -K * ‖v‖ ^ 2 ≤ ⟪v, Energy.hess (fun y => U (pull B y)) y v⟫_ℝ) (t : ℝ≥0) (y : EuclideanSpace ℝ X)
    (w : Wiener.WienerPath X) : EuclideanSpace ℝ X :=
  Flow.gradientDiffusionPath (fun y => U (pull B y)) (contDiff_pull B hU) K hess y (√2 • w) t

/-- The flow of the diffusion, as a function of the initial value and the path of the noise. -/
private noncomputable def flowS (B : Matrix X X ℝ) (hU : ContDiff ℝ 2 U) (K : ℝ)
    (hess : ∀ y v : EuclideanSpace ℝ X, -K * ‖v‖ ^ 2 ≤ ⟪v, Energy.hess (fun y => U (pull B y)) y v⟫_ℝ) (t : ℝ≥0) (u : X → ℝ)
    (w : Wiener.WienerPath X) : X → ℝ := pull B (pathE B hU K hess t (push B u) w)

variable (hU : ContDiff ℝ 2 U) (K : ℝ) (hess : ∀ y v : EuclideanSpace ℝ X, -K * ‖v‖ ^ 2 ≤ ⟪v, Energy.hess (fun y => U (pull B y)) y v⟫_ℝ)

private theorem continuous_pathE (t : ℝ≥0) : Continuous fun p : EuclideanSpace ℝ X × Wiener.WienerPath X => pathE B hU K hess t p.1 p.2 := by
  have h1 : Continuous fun p : EuclideanSpace ℝ X × Wiener.WienerPath X => (p.1, √2 • p.2) :=
    continuous_fst.prodMk (continuous_snd.const_smul (√2))
  have h2 := Flow.continuous_gradientDiffusionPath_eval (fun y => U (pull B y)) (contDiff_pull B hU) K hess t
  exact h2.comp h1

private theorem continuous_flowS (t : ℝ≥0) : Continuous fun p : (X → ℝ) × Wiener.WienerPath X => flowS B hU K hess t p.1 p.2 :=
  continuous_transfer (D := pathE B hU K hess t) (continuous_pathE hU K hess t)

private theorem contDiff_flowS (hB : IsUnit B.det) (hK : ∃ K : ℝ, HessianBoundedBelow (-K • (1 : Matrix X X ℝ)) U) (t : ℝ≥0) (w : Wiener.WienerPath X) :
    ContDiff ℝ 1 fun u => flowS B hU K hess t u w := by
  let w' : X → ℝ≥0 → ℝ := fun x s => w s x
  have hw' (x : X) : Continuous (w' x) := (PiLp.continuous_apply 2 (fun _ : X => ℝ) x).comp w.continuous
  refine contDiff_solution hB hU hK hw' (Φ := fun u s => flowS B hU K hess s u w) (fun u => ?_) t
  obtain ⟨v, ⟨hv0, hv⟩, -⟩ := (diffusionPathExistsUnique X B U hB hU hK).2 w' hw' u
  have he : v = fun s => flowS B hU K hess s u w := by
    funext s
    have h := diffusion_eq_pull hB hU K hess (w := w') (G := w) (fun s => rfl) hv s
    rwa [hv0] at h
  exact ⟨(congrFun he 0).symm.trans hv0, he ▸ hv⟩

private theorem lipschitz_flowS (T : ℝ≥0) {t : ℝ≥0} (ht : t ≤ T) (u v : X → ℝ) (w : Wiener.WienerPath X) :
    ‖flowS B hU K hess t u w - flowS B hU K hess t v w‖ ≤ ‖pull B‖ * (Real.exp (max K 0 * T) * ‖push B‖) * ‖u - v‖ := by
  rw [flowS, flowS, ← map_sub, mul_assoc]
  refine ((pull B).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine (Flow.gradientDiffusionPath_sub_le _ (contDiff_pull B hU) K hess _ _ _ t).trans ?_
  rw [mul_assoc, ← map_sub]
  refine mul_le_mul (Real.exp_le_exp.2 ?_) ((push B).le_opNorm _) (norm_nonneg _) (Real.exp_pos _).le
  exact mul_le_mul (le_max_left K 0) (NNReal.coe_le_coe.2 ht) t.2 (le_max_right _ _)

private theorem invariant_flowS (hB : IsUnit B.det) (hp : IsProbabilityMeasure (gibbsMeasure U)) (t : ℝ≥0) :
    ((gibbsMeasure U).prod (Wiener.wienerMeasure X)).map (fun p => flowS B hU K hess t p.1 p.2) = gibbsMeasure U := by
  obtain ⟨hZ, hν⟩ := gibbs_pull hB hU hp
  exact invariant_transfer (D := pathE B hU K hess t) hB (continuous_pathE hU K hess t) hν
    (Flow.gradientBrownianKernel_apply (fun y => U (pull B y)) (contDiff_pull B hU) K hess t)
    (Flow.semigroupBrownian_invariant (fun y => U (pull B y)) (contDiff_pull B hU) K hess hZ t)

private theorem randomFlow_flowS (hB : IsUnit B.det) (hK : ∃ K : ℝ, HessianBoundedBelow (-K • (1 : Matrix X X ℝ)) U)
    (hp : IsProbabilityMeasure (gibbsMeasure U)) : RandomFlow (gibbsMeasure U) (Wiener.wienerMeasure X) (flowS B hU K hess) :=
  ⟨continuous_flowS hU K hess, contDiff_flowS hU K hess hB hK,
    fun T => ⟨_, by positivity, fun _ ht u v w => lipschitz_flowS hU K hess T ht u v w⟩, invariant_flowS hU K hess hB hp⟩

private theorem average_pull (hB : IsUnit B.det) {f : EuclideanSpace ℝ X → ℝ} {f₀ : (X → ℝ) → ℝ} (he : f = fun y => f₀ (pull B y)) (hf : Flow.SemigroupC1b f)
    (s : ℝ≥0) : Flow.gradientBrownianAverage (fun y => U (pull B y)) (contDiff_pull B hU) K hess s f hf.gradientBrownian_integrable =
      fun y => average (Wiener.wienerMeasure X) (flowS B hU K hess) s f₀ (pull B y) := by
  funext y
  have hpushpull : push B (pull B y) = y := push_transpose_mulVec hB _
  rw [Flow.gradientBrownianAverage_of_path _ (contDiff_pull B hU) K hess hf.contDiff.continuous.measurable s hf.gradientBrownian_integrable y]
  subst he
  simp only [average, flowS, hpushpull]
  rfl

private theorem compact_derivative (hB : IsUnit B.det) (hG : IsGibbsEnergy U) {f g : (X → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => ∫ u, g u * average (Wiener.wienerMeasure X) (flowS B hU K hess) s.toNNReal f u ∂gibbsMeasure U)
      (-∫ u, (B *ᵥ spinGradient g u) ⬝ᵥ (B *ᵥ spinGradient (average (Wiener.wienerMeasure X) (flowS B hU K hess) t.toNNReal f) u) ∂gibbsMeasure U) t := by
  have hp := hG.isProbabilityMeasure
  obtain ⟨hZ, hν⟩ := gibbs_pull hB hU hp
  have hf' := semigroupC1b_comp_pull B hf hfc
  have hg' := semigroupC1b_comp_pull B hg hgc
  have hemb : MeasurableEmbedding (push B) :=
    (push B).continuous.measurableEmbedding (Function.LeftInverse.injective (g := pull B) (pull_push hB))
  have hint (F : (X → ℝ) → ℝ) : ∫ y, F (pull B y) ∂Energy.gibbs (fun y => U (pull B y)) = ∫ u, F u ∂gibbsMeasure U := by
    rw [← hν, hemb.integral_map]
    simp only [pull_push hB]
  have hdP := ((randomFlow_flowS hU K hess hB hG.semiconvex hp).isPolyC1 (integrable_rho_pow hG.moments) (isPolyC1_of_compact hf hfc)
    t.toNNReal).contDiff.differentiable one_ne_zero
  have h := Flow.semigroupBrownian_paired_derivative _ (contDiff_pull B hU) K hess hZ hf' hg' ht
  simp only [average_pull hU K hess hB rfl hf', gradient_comp_pull B (hg.differentiable one_ne_zero), gradient_comp_pull B hdP, inner_toLp_toLp] at h
  rw [hint fun u => (B *ᵥ spinGradient g u) ⬝ᵥ (B *ᵥ spinGradient (average (Wiener.wienerMeasure X) (flowS B hU K hess) t.toNNReal f) u)] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s =>
    (hint fun u => g u * average (Wiener.wienerMeasure X) (flowS B hU K hess) s.toNNReal f u).symm)

end Construction

/-- The flow of the diffusion. -/
public theorem exists_randomFlow {B : Matrix X X ℝ} (hB : IsUnit B.det) {U : (X → ℝ) → ℝ} (hU : IsGibbsEnergy U) :
    ∃ S : ℝ≥0 → (X → ℝ) → Wiener.WienerPath X → X → ℝ,
      RandomFlow (gibbsMeasure U) (Wiener.wienerMeasure X) S ∧
      (∀ (w : X → ℝ≥0 → ℝ) (G : Wiener.WienerPath X), (∀ t, G t = WithLp.toLp 2 fun x => w x t) →
        ∀ u : ℝ≥0 → X → ℝ, IsDiffusionPath B U w u → ∀ t, u t = S t (u 0) G) ∧
      ∀ f g : (X → ℝ) → ℝ, ContDiff ℝ 1 f → HasCompactSupport f → ContDiff ℝ 1 g → HasCompactSupport g → ∀ t : ℝ, 0 < t →
        HasDerivAt (fun s : ℝ => ∫ u, g u * average (Wiener.wienerMeasure X) S s.toNNReal f u ∂gibbsMeasure U)
          (-∫ u, (B *ᵥ spinGradient g u) ⬝ᵥ (B *ᵥ spinGradient (average (Wiener.wienerMeasure X) S t.toNNReal f) u) ∂gibbsMeasure U) t := by
  obtain ⟨K, hess⟩ := exists_hess_pull B hU.contDiff hU.semiconvex
  exact ⟨flowS B hU.contDiff K hess, randomFlow_flowS hU.contDiff K hess hB hU.semiconvex hU.isProbabilityMeasure,
    fun w G hG u hu t => diffusion_eq_pull hB hU.contDiff K hess hG hu t,
    fun f g hf hfc hg hgc t ht => compact_derivative hU.contDiff K hess hB hU hf hfc hg hgc ht⟩

end Phi44Eps.Proofs.DiffusionGradient
