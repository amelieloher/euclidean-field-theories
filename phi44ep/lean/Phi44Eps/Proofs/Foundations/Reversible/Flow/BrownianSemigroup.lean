module

public import Phi44Eps.Proofs.Foundations.Reversible.Flow.Transition
public import Mathlib.Probability.Kernel.Composition.Comp
import Phi44Eps.Proofs.Foundations.Reversible.Flow.WienerRestart
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# The gradient Brownian transition semigroup

The Chapman–Kolmogorov law follows from the restart of the path and the independence of the future Wiener
increments from the state at the time of the restart.

Background for the finite reversible diffusions (paper `paper/phi44eps.tex`, lines 5673, 6137). Ported from
the formalization of the four-dimensional model, `Phi44/Proofs/S1314/TorusRev`.
-/

public section

open Set MeasureTheory ProbabilityTheory InnerProductSpace
open scoped NNReal

namespace Phi44Eps.Proofs.Reversible.Flow

open Wiener

variable {ι : Type*} [Fintype ι]
variable (Ψ : EuclideanSpace ℝ ι → ℝ) (hΨ : ContDiff ℝ 2 Ψ) (K : ℝ)
  (hess : ∀ x u : EuclideanSpace ℝ ι, -K * ‖u‖ ^ 2 ≤ ⟪u, Energy.hess Ψ x u⟫_ℝ)

private def wienerPastPath (s : ℝ≥0) (w : WienerPath ι) : WienerPath ι :=
  ⟨fun t => w (min t s), w.continuous.comp (continuous_id.min continuous_const)⟩

private theorem wienerPastPath_measurable (s : ℝ≥0) :
    Measurable[wienerFiltration ι s] (wienerPastPath s : WienerPath ι → WienerPath ι) := by
  have hm : Measurable[wienerFiltration ι s] (fun w : WienerPath ι => fun t =>
      w (min t s)) := by
    let : MeasurableSpace (WienerPath ι) := wienerFiltration ι s
    apply measurable_pi_iff.2
    intro t
    exact measurable_eval_wienerFiltration (ι := ι) (min_le_right t s)
  apply Measurable.of_comap_le
  have he := congrArg (fun m : MeasurableSpace (WienerPath ι) => m.comap (wienerPastPath s))
    (Wiener.measurableSpace_eq_comap_coe (ι := ι))
  exact he.le.trans (by
    rw [MeasurableSpace.comap_comp]
    exact hm.comap_le)

private theorem semigroupBrownian_state_measurable_past (s : ℝ≥0) (x : EuclideanSpace ℝ ι) :
    Measurable[wienerFiltration ι s]
      (fun w : WienerPath ι => gradientDiffusionPath Ψ hΨ K hess x (Real.sqrt 2 • w) s) := by
  have hc : Continuous (fun w : WienerPath ι =>
      gradientDiffusionPath Ψ hΨ K hess x (Real.sqrt 2 • w) s) :=
    (continuous_gradientDiffusionPath_eval Ψ hΨ K hess s).comp
      (continuous_const.prodMk (continuous_const_smul _))
  have hm := hc.measurable.comp (wienerPastPath_measurable (ι := ι) s)
  convert hm using 1
  funext w
  exact (gradientDiffusionPath_eq_of_eqOn Ψ hΨ K hess x
    (Real.sqrt 2 • w) (Real.sqrt 2 • wienerPastPath s w) s (fun t ht => by
      simp only [ContinuousMap.smul_apply, wienerPastPath, ContinuousMap.coe_mk, min_eq_left (show t ≤ s from ht)]))

/-- The Brownian transition kernel is a Markov kernel at each time. -/
instance gradientBrownianKernel_isMarkov (t : ℝ≥0) :
    IsMarkovKernel (gradientBrownianKernel Ψ hΨ K hess t) := by
  unfold gradientBrownianKernel
  infer_instance

/-- Chapman–Kolmogorov for the Brownian gradient diffusion. Time runs first
for `s` and then for `t`. -/
theorem gradientBrownianKernel_add (s t : ℝ≥0) :
    gradientBrownianKernel Ψ hΨ K hess (s + t) =
      gradientBrownianKernel Ψ hΨ K hess t ∘ₖ gradientBrownianKernel Ψ hΨ K hess s := by
  ext1 x
  let μ := wienerMeasure ι
  let state (w : WienerPath ι) := gradientDiffusionPath Ψ hΨ K hess x (Real.sqrt 2 • w) s
  let shift (w : WienerPath ι) := semigroupShiftDriver s w
  let F (p : EuclideanSpace ℝ ι × WienerPath ι) :=
    gradientDiffusionPath Ψ hΨ K hess p.1 (Real.sqrt 2 • p.2) t
  have hstate := semigroupBrownian_state_measurable_past Ψ hΨ K hess s x
  have hsm : Measurable state := hstate.mono ((wienerFiltration ι).le s) le_rfl
  have hshift : Measurable shift := measurable_semigroupShiftDriver ι s
  have hF : Measurable F := ((continuous_gradientDiffusionPath_eval Ψ hΨ K hess t).comp
    (continuous_fst.prodMk ((continuous_const_smul _).comp continuous_snd))).measurable
  have hind : IndepFun state shift μ :=
    (IndepFun_iff_Indep _ _ _).mpr
      (indep_of_indep_of_le_left (semigroupShiftDriver_indep_past ι s) hstate.comap_le)
  have hpair := hind.map_prod_eq_prod_map_map hsm.aemeasurable hshift.aemeasurable
  change μ.map (fun w => (state w, shift w)) = (μ.map state).prod (μ.map shift) at hpair
  have hmShift : μ.map shift = μ := semigroupShiftDriver_map_wiener ι s
  have hmState : μ.map state = gradientBrownianKernel Ψ hΨ K hess s x :=
    (gradientBrownianKernel_apply Ψ hΨ K hess s x).symm
  have hr : (fun w : WienerPath ι =>
      gradientDiffusionPath Ψ hΨ K hess x (Real.sqrt 2 • w) (s + t)) =
      F ∘ (fun w => (state w, shift w)) := by
    funext w
    have hshiftScale : semigroupShiftDriver s (Real.sqrt 2 • w) =
        Real.sqrt 2 • semigroupShiftDriver s w := by
      apply ContinuousMap.ext
      intro u
      change Real.sqrt 2 • w (s + u) - Real.sqrt 2 • w s =
        Real.sqrt 2 • (w (s + u) - w s)
      rw [smul_sub]
    rw [gradientDiffusionPath_restart, hshiftScale]
    rfl
  rw [gradientBrownianKernel_apply, hr, ← Measure.map_map hF (hsm.prodMk hshift), hpair,
    hmState, hmShift]
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply hF hA, Measure.prod_apply (hF hA), Kernel.comp_apply' _ _ _ hA]
  apply lintegral_congr
  intro z
  have hFz : Measurable (F ∘ Prod.mk z) := hF.comp measurable_prodMk_left
  rw [gradientBrownianKernel_apply]
  change μ (Prod.mk z ⁻¹' F ⁻¹' A) = (μ.map (F ∘ Prod.mk z)) A
  rw [Measure.map_apply hFz hA, preimage_comp]

/-- The gradient diffusion transition semigroup, normalized with Brownian
variance rate two. The domain monoid encodes addition of nonnegative times. -/
@[expose] noncomputable def gradientBrownianSemigroup :
    Multiplicative ℝ≥0 →* Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) where
  toFun t := gradientBrownianKernel Ψ hΨ K hess t.toAdd
  map_one' := by
    change gradientBrownianKernel Ψ hΨ K hess 0 = Kernel.id
    unfold gradientBrownianKernel
    exact gradientDiffusionKernel_zero Ψ hΨ K hess _
  map_mul' s t := by
    change gradientBrownianKernel Ψ hΨ K hess (s.toAdd + t.toAdd) =
      gradientBrownianKernel Ψ hΨ K hess s.toAdd ∘ₖ gradientBrownianKernel Ψ hΨ K hess t.toAdd
    rw [add_comm, gradientBrownianKernel_add]

end Phi44Eps.Proofs.Reversible.Flow
