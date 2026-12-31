module

public import Phi44.Statements.S1314.DynLimit
import Phi44.Proofs.S1314.TorusRev.DriverLaw
import Phi44.Proofs.S1314.TorusRev.Infra.Semigroup.PathContinuity

/-!
# Uniqueness in law for the torus Langevin dynamics

Paper line 4452 describes the finite system with smooth coefficients. The lower Hessian bound
for its potential gives pathwise uniqueness, and continuous dependence on the initial field and
driver makes the evaluations measurable. The joint law of these inputs is the product of the
initial law (in Euclidean coordinates) and Wiener measure, so it determines the law of each
finite collection of evaluations.
-/

open MeasureTheory ProbabilityTheory

namespace Phi44.Proofs

open TorusRev

private theorem torusLangevin_map_evaluations
    {L : ℕ} [NeZero L] {m g : ℝ} (hg : 0 ≤ g) {μ : Measure (TorusField L)}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ} {φ : ℝ → Ω → TorusField L}
    (hsol : IsTorusLangevinSolution L m g μ ξ φ P)
    {n : ℕ} (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i) :
    P.map (fun ω i => φ (t i) ω) =
      ((μ.map (WithLp.toLp 2)).prod (Wiener.wienerMeasure (TorusSite L))).map
        (fun z i => WithLp.ofLp (Infra.gradientDiffusionPath (torusPot L m g)
          (contDiff_torusPot m g) (-m) (torusPot_hess m g hg)
          z.1 (Real.sqrt 2 • z.2) (t i).toNNReal)) := by
  let Z : Ω → TorusE L × Wiener.WienerPath (TorusSite L) :=
    fun ω => (WithLp.toLp 2 (φ 0 ω), driverPath m g φ ω)
  let eval : TorusE L × Wiener.WienerPath (TorusSite L) → (Fin n → TorusField L) :=
    fun z i => WithLp.ofLp (Infra.gradientDiffusionPath (torusPot L m g)
      (contDiff_torusPot m g) (-m) (torusPot_hess m g hg)
      z.1 (Real.sqrt 2 • z.2) (t i).toNNReal)
  have hZ : AEMeasurable Z P :=
    ((PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable hsol.initial_law.aemeasurable).prodMk
      (aemeasurable_driverPath hsol)
  have heval : Measurable eval := by
    refine measurable_pi_iff.2 fun i => (PiLp.continuous_ofLp 2 _).measurable.comp ?_
    exact ((Infra.continuous_gradientDiffusionPath_eval (torusPot L m g)
      (contDiff_torusPot m g) (-m) (torusPot_hess m g hg) (t i).toNNReal).comp
      (continuous_fst.prodMk (continuous_snd.const_smul (Real.sqrt 2)))).measurable
  have heq : (fun ω i => φ (t i) ω) =ᵐ[P] eval ∘ Z := by
    filter_upwards [hsol.continuous] with ω hω
    funext i
    have h := toLp_eq_gradientDiffusionPath (m := m) hg hω (t i).toNNReal
    rw [Real.coe_toNNReal _ (ht i)] at h
    exact congrArg WithLp.ofLp h
  change P.map (fun ω i => φ (t i) ω) =
    ((μ.map (WithLp.toLp 2)).prod (Wiener.wienerMeasure (TorusSite L))).map eval
  rw [Measure.map_congr heq, ← AEMeasurable.map_map_of_aemeasurable heval.aemeasurable hZ]
  rw [show P.map Z = _ from map_initial_driverPath hsol]

public theorem torusLangevinUniqueLaw : TorusLangevinUniqueLaw.Stmt := by
  intro L _ m g hg μ Ω _ P _ ξ φ Ω' _ P' _ ξ' φ' hsol hsol' n t ht
  rw [torusLangevin_map_evaluations hg.le hsol t ht,
    torusLangevin_map_evaluations hg.le hsol' t ht]

end Phi44.Proofs
