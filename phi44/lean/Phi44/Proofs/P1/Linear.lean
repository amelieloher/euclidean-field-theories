module

public import Phi44.Statements.Foundations.P1b.Dynamics
public import Phi44.Proofs.P1.Linear.Existence
import Phi44.Proofs.P1.Linear.HeatOrbit
import Phi44.Proofs.P1.Linear.MildLaw
import Phi44.Proofs.P1.Linear.MovingTest
import Phi44.Proofs.P1.Linear.PathLaw

/-!
# Existence and uniqueness in law for the continuum linear dynamics

Testing the equation at paper lines 203–206 against the backward heat
orbit identifies every finite family of evaluations. These evaluations
determine the law of each finite vector of continuous tested paths.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Laplacian

namespace Phi44.Proofs

open Linear

private noncomputable def backwardTest (c t : ℝ) (f : SchwartzTestFn) (s : ℝ) : SchwartzTestFn :=
  heatEvolution c (t - s) f

private theorem backwardTest_continuous (c t : ℝ) (f : SchwartzTestFn) :
    Continuous (backwardTest c t f) :=
  (continuous_heatEvolution c f).comp (continuous_const.sub continuous_id)

private theorem backwardTest_hasDerivAt {c t s : ℝ} (hc : 0 ≤ c) (hs : s ≤ t)
    (f : SchwartzTestFn) (L : RealDistribution) :
    HasDerivAt (fun u => L (backwardTest c t f u)) (-L (c • Δ (backwardTest c t f s))) s := by
  have hh := (hasDerivAt_heatEvolution hc (sub_nonneg.mpr hs) f L).comp s
    ((hasDerivAt_const s t).sub (hasDerivAt_id s))
  simpa only [backwardTest, Function.comp_def, id_eq, zero_sub, mul_neg, mul_one] using hh

private noncomputable def mildNoise (c t : ℝ) (f : SchwartzTestFn) : ℝ × Space → ℝ :=
  ouMovingNoise 0 t (backwardTest c t f)

private theorem mildNoise_memLp (c t : ℝ) (f : SchwartzTestFn) :
    MemLp (mildNoise c t f) 2 continuumNoiseIntensity :=
  ou_moving_noise_memLp (backwardTest_continuous c t f).continuousOn

private theorem linear_mild {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {η ν : ℝ} {ξ : (ℝ × Space → ℝ) → Ω → ℝ} {D : ℝ → Ω → RealDistribution}
    (h : IsLinearSolution η ν ξ D P) (f : SchwartzTestFn) {t : ℝ} (ht : 0 ≤ t) :
    (fun ω => D t ω f) =ᵐ[P] fun ω =>
      D 0 ω (heatEvolution (η * ν) t f) + √(2 * η) * ξ (mildNoise (η * ν) t f) ω := by
  have hM := ou_linear_mild_backward_orbit h le_rfl ht (backwardTest (η * ν) t f)
    (backwardTest_continuous _ _ _).continuousOn (fun L s hs =>
      backwardTest_hasDerivAt (mul_nonneg h.mobility_pos.le h.stiffness_pos.le) hs.2.le f L)
  filter_upwards [hM] with ω hω
  simpa only [mildNoise, backwardTest, sub_self, heatEvolution_zero, sub_zero] using hω

private theorem testedContinuous {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {η ν : ℝ} {ξ : (ℝ × Space → ℝ) → Ω → ℝ} {D : ℝ → Ω → RealDistribution}
    (h : IsLinearSolution η ν ξ D P) {n : ℕ} (f : Fin n → SchwartzTestFn) :
    ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 => fun j => D t ω (f j)) := by
  filter_upwards [h.continuous] with ω hω
  exact continuous_pi fun j => (hω (f j)).comp_continuous NNReal.continuous_coe fun t => t.2

private theorem linear_eval_aemeasurable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {η ν : ℝ} {ξ : (ℝ × Space → ℝ) → Ω → ℝ} {D : ℝ → Ω → RealDistribution}
    (h : IsLinearSolution η ν ξ D P) (f : SchwartzTestFn) {t : ℝ} (ht : 0 ≤ t) :
    AEMeasurable (fun ω => D t ω f) P :=
  mild_eval_aemeasurable h (mildNoise_memLp _ _ _) (linear_mild h f ht)

/-- For fixed mobility and stiffness the tested paths of the linear equation have one law. -/
public theorem linearDynamicsUniqueLaw_of (h : FreeFieldCovarianceIntegrable.Stmt) :
    LinearDynamicsUniqueLaw.Stmt := by
  refine ⟨h, ?_⟩
  intro η ν _ _ Ω _ P _ ξ D hD Ω' _ Q _ ξ' D' hD' n f
  have hX (t : ℝ≥0) : AEMeasurable (fun ω j => D t ω (f j)) P :=
    .of_eval fun j => linear_eval_aemeasurable hD (f j) t.2
  have hY (t : ℝ≥0) : AEMeasurable (fun ω j => D' t ω (f j)) Q :=
    .of_eval fun j => linear_eval_aemeasurable hD' (f j) t.2
  refine ⟨aemeasurable_toPath (testedContinuous hD f) hX,
    map_toPath_eq_of_finite (testedContinuous hD f) (testedContinuous hD' f) hX hY ?_⟩
  intro I
  let X (ω : Ω) (i : I × Fin n) := D i.1.1 ω (f i.2)
  let Y (ω : Ω') (i : I × Fin n) := D' i.1.1 ω (f i.2)
  let u (i : I × Fin n) : SchwartzTestFn := heatEvolution (η * ν) i.1.1 (f i.2)
  let v (i : I × Fin n) : ℝ × Space → ℝ := mildNoise (η * ν) i.1.1 (f i.2)
  have heq : P.map X = Q.map Y :=
    map_eq_of_mild_evals hD hD' u v (fun _ => mildNoise_memLp _ _ _) X Y
      (fun i => linear_mild hD (f i.2) (t := (i.1.1 : ℝ)) i.1.1.2)
      (fun i => linear_mild hD' (f i.2) (t := (i.1.1 : ℝ)) i.1.1.2)
  let e (z : (I × Fin n) → ℝ) (i : I) (j : Fin n) := z (i, j)
  have he : Measurable e := .of_eval fun i => .of_eval fun j => measurable_pi_apply (i, j)
  have hx : AEMeasurable X P := .of_eval fun i => (hX i.1).eval i.2
  have hy : AEMeasurable Y Q := .of_eval fun i => (hY i.1).eval i.2
  change P.map (e ∘ X) = Q.map (e ∘ Y)
  rw [← AEMeasurable.map_map_of_aemeasurable he.aemeasurable hx,
    ← AEMeasurable.map_map_of_aemeasurable he.aemeasurable hy, heq]

end Phi44.Proofs
