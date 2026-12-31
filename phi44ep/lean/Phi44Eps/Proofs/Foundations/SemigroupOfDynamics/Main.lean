module

public import Phi44Eps.Statements.Foundations.FndB.Diffusion
import Phi44Eps.Proofs.Foundations.DiffusionGradient.Flow
import Phi44Eps.Proofs.Foundations.DiffusionPath.ExistsUnique
import Phi44Eps.Proofs.Foundations.Reversible.DriverLaw
import Phi44Eps.Proofs.Foundations.Semigroup.Main
import Phi44Eps.Proofs.Foundations.SemigroupOfDynamics.CompactAverage
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The semigroup of the form is that of the dynamics

`DiffusionSemigroupOfDynamics.Stmt` (background for paper `paper/phi44eps.tex`, lines 5673, 6137–6146, 8106). Let `S t u w` be the flow as a function of the initial value `u` and the path `w` of the noise.
Since `S t` maps `μ ⊗ m` to `μ`, the map `f ↦ f(S t u w)` is an isometry of `L²(μ)` into `L²(μ ⊗ m)`. For test functions `⟨h(u), f(S t u w)⟩ = ⟨h, e^{t𝓛} f⟩` by `average_ae_eq`; both sides are continuous in
`f ∈ L²(μ)`, so this holds for all `f`. The statement for almost every initial value follows by Fubini's theorem.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal InnerProductSpace Matrix

namespace Phi44Eps.Proofs

open Reversible SemigroupOfDynamics _root_.Phi44Eps.Proofs.DiffusionGradient

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The flow of the diffusion, with the paths and the initial values which `RandomFlow` does not mention. -/
private theorem exists_flow {B : Matrix X X ℝ} (hB : IsUnit B.det) {U : (X → ℝ) → ℝ} (hU : IsGibbsEnergy U) :
    ∃ S : ℝ≥0 → (X → ℝ) → Wiener.WienerPath X → X → ℝ, RandomFlow (gibbsMeasure U) (Wiener.wienerMeasure X) S ∧
      (∀ (w : X → ℝ≥0 → ℝ) (G : Wiener.WienerPath X), (∀ t, G t = WithLp.toLp 2 fun x => w x t) → ∀ u : ℝ≥0 → X → ℝ, IsDiffusionPath B U w u → ∀ t, u t = S t (u 0) G) ∧
      ∀ (f : (X → ℝ) → ℝ), ContDiff ℝ 1 f → HasCompactSupport f → ∀ (hf : MemLp f 2 (gibbsMeasure U)) (t : ℝ≥0),
        DiffusionGradient.average (Wiener.wienerMeasure X) S t f =ᵐ[gibbsMeasure U] diffusionSemigroup B (gibbsMeasure U) t hf.toLp := by
  obtain ⟨S, hS, hid, hcomp⟩ := exists_randomFlow hB hU
  have hpath (u : X → ℝ) (G : Wiener.WienerPath X) : ∃ v : ℝ≥0 → X → ℝ, v 0 = u ∧ Continuous v ∧ ∀ t, v t = S t u G := by
    have hw (x : X) : Continuous fun s => G s x := (PiLp.continuous_apply 2 (fun _ : X => ℝ) x).comp G.continuous
    obtain ⟨v, ⟨hv0, hv⟩, -⟩ := (diffusionPathExistsUnique X B U hB hU.contDiff hU.semiconvex).2 (fun x s => G s x) hw u
    exact ⟨v, hv0, hv.continuous, fun t => hv0 ▸ hid (fun x s => G s x) G (fun _ => rfl) v hv t⟩
  refine ⟨S, hS, hid, fun f hf hfc hf2 t => average_ae_eq hB hU hS (fun u G => ?_) (fun u G => ?_) hcomp hf hfc hf2 t⟩
  · obtain ⟨v, _, hv, h⟩ := hpath u G
    exact hv.congr h
  · obtain ⟨v, h0, _, h⟩ := hpath u G
    rw [← h 0, h0]

open scoped ContDiff in
omit [DecidableEq X] in
private theorem memLp_test {μ : Measure (X → ℝ)} [IsFiniteMeasure μ] {F : (X → ℝ) → ℝ} (h₁ : ContDiff ℝ ∞ F) (h₂ : HasCompactSupport F) : MemLp F 2 μ :=
  h₁.continuous.memLp_of_hasCompactSupport h₂

/-- `∫ h(u) f(S t u w) = ⟨h, e^{t𝓛} f⟩` for all `f, h ∈ L²`. -/
private theorem integral_flow {W : Type*} [TopologicalSpace W] [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W] {m : Measure W} [IsProbabilityMeasure m]
    {S : ℝ≥0 → (X → ℝ) → W → X → ℝ} {B : Matrix X X ℝ} (hB : IsUnit B.det) {U : (X → ℝ) → ℝ} (hU : IsGibbsEnergy U) (hS : RandomFlow (gibbsMeasure U) m S) (t : ℝ≥0)
    (hav : ∀ (f : (X → ℝ) → ℝ), ContDiff ℝ 1 f → HasCompactSupport f → ∀ hf : MemLp f 2 (gibbsMeasure U),
      DiffusionGradient.average m S t f =ᵐ[gibbsMeasure U] diffusionSemigroup B (gibbsMeasure U) t hf.toLp) (f h : Lp ℝ 2 (gibbsMeasure U)) :
    Integrable (fun z : (X → ℝ) × W => h z.1 * f (S t z.1 z.2)) ((gibbsMeasure U).prod m) ∧
      ∫ z : (X → ℝ) × W, h z.1 * f (S t z.1 z.2) ∂(gibbsMeasure U).prod m = ⟪h, diffusionSemigroup B (gibbsMeasure U) t f⟫_ℝ := by
  have hP := hU.isProbabilityMeasure
  have hprop := (diffusionSemigroupProperties X B U hB hU.contDiff (gibbsMeasure U) rfl hP).2
  have hSm : MeasurePreserving (fun z : (X → ℝ) × W => S t z.1 z.2) ((gibbsMeasure U).prod m) (gibbsMeasure U) := ⟨hS.measurable t, hS.invariant t⟩
  have hfst : MeasurePreserving (Prod.fst : (X → ℝ) × W → X → ℝ) ((gibbsMeasure U).prod m) (gibbsMeasure U) := measurePreserving_fst
  let K := (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ _ hSm).toContinuousLinearMap
  let J := (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ _ hfst).toContinuousLinearMap
  have hK (f : Lp ℝ 2 (gibbsMeasure U)) : K f =ᵐ[(gibbsMeasure U).prod m] fun z => f (S t z.1 z.2) := Lp.coeFn_compMeasurePreserving f hSm
  have hJ (h : Lp ℝ 2 (gibbsMeasure U)) : J h =ᵐ[(gibbsMeasure U).prod m] fun z => h z.1 := Lp.coeFn_compMeasurePreserving h hfst
  have hi (f h : Lp ℝ 2 (gibbsMeasure U)) : Integrable (fun z : (X → ℝ) × W => h z.1 * f (S t z.1 z.2)) ((gibbsMeasure U).prod m) := by
    refine (L2.integrable_inner (𝕜 := ℝ) (J h) (K f)).congr ?_
    filter_upwards [hK f, hJ h] with z h1 h2
    rw [h1, h2]
    exact mul_comm _ _
  have hinner (f h : Lp ℝ 2 (gibbsMeasure U)) : ⟪J h, K f⟫_ℝ = ∫ z : (X → ℝ) × W, h z.1 * f (S t z.1 z.2) ∂(gibbsMeasure U).prod m := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hK f, hJ h] with z h1 h2
    rw [h1, h2]
    exact mul_comm _ _
  refine ⟨hi f h, ?_⟩
  -- the difference is orthogonal to the test functions
  let g := ContinuousLinearMap.adjoint K (J h) - diffusionSemigroup B (gibbsMeasure U) t h
  have hg (f : Lp ℝ 2 (gibbsMeasure U)) : ⟪g, f⟫_ℝ = ⟪J h, K f⟫_ℝ - ⟪h, diffusionSemigroup B (gibbsMeasure U) t f⟫_ℝ := by
    rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left, (hprop f).2.2.2.1 t h t.2]
  have hg0 : g = 0 := by
    refine Lp.eq_zero_iff_ae_eq_zero.2 (ae_eq_zero_of_integral_contDiff_smul_eq_zero ((Lp.memLp g).integrable one_le_two).locallyIntegrable fun F h₁ h₂ => ?_)
    have hF : MemLp F 2 (gibbsMeasure U) := memLp_test h₁ h₂
    have e1 : ∫ x, F x • g x ∂gibbsMeasure U = ⟪g, hF.toLp⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hF.coeFn_toLp] with x hx
      rw [hx]
      rfl
    have hFi := hi hF.toLp h
    have e2 : (fun z : (X → ℝ) × W => h z.1 * hF.toLp F (S t z.1 z.2)) =ᵐ[(gibbsMeasure U).prod m] fun z => h z.1 * F (S t z.1 z.2) := by
      filter_upwards [hSm.quasiMeasurePreserving.ae_eq_comp hF.coeFn_toLp] with z hz
      exact congrArg (h z.1 * ·) hz
    rw [e1, hg, hinner, integral_congr_ae e2, integral_prod _ (hFi.congr e2), sub_eq_zero, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hav F (h₁.of_le (by simp)) h₂ hF] with x hx
    rw [← hx, integral_const_mul]
    exact mul_comm _ _
  have h3 := hg f
  rw [hg0, inner_zero_left] at h3
  rw [← hinner]
  exact sub_eq_zero.1 h3.symm

/-- **The semigroup of the form is that of the dynamics.** -/
public theorem diffusionSemigroupOfDynamics : Phi44Eps.DiffusionSemigroupOfDynamics.Stmt := by
  intro X _ _ B U hB hU Ω _ P _ W
  have hprob := hU.isProbabilityMeasure
  obtain ⟨S, hS, hid, hav⟩ := exists_flow hB hU
  have hmain (t : ℝ≥0) := integral_flow hB hU hS t fun f h₁ h₂ h₃ => hav f h₁ h₂ h₃ t
  refine ⟨fun φ hφ f h t => ?_, fun Φ hΦ f hf t => ?_⟩
  · -- the initial field and the path of the noise have the law `μ ⊗ m`
    have hS2 : Measurable (WithLp.toLp 2 : (X → ℝ) → EuclideanSpace ℝ X) := (PiLp.continuous_toLp 2 _).measurable
    have hSo : Measurable (WithLp.ofLp : EuclideanSpace ℝ X → X → ℝ) := (PiLp.continuous_ofLp 2 _).measurable
    obtain ⟨h1, h2⟩ := map_initial_noiseDriver hφ.data hS2
    have hZ : AEMeasurable (fun ω => (φ 0 ω, noiseDriver W ω)) P := (hSo.prodMap measurable_id).comp_aemeasurable h1
    have hlaw : P.map (fun ω => (φ 0 ω, noiseDriver W ω)) = (gibbsMeasure U).prod (Wiener.wienerMeasure X) := by
      have e : (fun ω => (φ 0 ω, noiseDriver W ω)) = Prod.map (WithLp.ofLp : EuclideanSpace ℝ X → X → ℝ) id ∘ fun ω => (WithLp.toLp 2 (φ 0 ω), noiseDriver W ω) := rfl
      rw [e, ← AEMeasurable.map_map_of_aemeasurable (hSo.prodMap measurable_id).aemeasurable h1, h2, ← Measure.map_prod_map _ _ hSo measurable_id, Measure.map_map hSo hS2, Measure.map_id]
      congr 1
      exact Measure.map_id
    have hsol : (fun ω => h (φ 0 ω) * f (φ t ω)) =ᵐ[P] (fun z : (X → ℝ) × Wiener.WienerPath X => h z.1 * f (S t z.1 z.2)) ∘ fun ω => (φ 0 ω, noiseDriver W ω) := by
      filter_upwards [ae_continuous_noise hφ.data.noise, hφ.solution] with ω hω hs
      rw [Function.comp_apply, hid (noisePath W ω) (noiseDriver W ω) (noiseDriver_apply hω) (fun t => φ t ω) hs t]
    obtain ⟨h3, h4⟩ := hmain t f h
    rw [← hlaw] at h3 h4
    refine ⟨((integrable_map_measure h3.aestronglyMeasurable hZ).1 h3).congr hsol.symm, ?_⟩
    rw [observableCorr, Real.toNNReal_coe, integral_congr_ae hsol, ← h4, integral_map hZ h3.aestronglyMeasurable]
    rfl
  · have hZ : AEMeasurable (noiseDriver W) P := aemeasurable_noiseDriver hΦ.noise
    have hlaw := map_noiseDriver hΦ.noise
    have hflow : ∀ᵐ ω ∂P, ∀ u, Φ ω u t = S t u (noiseDriver W ω) := by
      filter_upwards [ae_continuous_noise hΦ.noise, hΦ.solution] with ω hω hs u
      have h := hid (noisePath W ω) (noiseDriver W ω) (noiseDriver_apply hω) (Φ ω u) (hs u).2 t
      rwa [(hs u).1] at h
    have hSm : MeasurePreserving (fun z : (X → ℝ) × Wiener.WienerPath X => S t z.1 z.2) ((gibbsMeasure U).prod (Wiener.wienerMeasure X)) (gibbsMeasure U) :=
      ⟨hS.measurable t, hS.invariant t⟩
    have hfi : Integrable (fun z : (X → ℝ) × Wiener.WienerPath X => f (S t z.1 z.2)) ((gibbsMeasure U).prod (Wiener.wienerMeasure X)) :=
      hSm.integrable_comp_of_integrable (hf.integrable one_le_two)
    -- the average is the semigroup, tested against smooth functions
    have hae : ∀ᵐ u ∂gibbsMeasure U, diffusionSemigroup B (gibbsMeasure U) t hf.toLp u = ∫ w, f (S t u w) ∂Wiener.wienerMeasure X := by
      refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).integrable one_le_two).locallyIntegrable hfi.integral_prod_left.locallyIntegrable fun F h₁ h₂ => ?_
      have hF : MemLp F 2 (gibbsMeasure U) := memLp_test h₁ h₂
      obtain ⟨h3, h4⟩ := hmain t hf.toLp hF.toLp
      have e : (fun z : (X → ℝ) × Wiener.WienerPath X => hF.toLp F z.1 * hf.toLp f (S t z.1 z.2)) =ᵐ[(gibbsMeasure U).prod (Wiener.wienerMeasure X)] fun z => F z.1 * f (S t z.1 z.2) := by
        filter_upwards [hSm.quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp, Measure.quasiMeasurePreserving_fst.ae_eq_comp hF.coeFn_toLp] with z h5 h6
        exact congrArg₂ (· * ·) h6 h5
      rw [integral_congr_ae e, integral_prod _ (h3.congr e), L2.inner_def] at h4
      simp only [integral_const_mul] at h4
      simp only [smul_eq_mul]
      rw [h4]
      refine integral_congr_ae ?_
      filter_upwards [hF.coeFn_toLp] with u hu
      rw [hu]
      exact mul_comm _ _
    filter_upwards [hae, hfi.prod_right_ae] with u h1 h2
    have he : (fun ω => f (Φ ω u t)) =ᵐ[P] (fun w => f (S t u w)) ∘ noiseDriver W := hflow.mono fun ω h => congrArg f (h u)
    rw [← hlaw] at h1 h2
    refine ⟨((integrable_map_measure h2.aestronglyMeasurable hZ).1 h2).congr he.symm, ?_⟩
    rw [h1, flowAverage, integral_congr_ae he, integral_map hZ h2.aestronglyMeasurable]
    rfl

end Phi44Eps.Proofs
