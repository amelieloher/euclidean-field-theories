module

public import Phi44Eps.Statements.Foundations.FndB.Diffusion
import Phi44Eps.Proofs.Foundations.DiffusionPath.ExistsUnique
import Phi44Eps.Proofs.Foundations.Forced.Compare
import Phi44Eps.Proofs.Foundations.Noise.WithInitialField
import Phi44Eps.Proofs.Foundations.Reversible.DriverLaw
import Phi44Eps.Proofs.Foundations.Reversible.Main
import Phi44Eps.Proofs.Foundations.SemigroupOfDynamics.Main

/-!
# Stationary diffusions with one noise, below a common diffusion

Paper `paper/phi44eps.tex`, lines 6679–6690. Three energies `U 0`, `U 1`, `U 2` have the same mobility, and the drifts of `U 0` and `U 1` are below the drift of `U 2` in the sense of the comparison
`ForcedEquation.partCompare.Stmt`. The initial fields have the stationary laws and are ordered, `η₀ ≤ η₂` and `η₁ ≤ η₂`. Then the order is preserved, and at every time the mean of `|η₀ - η₁|` is at most
the sum of the two differences of the stationary means.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Matrix InnerProductSpace

namespace Phi44Eps.Proofs

namespace StationaryPair

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The drift `b` at a site is at most the drift `b'` there, if the field of `b'` is larger and the two fields agree at the site. -/
@[expose] public def DriftBelow (B : Matrix X X ℝ) (U U' : (X → ℝ) → ℝ) : Prop :=
  ∀ (φ ψ : X → ℝ) (x : X), φ ≤ ψ → φ x = ψ x → diffusionDrift B U φ x ≤ diffusionDrift B U' ψ x

/-- The spins are integrable for the law of an energy. -/
public theorem integrable_eval {U : (X → ℝ) → ℝ} (hU : IsGibbsEnergy U) (x : X) : Integrable (fun φ : X → ℝ => φ x) (gibbsMeasure U) := by
  refine (hU.moments 1).mono' (measurable_pi_apply x).aestronglyMeasurable (ae_of_all _ fun φ => ?_)
  rw [pow_one]
  exact norm_le_pi_norm φ x

omit [Fintype X] [DecidableEq X] in
/-- The mean of a coordinate of a random field, from its law. -/
public theorem hasLaw_eval {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → X → ℝ} {ν : Measure (X → ℝ)} (h : HasLaw Z ν P) {x : X} (hx : Integrable (fun φ : X → ℝ => φ x) ν) :
    Integrable (fun ω => Z ω x) P ∧ ∫ ω, Z ω x ∂P = ∫ φ, φ x ∂ν := by
  refine ⟨?_, h.integral_comp (measurable_pi_apply x).aestronglyMeasurable⟩
  rw [← h.map_eq] at hx
  exact hx.comp_aemeasurable h.aemeasurable

omit [Fintype X] [DecidableEq X] in
/-- The laws of a stationary process do not depend on the time. -/
private theorem hasLaw_of_stationary {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : ℝ≥0 → Ω → X → ℝ} {ν : Measure (X → ℝ)} (h : IsStationaryProcess φ P) (h0 : HasLaw (φ 0) ν P)
    (t : ℝ≥0) : HasLaw (φ t) ν P := by
  refine ⟨h.aemeasurable t, ?_⟩
  have h1 := congrArg (Measure.map fun q : Fin 1 → X → ℝ => q 0) (h.map_shift t 1 fun _ => 0)
  rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply 0).aemeasurable (AEMeasurable.of_eval fun _ => h.aemeasurable _),
    AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply 0).aemeasurable (AEMeasurable.of_eval fun _ => h.aemeasurable _)] at h1
  simp only [Function.comp_def, zero_add] at h1
  exact h1.trans h0.map_eq

/-- **Coupled stationary diffusions**, for three energies with the same mobility. -/
public theorem exists_coupling {B : Matrix X X ℝ} (hB : IsUnit B.det) {U : Fin 3 → (X → ℝ) → ℝ} (hU : ∀ i, IsGibbsEnergy (U i)) (h0 : DriftBelow B (U 0) (U 2)) (h1 : DriftBelow B (U 1) (U 2))
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {η : Fin 3 → Ω₀ → X → ℝ} (hηm : ∀ i, Measurable (η i)) (hη : ∀ i, P₀.map (η i) = gibbsMeasure (U i))
    (hη0 : ∀ ω, η 0 ω ≤ η 2 ω) (hη1 : ∀ ω, η 1 ω ≤ η 2 ω) (t : ℝ≥0) :
    ∃ π : Measure (((X → ℝ) × (X → ℝ)) × ((X → ℝ) × (X → ℝ))), IsProbabilityMeasure π ∧
      (∀ f g : Lp ℝ 2 (gibbsMeasure (U 0)), Integrable (fun p => f p.1.1 * g p.1.2) π ∧
        ∫ p, f p.1.1 * g p.1.2 ∂π = ∫ φ, f φ * diffusionSemigroup B (gibbsMeasure (U 0)) t g φ ∂gibbsMeasure (U 0)) ∧
      (∀ f g : Lp ℝ 2 (gibbsMeasure (U 1)), Integrable (fun p => f p.2.1 * g p.2.2) π ∧
        ∫ p, f p.2.1 * g p.2.2 ∂π = ∫ φ, f φ * diffusionSemigroup B (gibbsMeasure (U 1)) t g φ ∂gibbsMeasure (U 1)) ∧
      ∀ x, let m : Fin 3 → ℝ := fun i => ∫ φ, φ x ∂gibbsMeasure (U i)
        Integrable (fun p => |p.1.1 x - p.2.1 x|) π ∧ Integrable (fun p => |p.1.2 x - p.2.2 x|) π ∧
        ∫ p, |p.1.1 x - p.2.1 x| ∂π ≤ (m 2 - m 0) + (m 2 - m 1) ∧ ∫ p, |p.1.2 x - p.2.2 x| ∂π ≤ (m 2 - m 0) + (m 2 - m 1) := by
  -- the initial fields as one field on `X × Fin 3`
  let E : Ω₀ → X × Fin 3 → ℝ := fun ω p => η p.2 ω p.1
  have hE : Measurable E := Measurable.of_eval fun p => (measurable_pi_apply p.1).comp (hηm p.2)
  have hμ : IsProbabilityMeasure (P₀.map E) := (Measure.isProbabilityMeasure_map_iff hE.aemeasurable).2 inferInstance
  obtain ⟨Ω, _, P, W', φ₀, hP, hd⟩ := noiseWithInitialField (X × Fin 3) (P₀.map E)
  let r (i : Fin 3) : (X × Fin 3 → ℝ) → X → ℝ := fun ψ x => ψ (x, i)
  have hr (i : Fin 3) : Measurable (r i) := Measurable.of_eval fun x => measurable_pi_apply _
  let W : X → ℝ≥0 → Ω → ℝ := fun x => W' (x, 0)
  have hW : IsSiteNoise W P := ⟨fun x => hd.noise.brownian (x, 0), hd.noise.indep.precomp (g := fun x : X => (x, (0 : Fin 3))) fun x y hxy => congrArg Prod.fst hxy⟩
  -- the solutions
  have hdis (i : Fin 3) := diffusionPathExistsUnique X B (U i) hB (hU i).contDiff (hU i).semiconvex
  have hex (i : Fin 3) (ω : Ω) : ∃ u : ℝ≥0 → X → ℝ, u 0 = r i (φ₀ ω) ∧ ((∀ x, Continuous fun t => W x t ω) → IsDiffusionPath B (U i) (noisePath W ω) u) := by
    by_cases h : ∀ x, Continuous fun t => W x t ω
    · obtain ⟨u, hu, -⟩ := (hdis i).2 (noisePath W ω) h (r i (φ₀ ω))
      exact ⟨u, hu.1, fun _ => hu.2⟩
    · exact ⟨fun _ => r i (φ₀ ω), rfl, fun h' => absurd h' h⟩
  choose u hu0 hu using hex
  let φ (i : Fin 3) (s : ℝ≥0) (ω : Ω) : X → ℝ := u i ω s
  have hφ0 (i : Fin 3) : φ i 0 = fun ω => r i (φ₀ ω) := funext fun ω => hu0 i ω
  have hsol (i : Fin 3) : ∀ᵐ ω ∂P, IsDiffusionPath B (U i) (noisePath W ω) fun s => φ i s ω := (Reversible.ae_continuous_noise hW).mono fun ω hω => hu i ω hω
  have hlaw (i : Fin 3) : HasLaw (φ i 0) (gibbsMeasure (U i)) P := by
    rw [hφ0]
    refine ⟨(hr i).comp_aemeasurable hd.initial_law.aemeasurable, ?_⟩
    have e := AEMeasurable.map_map_of_aemeasurable (hr i).aemeasurable hd.initial_law.aemeasurable
    rw [hd.initial_law.map_eq, Measure.map_map (hr i) hE] at e
    exact e.symm.trans (hη i)
  have hdiff (i : Fin 3) : IsDiffusionFrom B (U i) (gibbsMeasure (U i)) W (φ i) P := by
    refine ⟨⟨hW, hlaw i, ?_⟩, hsol i⟩
    rw [hφ0]
    exact hd.indep.comp (hr i) (ψ := fun w (x : X) => w (x, 0)) (Measurable.of_eval fun x => measurable_pi_apply _)
  have hstat (i : Fin 3) := ((diffusionReversible X B (U i) hB (hU i)).1 Ω P W (φ i) (hdiff i)).1
  have hlawt (i : Fin 3) (s : ℝ≥0) : HasLaw (φ i s) (gibbsMeasure (U i)) P := hasLaw_of_stationary (hstat i) (hlaw i) s
  -- the order
  have hord0 : ∀ᵐ ω ∂P, r 0 (φ₀ ω) ≤ r 2 (φ₀ ω) ∧ r 1 (φ₀ ω) ≤ r 2 (φ₀ ω) := by
    have hc : MeasurableSet {ψ : X × Fin 3 → ℝ | r 0 ψ ≤ r 2 ψ ∧ r 1 ψ ≤ r 2 ψ} := (measurableSet_le (hr 0) (hr 2)).inter (measurableSet_le (hr 1) (hr 2))
    have h2 : ∀ᵐ ψ ∂P₀.map E, r 0 ψ ≤ r 2 ψ ∧ r 1 ψ ≤ r 2 ψ := (ae_map_iff hE.aemeasurable hc).2 (ae_of_all _ fun ω => ⟨hη0 ω, hη1 ω⟩)
    rw [← hd.initial_law.map_eq] at h2
    exact ae_of_ae_map hd.initial_law.aemeasurable h2
  have hord : ∀ᵐ ω ∂P, ∀ s, φ 0 s ω ≤ φ 2 s ω ∧ φ 1 s ω ≤ φ 2 s ω := by
    filter_upwards [hord0, hsol 0, hsol 1, hsol 2] with ω ho s0 s1 s2 s
    refine ⟨forcedEquationCompare X _ _ (hdis 0).1.continuous (hdis 2).1.continuous (hdis 2).1.locallyLipschitz (fun _ => h0) _ _ _ s0 s2 ?_ s,
      forcedEquationCompare X _ _ (hdis 1).1.continuous (hdis 2).1.continuous (hdis 2).1.locallyLipschitz (fun _ => h1) _ _ _ s1 s2 ?_ s⟩
    · simpa only [hφ0] using ho.1
    · simpa only [hφ0] using ho.2
  -- the distance at one time
  have hint (i : Fin 3) (s : ℝ≥0) (x : X) : Integrable (fun ω => φ i s ω x) P ∧ ∫ ω, φ i s ω x ∂P = ∫ ψ, ψ x ∂gibbsMeasure (U i) :=
    hasLaw_eval (hlawt i s) (integrable_eval (hU i) x)
  have hdist (s : ℝ≥0) (x : X) : Integrable (fun ω => |φ 0 s ω x - φ 1 s ω x|) P ∧
      ∫ ω, |φ 0 s ω x - φ 1 s ω x| ∂P ≤ (∫ ψ, ψ x ∂gibbsMeasure (U 2) - ∫ ψ, ψ x ∂gibbsMeasure (U 0)) + (∫ ψ, ψ x ∂gibbsMeasure (U 2) - ∫ ψ, ψ x ∂gibbsMeasure (U 1)) := by
    have i0 := hint 0 s x
    have i1 := hint 1 s x
    have i2 := hint 2 s x
    refine ⟨(i0.1.sub i1.1).abs, ?_⟩
    rw [← i0.2, ← i1.2, ← i2.2, ← integral_sub i2.1 i0.1, ← integral_sub i2.1 i1.1]
    refine (integral_mono_ae (i0.1.sub i1.1).abs ((i2.1.sub i0.1).add (i2.1.sub i1.1)) (hord.mono fun ω hω => ?_)).trans_eq (integral_add (i2.1.sub i0.1) (i2.1.sub i1.1))
    have a0 := (hω s).1 x
    have a1 := (hω s).2 x
    change |φ 0 s ω x - φ 1 s ω x| ≤ (φ 2 s ω x - φ 0 s ω x) + (φ 2 s ω x - φ 1 s ω x)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  -- the law of the pairs
  let Z : Ω → ((X → ℝ) × (X → ℝ)) × ((X → ℝ) × (X → ℝ)) := fun ω => ((φ 0 0 ω, φ 0 t ω), (φ 1 0 ω, φ 1 t ω))
  have hZ : AEMeasurable Z P := ((hlawt 0 0).aemeasurable.prodMk (hlawt 0 t).aemeasurable).prodMk ((hlawt 1 0).aemeasurable.prodMk (hlawt 1 t).aemeasurable)
  have hsemi (i : Fin 3) (f g : Lp ℝ 2 (gibbsMeasure (U i))) : Integrable (fun ω => f (φ i 0 ω) * g (φ i t ω)) P ∧
      ∫ ω, f (φ i 0 ω) * g (φ i t ω) ∂P = ∫ ψ, f ψ * diffusionSemigroup B (gibbsMeasure (U i)) t g ψ ∂gibbsMeasure (U i) := by
    have h := (diffusionSemigroupOfDynamics X B (U i) hB (hU i) Ω P W).1 (φ i) (hdiff i) g f t
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    rw [observableCorr, Real.toNNReal_coe, L2.inner_def] at h2
    rw [h2]
    refine integral_congr_ae (ae_of_all _ fun ψ => ?_)
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hf (i : Fin 3) (f : Lp ℝ 2 (gibbsMeasure (U i))) : Measurable f := (Lp.stronglyMeasurable f).measurable
  have hmap {F : ((X → ℝ) × (X → ℝ)) × ((X → ℝ) × (X → ℝ)) → ℝ} (hF : Measurable F) (h : Integrable (fun ω => F (Z ω)) P) :
      Integrable F (P.map Z) ∧ ∫ p, F p ∂P.map Z = ∫ ω, F (Z ω) ∂P :=
    ⟨(integrable_map_measure hF.aestronglyMeasurable hZ).2 h, integral_map hZ hF.aestronglyMeasurable⟩
  refine ⟨P.map Z, (Measure.isProbabilityMeasure_map_iff hZ).2 inferInstance, fun f g => ?_, fun f g => ?_, fun x => ?_⟩
  · have h := hmap (F := fun p => f p.1.1 * g p.1.2) (((hf 0 f).comp (by fun_prop)).mul ((hf 0 g).comp (by fun_prop))) (hsemi 0 f g).1
    exact ⟨h.1, h.2.trans (hsemi 0 f g).2⟩
  · have h := hmap (F := fun p => f p.2.1 * g p.2.2) (((hf 1 f).comp (by fun_prop)).mul ((hf 1 g).comp (by fun_prop))) (hsemi 1 f g).1
    exact ⟨h.1, h.2.trans (hsemi 1 f g).2⟩
  · have h := hmap (F := fun p => |p.1.1 x - p.2.1 x|) (by fun_prop) (hdist 0 x).1
    have h' := hmap (F := fun p => |p.1.2 x - p.2.2 x|) (by fun_prop) (hdist t x).1
    exact ⟨h.1, h'.1, h.2.trans_le (hdist 0 x).2, h'.2.trans_le (hdist t x).2⟩

end StationaryPair

end Phi44Eps.Proofs
