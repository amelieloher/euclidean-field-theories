module

public import Phi44Eps.Statements.Foundations.FndB.Diffusion
import Phi44Eps.Proofs.Foundations.DiffusionPath.ExistsUnique
import Phi44Eps.Proofs.Foundations.Noise.WithInitialField
import Phi44Eps.Proofs.Foundations.Reversible.DriverLaw
import Phi44Eps.Proofs.Foundations.Reversible.Model

/-!
# Diffusions are stationary and reversible

`DiffusionReversible.Stmt` (paper `paper/phi44eps.tex`, lines 5673, 6137, 7574, 8104). Every solution is, for
almost every sample, the same measurable function `H` of its initial field and its noise, and the law of this
pair is the product of `e^{-U}` and the Wiener measure. So the paths of all solutions have one law. The process
is reversible on every interval `[s, s + d]` (`exists_reversibleModel`); two reversals, on `[0, s + d]` and on
`[s, s + d]`, give the shift by `s`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Phi44Eps.Proofs

open Reversible

/-- The diffusion with the energy `U` is stationary and reversible for `e^{-U}`, and its paths have one law. -/
public theorem diffusionReversible : DiffusionReversible.Stmt := by
  intro X _ _ B U hB hU
  have hprob := hU.isProbabilityMeasure
  obtain ⟨H, hH, hid, hrev⟩ := exists_reversibleModel hB hU
  let Q := ((gibbsMeasure U).map (push B)).prod (Wiener.wienerMeasure X)
  have hEv (t : ℝ≥0) : Measurable fun z => H z t := (continuous_eval_const t).measurable.comp hH
  have hpush : Measurable (push B) := (push B).continuous.measurable
  -- every solution is `H` of its initial field and its noise
  have key : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : X → ℝ≥0 → Ω → ℝ)
      (φ : ℝ≥0 → Ω → X → ℝ), IsDiffusionFrom B U (gibbsMeasure U) W φ P →
      ∃ Z : Ω → EuclideanSpace ℝ X × Wiener.WienerPath X, AEMeasurable Z P ∧ P.map Z = Q ∧
        ∀ᵐ ω ∂P, ∀ t, φ t ω = H (Z ω) t := by
    intro Ω _ P _ W φ h
    obtain ⟨h1, h2⟩ := map_initial_noiseDriver h.data hpush
    refine ⟨_, h1, h2, ?_⟩
    filter_upwards [ae_continuous_noise h.data.noise, h.solution] with ω hω hs
    exact hid (noisePath W ω) (noiseDriver W ω) (noiseDriver_apply hω) (fun t => φ t ω) hs
  refine ⟨fun Ω _ P _ W φ h => ?_, ?_⟩
  · obtain ⟨Z, hZ, hPZ, hφ⟩ := key Ω P W φ h
    have hmeas (t : ℝ≥0) : AEMeasurable (φ t) P :=
      ((hEv t).comp_aemeasurable hZ).congr (by filter_upwards [hφ] with ω hω using (hω t).symm)
    have hfd (n : ℕ) (t : Fin n → ℝ≥0) :
        P.map (fun ω i => φ (t i) ω) = Q.map (fun z i => H z (t i)) := by
      have he : (fun ω i => φ (t i) ω) =ᵐ[P] (fun z (i : Fin n) => H z (t i)) ∘ Z := by
        filter_upwards [hφ] with ω hω
        funext i
        exact hω (t i)
      rw [Measure.map_congr he, ← hPZ,
        AEMeasurable.map_map_of_aemeasurable (measurable_pi_iff.2 fun i => hEv (t i)).aemeasurable hZ]
    refine ⟨⟨hmeas, fun s n t => ?_⟩, ⟨hmeas, fun T n t ht => ?_⟩⟩
    · let d : ℝ≥0 := Finset.univ.sup t
      have hd (i : Fin n) : t i ≤ d := Finset.le_sup (Finset.mem_univ i)
      have h1 := hrev s d n t hd
      have h2 := hrev 0 (s + d) n t fun i => (hd i).trans le_add_self
      simp only [zero_add] at h2
      rw [hfd n fun i => t i + s, hfd n t]
      simp only [add_comm _ s]
      exact h1.trans h2.symm
    · have h := hrev 0 T n t ht
      simp only [zero_add] at h
      rw [hfd n fun i => T - t i, hfd n t]
      exact h.symm
  · refine ⟨Q.map H, ?_, ?_⟩
    · obtain ⟨Ω, mΩ, P, W, φ₀, hP, hdata⟩ := noiseWithInitialField X (gibbsMeasure U)
      have hex (ω : Ω) (hω : ∀ x, Continuous fun t => W x t ω) :=
        (((diffusionPathExistsUnique X B U hB hU.contDiff hU.semiconvex).2 (noisePath W ω) hω (φ₀ ω)).exists)
      classical
      let φ : ℝ≥0 → Ω → X → ℝ := fun t ω =>
        if h : ∀ x, Continuous fun t => W x t ω then (hex ω h).choose t else φ₀ ω
      have h0 : φ 0 = φ₀ := by
        funext ω
        by_cases h : ∀ x, Continuous fun t => W x t ω
        · simp only [φ, h, implies_true, ↓reduceDIte]
          exact (hex ω h).choose_spec.1
        · simp only [φ, h, ↓reduceDIte]
      have hsol : IsDiffusionFrom B U (gibbsMeasure U) W φ P := by
        refine ⟨by rwa [h0], ?_⟩
        filter_upwards [ae_continuous_noise hdata.noise] with ω hω
        have he : (fun t => φ t ω) = (hex ω hω).choose := by
          funext t
          simp only [φ, hω, implies_true, ↓reduceDIte]
        rw [he]
        exact (hex ω hω).choose_spec.2
      obtain ⟨Z, hZ, hPZ, hφ⟩ := key Ω P W φ hsol
      refine ⟨Ω, mΩ, P, W, φ, hP, hsol, H ∘ Z, ⟨hH.comp_aemeasurable hZ, ?_⟩, ?_⟩
      · rw [← hPZ, AEMeasurable.map_map_of_aemeasurable hH.aemeasurable hZ]
      · filter_upwards [hφ] with ω hω t using (hω t).symm
    · rintro Q' ⟨Ω, mΩ, P, W, φ, hP, hsol, Y, hY, hYφ⟩
      obtain ⟨Z, hZ, hPZ, hφ⟩ := key Ω P W φ hsol
      have he : Y =ᵐ[P] H ∘ Z := by
        filter_upwards [hYφ, hφ] with ω h1 h2
        exact ContinuousMap.ext fun t => (h1 t).trans (h2 t)
      rw [← hY.map_eq, Measure.map_congr he, ← hPZ,
        AEMeasurable.map_map_of_aemeasurable hH.aemeasurable hZ]

end Phi44Eps.Proofs
