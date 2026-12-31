module

public import SigmaModel.Proofs.Moves.ObservationSelectors.Flow
public import SigmaModel.Proofs.Moves.ObservationSelectors.Mixture

/-!
# One spin candidate for CompactObservationSelectors
P2:L1708–1714, L1722.

The fixed mark is a spherical direction. The weight is supplied by the local tests.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.MovesInitialSelectors

namespace SigmaModel.CompactObservationSelectors

noncomputable section

variable {g : Grid} {n : ℕ}

abbrev State (g : Grid) (n : ℕ) := Config g.X n × Config g.Y n

/-- The spin candidate with cutoff η and a supplied failure weight. -/
@[expose] def flowCandidate (M : MeanTransport n) (φ : ℝ → ℝ) (hn : 3 ≤ n)
    (η : g.X → ℝ) (t₀ : ℝ) (w : State g n × Sph n → ℝ)
    (centre : g.Y) (moving patch : Finset g.Y) : MoveRule g.X g.Y g.Y g.index id n where
  Mark := Sph n
  markTopology := inferInstance
  markMeasurable := inferInstance
  reference := sphUnif n
  kind _ := .flow
  centre := centre
  moving := moving
  patch := patch
  pass _ := 1
  fail := w
  fineMap z := fineFlow hn η z t₀
  fibreMap z q := M.carry φ q (fineFlow hn η z t₀ q)
  path z t r := observedFlow M φ hn η z (t₀ * t) r

variable {M : MeanTransport n} {φ : ℝ → ℝ} {hn : 3 ≤ n} {η : g.X → ℝ} {t₀ : ℝ}
variable {w : State g n × Sph n → ℝ} {centre : g.Y} {moving patch : Finset g.Y}

local notation "flowRule" => flowCandidate M φ hn η t₀ w centre moving patch

theorem flowCandidate_map (z : Sph n) :
    (flowRule).map z = observedFlow M φ hn η z t₀ := rfl

theorem flowCandidate_path (z : Sph n) (t : ℝ) (r : State g n) :
    (flowRule).path z t r = observedFlow M φ hn η z (t₀ * t) r := rfl

theorem flowCandidate_inv (z : Sph n) :
    ((flowRule).map z).symm = observedFlow M φ hn η z (-t₀) := by
  rw [flowCandidate_map, observedFlow_neg]

theorem isSelector_flowCandidate (hw : Measurable w) (hpos : ∀ a, 0 ≤ w a) :
    (flowRule).IsSelector := by
  have hmap : Continuous fun a : Sph n × State g n => (flowRule).map a.1 a.2 := by
    simp only [flowCandidate_map]
    exact continuous_observedFlow M φ hn η continuous_const continuous_fst continuous_snd
  have hinv : Continuous fun a : Sph n × State g n => ((flowRule).map a.1).symm a.2 := by
    simp only [flowCandidate_inv]
    exact continuous_observedFlow M φ hn η continuous_const continuous_fst continuous_snd
  have hpath : Continuous fun a : Sph n × ℝ × State g n => (flowRule).path a.1 a.2.1 a.2.2 := by
    simp only [flowCandidate_path]
    exact continuous_observedFlow M φ hn η
      ((continuous_fst.comp continuous_snd).const_mul t₀)
      continuous_fst (continuous_snd.comp continuous_snd)
  exact ⟨fun _ => rfl, isProbabilityMeasure_sphUnif (by omega),
    inferInstanceAs (BorelSpace (Sph n)),
    ⟨inferInstanceAs (CompactSpace (Sph n)), hinv, fun _ h => MoveKind.noConfusion h⟩,
    hw, hmap.measurable, hinv.measurable, hpath.measurable, hpos⟩

theorem blockMaps_flowCandidate : (flowRule).BlockMaps := by
  intro (z : Sph n)
  rw [flowCandidate_inv (w := w) (centre := centre) (moving := moving) (patch := patch) z,
    flowCandidate_map (w := w) (centre := centre) (moving := moving) (patch := patch) z]
  exact ⟨observedFlow_blockwise M φ hn η z t₀, observedFlow_blockwise M φ hn η z (-t₀)⟩

theorem rotationEquivariant_flowCandidate
    (hw : ∀ (o : Amb n ≃ₗᵢ[ℝ] Amb n) (r : State g n) (z : Sph n),
      w ((rotConfig o r.1, rotConfig o r.2), rotSpin o z) = w (r, z)) :
    (flowRule).RotationEquivariant := by
  intro o
  refine ⟨rotMark o, Bg.SphereUniform.proof n o, fun r z => ⟨rfl, rfl, hw o r z, ?_⟩⟩
  exact observedFlow_rot M φ hn η z t₀ o r

theorem local_flowCandidate (hm : moving ⊆ patch) (hη : ∀ x, g.index x ∉ moving → η x = 0)
    (hw : ∀ (r r' : State g n),
      (∀ x, g.index x ∈ patch → r.1 x = r'.1 x) →
      (∀ Y, Y ∈ patch → r.2 Y = r'.2 Y) → ∀ z, w (r, z) = w (r', z)) :
    (flowRule).Local := by
  refine ⟨hm, fun r (z : Sph n) x hx => ?_, fun r (z : Sph n) Y hY => ?_, fun r r' hq hV => ?_⟩
  · rw [flowCandidate_map, observedFlow, MeanTransport.lift_apply]
    exact fineFlow_fixed hn z t₀ r.1 (hη x hx)
  · rw [flowCandidate_map, observedFlow]
    exact M.lift_fixed φ _ (fun q x hx => fineFlow_fixed hn z t₀ q (hη x hx)) r hY
  · refine ⟨rfl, hw r r' hq hV, ?_, ?_⟩
    · intro (z : Sph n) x hx
      have h := observedFlow_blockwise M φ hn η z t₀ (g.index x) r r'
        (fun x' h => hq x' (h ▸ hm hx)) (fun Y h => hV Y (h ▸ hm hx))
      rw [flowCandidate_map (w := w) (centre := centre) (moving := moving) (patch := patch) z]
      exact h.1 x rfl
    · intro (z : Sph n) Y hY
      have h := observedFlow_blockwise M φ hn η z t₀ Y r r'
        (fun x hx => hq x (hx ▸ hm hY)) (fun Y' h => hV Y' (h ▸ hm hY))
      rw [flowCandidate_map (w := w) (centre := centre) (moving := moving) (patch := patch) z]
      exact h.2 Y rfl

/-- A weight uniformly bounded below on a measurable direction set gives a mass bound. -/
theorem mass_of_direction_set (h : ∀ a, 0 ≤ w a) (hw : Measurable w)
    (hw₁ : ∀ a, w a ≤ 1) (r : State g n) {S : Set (Sph n)} (hS : MeasurableSet S)
    {a μ : ℝ} (ha : 0 ≤ a) (hμ : 0 ≤ μ) (hprob : ENNReal.ofReal μ ≤ sphUnif n S)
    (hweight : ∀ z ∈ S, a ≤ w (r, z)) :
    a * μ ≤ (flowRule).mass r := by
  have hprobability : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif (by omega)
  have hint : Integrable (fun z => w (r, z)) (sphUnif n) := by
    apply Integrable.of_bound (hw.comp measurable_prodMk_left).aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun z => by
      change ‖w (r, z)‖ ≤ 1
      rw [Real.norm_of_nonneg (h (r, z))]
      exact hw₁ (r, z)
  have hmass : μ ≤ (sphUnif n).real S := by
    have hz := ENNReal.toReal_mono (measure_ne_top (sphUnif n) S) hprob
    rwa [ENNReal.toReal_ofReal hμ] at hz
  change a * μ ≤ ∫ z, w (r, z) ∂sphUnif n
  refine (mul_le_mul_of_nonneg_left hmass ha).trans ?_
  rw [mul_comm a]
  change (sphUnif n).real S • a ≤ _
  rw [← setIntegral_const, ← integral_indicator hS]
  exact integral_mono ((integrable_const a).indicator hS) hint fun z => by
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz]
      exact hweight z hz
    · rw [Set.indicator_of_notMem hz]
      exact h (r, z)

end
end SigmaModel.CompactObservationSelectors


