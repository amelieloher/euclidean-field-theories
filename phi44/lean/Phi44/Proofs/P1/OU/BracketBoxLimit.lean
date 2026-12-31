module

public import Phi44.Proofs.P1.OU.BracketBox
public import Phi44.Proofs.P1.OU.BracketLocalLimit

/-!
# Consecutive volume and scale limits of localized bracket averages

For a fixed bounded continuous local function, let the volume tend to
infinity at each fixed observation scale. The resulting local brackets
concentrate by mixing as the observation scale grows, as in line 4987.
-/

open Filter MeasureTheory ProbabilityTheory Topology

namespace Phi44.Proofs

/-- The box-truncated weighted local observable has small centered absolute
deviation for all large scales and then all sufficiently large volumes. -/
public theorem ou_local_box_bracket_two_limits
    {μ : ℕ → Measure Field} {ν : Measure Field} [∀ M, IsProbabilityMeasure (μ M)]
    [IsProbabilityMeasure ν] (hLocal : ConvergesLocallyWithMoments μ ν)
    (hShift : IsTranslationInvariant ν) (hMix : IsMixing ν)
    (s : Finset Site) (f : (s → ℝ) → ℝ) (hf : Continuous f)
    {B : ℝ} (hB : ∀ z, |f z| ≤ B) (h : SchwartzTestFn) {a : ℝ} (ha : 0 ≤ a)
    {ε : ℝ} (hε : 0 < ε) :
    let Θ := fun (R : ℝ) φ => ∑ x ∈ box ⌊a * R⌋₊,
      (R⁻¹) ^ 4 * (h (R⁻¹ • WithLp.toLp 2 (fun k : Fin 4 => (x k : ℝ)))) ^ 2 *
        f (restrictTo s (shiftField x φ))
    ∀ᶠ R in atTop, ∀ᶠ M in atTop,
      (∫ φ, |Θ R φ - ∫ ψ, Θ R ψ ∂μ M| ∂μ M) < ε := by
  intro Θ
  have hLim := ou_box_bracket_centered_L1 hShift hMix s f hf.measurable hB h ha
  have hε' : 0 < ε / 2 := half_pos hε
  have he : Set.Iio (ε / 2) ∈ 𝓝 (0 : ℝ) := gt_mem_nhds hε'
  filter_upwards [hLim.eventually he] with R hR
  change (∫ φ, |Θ R φ - ∫ ψ, Θ R ψ ∂ν| ∂ν) < ε / 2 at hR
  let w := fun x : Site => (R⁻¹) ^ 4 * (h (R⁻¹ • WithLp.toLp 2 (fun k : Fin 4 => (x k : ℝ)))) ^ 2
  obtain ⟨S, F, hF, hFbound, hFeq⟩ := ou_local_translates (box ⌊a * R⌋₊) s w f hf hB
  have hFθ : (fun φ => F (restrictTo S φ)) = Θ R := funext hFeq
  have hVol := ou_local_centered_L1_tendsto hLocal S F hF hFbound
  dsimp only at hVol
  simp only [show ∀ φ, F (restrictTo S φ) = Θ R φ from congrFun hFθ] at hVol
  have hTarget : Set.Iio ε ∈ 𝓝 (∫ φ, |Θ R φ - ∫ ψ, Θ R ψ ∂ν| ∂ν) :=
    gt_mem_nhds (hR.trans (half_lt_self hε))
  exact hVol.eventually hTarget

end Phi44.Proofs
