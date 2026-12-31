module

public import Phi44.Proofs.P1.Couple.LimitPair

/-! Upper estimates with arbitrary error suffice for the limiting coupling,
as used after the Riemann sum at paper line 3354. -/

namespace Phi44.Proofs

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

private theorem max_cost_tendsto {s : ℕ → ℝ≥0∞} {R : ℝ≥0∞}
    (h : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, s n ≤ R + ENNReal.ofReal ε) :
    Tendsto (fun n => max (s n) R) atTop (𝓝 R) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun _ => ha.trans_le (le_max_right _ _),
    fun b hb => ?_⟩
  have hh : Tendsto (fun ε : ℝ => R + ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 R) := by
    have hh := ((continuous_const : Continuous (fun _ : ℝ => R)).add ENNReal.continuous_ofReal).continuousAt
      (x := (0 : ℝ))
    change Tendsto (fun ε : ℝ => R + ENNReal.ofReal ε) (𝓝 0) (𝓝 (R + ENNReal.ofReal 0)) at hh
    rw [ENNReal.ofReal_zero, add_zero] at hh
    exact hh.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε, hε'⟩ := (hpos.and (hh.eventually (gt_mem_nhds hb))).exists
  filter_upwards [h ε hε] with n hn
  exact max_lt (hn.trans_lt hε') hb

/-- The locally convergent stationary Gaussian comparison couples pass to
the limit if their eventual costs lie below the claimed bound plus an
arbitrary positive error. -/
public theorem coupling_pair_limit_of_eventual_upper (P : ℕ → ProbabilityMeasure (Field × Field))
    (μ : Measure Field) [IsProbabilityMeasure μ] (K : ℕ → Site → Site → ℝ)
    (Klim : Site → Site → ℝ)
    (hμ : ConvergesLocallyWithMoments (fun n => (P n).toMeasure.map Prod.fst) μ)
    (hG : ∀ n, IsCenteredGaussianField ((P n).toMeasure.map Prod.snd) (K n))
    (hK : ∀ x y, Tendsto (fun n => K n x y) atTop (𝓝 (Klim x y)))
    (hshift : ∀ n y, (P n).toMeasure.map
      (fun p => (shiftField y p.1, shiftField y p.2)) = (P n).toMeasure)
    (C₁ C₂ : Site → ℝ≥0)
    (h₁ : ∀ n x, (∫⁻ p, ENNReal.ofReal |p.1 x| ∂(P n).toMeasure) ≤ C₁ x)
    (h₂ : ∀ n x, (∫⁻ p, ENNReal.ofReal |p.2 x| ∂(P n).toMeasure) ≤ C₂ x)
    (R : (Site →₀ ℝ) → ℝ≥0∞)
    (hcost : ∀ v, ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      (∫⁻ p, ENNReal.ofReal (finsuppPairing v (p.1 - p.2) ^ 2) ∂(P n).toMeasure) ≤ R v + ENNReal.ofReal ε) :
    ∃ Q : Measure (Field × Field × Field), IsProbabilityMeasure Q ∧ IsShiftInvariant Q ∧
      Q.map Prod.fst = μ ∧ IsCenteredGaussianField (Q.map (fun t => t.2.2)) Klim ∧
      (∀ v, (∫⁻ t, ENNReal.ofReal (finsuppPairing v (t.1 - t.2.2) ^ 2) ∂Q) ≤ R v) := by
  let s (v : Site →₀ ℝ) (n : ℕ) :=
    ∫⁻ p, ENNReal.ofReal (finsuppPairing v (p.1 - p.2) ^ 2) ∂(P n).toMeasure
  exact coupling_pair_limit P μ K Klim hμ hG hK hshift C₁ C₂ h₁ h₂ R (fun v n => max (s v n) (R v))
    (fun v => max_cost_tendsto (hcost v)) (fun v => Eventually.of_forall fun _ => le_max_left _ _)

end Phi44.Proofs
