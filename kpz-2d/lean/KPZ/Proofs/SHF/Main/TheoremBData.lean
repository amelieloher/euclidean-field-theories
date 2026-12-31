module

public import KPZ.Statements.SHF.Stationary
import KPZ.Proofs.Closed.FoundationsStationarySolution
import KPZ.Proofs.Foundations.Noise.Existence
import KPZ.Proofs.Foundations.Noise.RegularVersion
import KPZ.Proofs.Foundations.NoiseLaws.NoiseProduct
import KPZ.Proofs.SHF.TwoFutures

/-!
# The hypotheses of Theorem B of the SHF paper can be met

Theorem B (`KPZ.SHF.theoremB`) is stated for the limit data of two futures (`TwoFutureConclusions`). This file shows that
such data exist at every `θ`: a two-future sequence exists (two independent regular white noises on each torus, with the
stationary solution of the first), and Corollary 4.2 (`KPZ.SHF.twoFutures`) gives the limit data along a subsequence.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace KPZ.SHF

/-- Two independent regular white noises of side `l > 0` on one probability space. -/
theorem exists_two_regularNoises (l : ℝ≥0∞) (hl : 0 < l) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ ξ' : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P ∧ IsRegularWhiteNoise l ξ' P ∧
      Indep (noiseSigma ξ' Set.univ) (noiseSigma ξ Set.univ) P := by
  obtain ⟨Ω, m, P, ξ₀, hP, hξ₀⟩ := KPZ.Foundations.whiteNoiseExists l hl
  obtain ⟨ξ, hξ, -⟩ := KPZ.Foundations.regularVersion l Ω P ξ₀ hξ₀
  obtain ⟨h1, h2, hind⟩ := KPZ.Foundations.noiseProduct l Ω P ξ hξ Ω P ξ hξ
  refine ⟨Ω × Ω, inferInstance, P.prod P, inferInstance, fun h p => ξ h p.1, fun h p => ξ h p.2,
    h1, h2, ?_⟩
  refine (indep_of_indep_of_le_left hind ?_).symm
  refine iSup₂_le fun f _ => ?_
  rintro _ ⟨B, hB, rfl⟩
  exact ⟨ξ f ⁻¹' B, (hξ.measurable_uncurry.of_uncurry_left (x := f)) hB, rfl⟩

/-- **Two-future sequences exist** at every length `R > 0`. -/
public theorem twoFutureSequence_nonempty (η : Mollifier) (R : ℝ) (hR : 0 < R) :
    Nonempty (TwoFutureSequence η R) := by
  let side : ℕ → ℝ := fun k => (k : ℝ) + 8 + R
  have hside : ∀ k, 0 < side k := fun k => by positivity
  choose Ω m P hP ξ ξ' hξ hξ' hind using fun k => exists_two_regularNoises (ENNReal.ofReal (side k))
    (ENNReal.ofReal_pos.2 (hside k))
  let eps : ℕ → ℝ := fun k => R * Real.exp (-((k : ℝ) + 1))
  let v : ℕ → ℝ := fun k => 2 * Real.pi / ((k : ℝ) + 1)
  have heps : ∀ k, 0 < eps k := fun k => by positivity
  have hv : ∀ k, 0 < v k := fun k => by positivity
  have hepsL : ∀ k, ENNReal.ofReal (eps k) ≤ ENNReal.ofReal (side k) := by
    intro k
    apply ENNReal.ofReal_le_ofReal
    have h1 : Real.exp (-((k : ℝ) + 1)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have : eps k ≤ R := mul_le_of_le_one_right hR.le h1
    simp only [side]; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  choose H hH using fun k =>
    (KPZ.Foundations.stationarySolution η (eps k) (v k) (ENNReal.ofReal (side k)) (heps k)
      (hv k).le (hepsL k) ENNReal.ofReal_lt_top (Ω k) (P k) (ξ k) (hξ k)).1
  have hte : Tendsto eps atTop (𝓝 0) := by
    have : Tendsto (fun k : ℕ => -((k : ℝ) + 1)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have h := (Real.tendsto_exp_atBot.comp this).const_mul R
    rw [mul_zero] at h
    exact h
  have hts : Tendsto side atTop atTop := tendsto_atTop_add_const_right _ R
      (tendsto_atTop_add_const_right _ 8 tendsto_natCast_atTop_atTop)
  have hlen : ∀ k, lengthOf (eps k) (v k) = R := by
    intro k
    simp only [lengthOf, eps, v]
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [mul_assoc, ← Real.exp_add]
    have : -((k : ℝ) + 1) + 2 * Real.pi / (2 * Real.pi / ((k : ℝ) + 1)) = 0 := by
      field_simp; ring
    rw [this, Real.exp_zero, mul_one]
  exact ⟨TwoFutureSequence.mk (StationarySequence.mk eps v side heps hv hte hts hlen Ω m P hP ξ hξ
    H hH) ξ' hξ' hind⟩

/-- **The hypotheses of Theorem B can be met**: at every `θ` there are a two-future sequence, a strictly increasing
subsequence and limit data with `TwoFutureConclusions` (Corollary 4.2). -/
public theorem theoremB_hypotheses (η : Mollifier) (θ : ℝ) :
    ∃ (S : TwoFutureSequence η (unitLength η θ)) (φ : ℕ → ℕ), StrictMono φ ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (ν1 ν2 : ℝ≥0 → Ω → Measure Plane) (Z1 Z2 : Flow Ω)
        (Ψ : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane),
        TwoFutureConclusions η θ S φ P ν1 ν2 Z1 Z2 Ψ := by
  obtain ⟨S⟩ := twoFutureSequence_nonempty η (unitLength η θ) (Real.exp_pos _)
  obtain ⟨ψ, hψ, Ω, m, P, hP, ν1, ν2, Z1, Z2, Ψ, h⟩ := twoFutures η θ S id strictMono_id
  exact ⟨S, id ∘ ψ, strictMono_id.comp hψ, Ω, m, P, hP, ν1, ν2, Z1, Z2, Ψ, h⟩

end KPZ.SHF
