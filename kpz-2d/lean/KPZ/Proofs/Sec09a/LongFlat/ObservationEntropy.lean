module

public import KPZ.Proofs.Sec09a.LongFlat.ObservationScales
public import KPZ.Defs.Sec09a.Information
public import KPZ.Statements.Sec08.Tails
import KPZ.Proofs.Sec09a.LongFlat.DyadicEntropy
import KPZ.Proofs.Sec09a.LongFlat.LocalMatch
import KPZ.Proofs.Sec09a.LongFlat.PositionMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entropy at the finest selected mesh

Use the sampled position's second moment and the mesh bound `4^{-i₀} N A(N) ≤ 4T^{1+δ}` of
Step 3 to control the entropy in Step 4 of the proof of Lemma 9.13.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.LongFlat

private theorem squareIndex_zero_point (i : ℤ) : squareIndex i 0 = 0 := by
  ext j
  simp [squareIndex, PiLp.zero_apply]

/-- At each observation time the finest square index has entropy at most
`(1+δ) log T+C`. -/
theorem observationEntropyCap (hpaths : SampledPathTails.Stmt) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (η : Mollifier) (d v : ℝ), 0 < d → 0 < v →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ (δ κ H : ℝ) (T r i₀ : ℕ) (h : ℝ), 0 < δ → 4 ≤ T →
    ObservationBounds η d v P ξ δ κ H T r i₀ h →
    ∀ k : ℕ, k ≤ r * T →
    discreteEntropy (heightSampledLaw η d v P ξ (r * T : ℕ))
      (fun p => squareIndex (i₀ : ℤ) (p.2 k)) ≤
      ENNReal.ofReal (C + (1 + δ) * Real.log T) := by
  obtain ⟨D, hD, hmoment⟩ := sampledPositionSecondMoment hpaths
  obtain ⟨C, hC, hentropy⟩ := entropySquareIndexDiff
  let B := 5 + 8 * D
  have hB : 1 ≤ B := by dsimp only [B]; linarith
  refine ⟨C + Real.log B, add_nonneg hC.le (Real.log_nonneg hB), ?_⟩
  intro η d v hd hv Ω _ P _ ξ hξ δ κ H T r i₀ h hδ hT obs k hk
  let N := r * T
  let Q := heightSampledLaw η d v P ξ N
  let X (p : Ω × Path) := p.2 (k : ℝ)
  have hN : (2 : ℝ) ≤ N := by
    have h := Nat.mul_le_mul_right T obs.start_pos
    exact_mod_cast (show 2 ≤ N by omega)
  have : IsProbabilityMeasure Q := (heightSampledLawProb (η := η) hd hv.le hξ hN).1
  obtain ⟨hint, hM⟩ := hmoment η d v hd hv Ω P ξ hξ N k hN
    ⟨Nat.cast_nonneg _, Nat.cast_le.2 hk⟩
  have hX : Measurable X := (ContinuousMap.measurable_eval _).comp measurable_snd
  have hEnt := hentropy (Ω × Path) Q X (fun _ => 0) hX measurable_const
    (by simpa only [X, sub_zero] using hint) (i₀ : ℤ)
  simp only [squareIndex_zero_point, sub_zero, X, zpow_natCast] at hEnt
  refine hEnt.trans (ENNReal.ofReal_le_ofReal ?_)
  have hscaled :
      ((4 : ℝ) ^ i₀)⁻¹ * (∫ p : Ω × Path, ‖p.2 k‖ ^ 2 ∂Q) ≤ 4 * D * (T : ℝ) ^ (1 + δ) := by
    have hr := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ ((4 : ℝ) ^ i₀)⁻¹)
    have hcap := mul_le_mul_of_nonneg_left obs.mesh_cap hD.le
    change ((4 : ℝ) ^ i₀)⁻¹ * (∫ p : Ω × Path, ‖p.2 k‖ ^ 2 ∂Q) ≤ _
    nlinarith only [hr, hcap]
  have hT₀ : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hpow : 1 ≤ (T : ℝ) ^ (1 + δ) :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ T by omega)) (by positivity)
  have hlg : Real.log (5 + 2 * ((4 : ℝ) ^ i₀)⁻¹ *
        (∫ p : Ω × Path, ‖p.2 k‖ ^ 2 ∂Q)) ≤ Real.log B + (1 + δ) * Real.log T := by
    have hmean₀ := integral_nonneg (μ := Q) (fun p : Ω × Path => sq_nonneg ‖p.2 k‖)
    have hp : 0 < 5 + 2 * ((4 : ℝ) ^ i₀)⁻¹ * (∫ p : Ω × Path, ‖p.2 k‖ ^ 2 ∂Q) := by
      positivity
    have hh := Real.log_le_log hp (show
        5 + 2 * ((4 : ℝ) ^ i₀)⁻¹ * (∫ p : Ω × Path, ‖p.2 k‖ ^ 2 ∂Q) ≤ B * (T : ℝ) ^ (1 + δ) by
      dsimp only [B]
      nlinarith only [hscaled, hpow])
    rw [Real.log_mul (by linarith : B ≠ 0) (Real.rpow_pos_of_pos hT₀ _).ne',
      Real.log_rpow hT₀] at hh
    exact hh
  linarith only [hlg]

end KPZ.LongFlat
