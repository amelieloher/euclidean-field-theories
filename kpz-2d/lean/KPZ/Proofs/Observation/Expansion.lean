module

public import KPZ.Statements.Weak.Observation
import KPZ.Proofs.Common.ExpansionBounds
import KPZ.Proofs.Closed.ScalarMeasurementsExpansion
import KPZ.Proofs.Closed.SmoothedCovarianceExpansion
import KPZ.Proofs.Observation.Integrals
import KPZ.Proofs.Observation.Variance
import KPZ.Proofs.Sec05.Interval.Constants

/-!
# Proposition 6.11 of the original paper (Proposition 6.14 of paper 1) at a general law

The spread does not involve the observation time: its expansion is taken from the proof
of Proposition 6.11 of the original paper (`KPZ.scalarMeasurementsExpansion`). The variance and noise expansions
are `KPZ.Observation.Expansion.variance_expansion` at the law ν. The assembly is that of
`KPZ.scalarMeasurementsExpansion_of`.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Observation

private theorem error_mono {k : ℕ} {C D u x : ℝ} {a : ℕ → ℝ}
    (hu : 0 ≤ u) (hCD : C ≤ D)
    (h : ExpansionError (fun x => ‖x‖ₑ) k C u x a) :
    ExpansionError (fun x => ‖x‖ₑ) k D u x a :=
  h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCD (pow_nonneg hu _)))

/-- At ν = β the general statement is Proposition 6.11 of the original paper, by definition. -/
public theorem scalarMeasurementsExpansionAt_beta_iff :
    ScalarMeasurementsExpansionAt observationTimeLaw ↔ KPZ.ScalarMeasurementsExpansion.Stmt :=
  Iff.rfl

/-- Proposition 6.11 of the original paper (Proposition 6.14 of paper 1) for every law of observation times
in (0, 1]. -/
public theorem scalarMeasurementsExpansion : ScalarMeasurementsExpansion.Stmt := by
  intro ν hν η k
  obtain ⟨U, θ, C, hU, hθ, hC, A₀, B₀, hAB, hmain⟩ := KPZ.scalarMeasurementsExpansion η k
  obtain ⟨V, σ, D, hV, hσ, hD, AV, AN, BV, BN, hBV, hBN, hVC, hVE⟩ :=
    Expansion.variance_expansion KPZ.smoothedCovarianceExpansion hν η k
  let A : Fin 3 → ℝ → ℝ≥0∞ → ℕ → ℝ := ![A₀ 0, AV, AN]
  let B : Fin 3 → ℕ → ℝ := ![B₀ 0, BV, BN]
  let M := max C D
  let ρ := min θ σ
  refine ⟨min U V, ρ, M, lt_min hU hV, lt_min hθ hσ, hC.trans_le (le_max_left _ _), A, B, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_⟩
    · fin_cases i
      · exact (hAB 0).1
      · exact hBV
      · exact hBN
    · intro d hd l hl hlt
      have hL : 1 ≤ l.toReal := by simpa using ENNReal.toReal_mono hlt.ne hl
      obtain ⟨hs₀, hs⟩ := (hAB 0).2 d hd l hl hlt
      obtain ⟨hv₀, hn₀, hv, hn⟩ := hVC d hd l hl hlt
      fin_cases i
      · exact ⟨hs₀, KPZ.expansionCoefficients_mono hC.le (le_max_left _ _) (min_le_left _ _) hd hL
        hs⟩
      · exact ⟨hv₀, KPZ.expansionCoefficients_mono hD.le (le_max_right _ _) (min_le_right _ _) hd hL
        hv⟩
      · exact ⟨hn₀, KPZ.expansionCoefficients_mono hD.le (le_max_right _ _) (min_le_right _ _) hd hL
        hn⟩
  · intro Ω _ P _ l ξ hξ hl hlt d v hweak μ hμ u Φ Ψ
    obtain ⟨hMom, hP, hQ, _, _, _, _⟩ :=
      Integrals.variance_integrals hξ hl hlt ⟨hweak.d_pos, hweak.d_le_one⟩ hweak.v_pos hμ hν
    obtain ⟨-, -, -, hS⟩ := hmain Ω P l ξ hξ hl hlt d v
      (Interval.weakCoupling_mono hweak (min_le_left _ _)) μ hμ
    obtain ⟨hEV, hEN⟩ := hVE Ω P l ξ hξ hl hlt d v
      (Interval.weakCoupling_mono hweak (min_le_right _ _)) μ hμ
    refine ⟨hMom, hP, hQ, fun i => ?_⟩
    fin_cases i
    · exact error_mono hweak.coupling_pos.le (le_max_left _ _) (hS 0)
    · exact error_mono hweak.coupling_pos.le (le_max_right _ _) hEV
    · exact error_mono hweak.coupling_pos.le (le_max_right _ _) hEN

end KPZ.Observation
