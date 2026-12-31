module

import KPZ.Proofs.Common.ExpansionBounds
public import KPZ.Statements.Sec06.Measurements
public import KPZ.Statements.Sec06.Covariance
public import KPZ.Statements.Sec06.ObservationExpansion
public import KPZ.Statements.Sec06.Functions
import KPZ.Proofs.Sec06.Measurements.Observation
import KPZ.Proofs.Sec06.Measurements.Readouts
import KPZ.Proofs.Sec06.Measurements.Variance
import KPZ.Proofs.Sec06.Measurements.VelocityExpansion
import KPZ.Proofs.Sec05.Interval.Constants

/-! Proposition 6.11. The spread uses the velocity identity, and the two
variance measurements use the time and space integrals of the covariance
(Proposition 6.11). -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ

open MeasurementExpansion

private theorem abs_of_enorm_le {x M : ℝ} (hM : 0 ≤ M) (h : ‖x‖ₑ ≤ ENNReal.ofReal M) :
    |x| ≤ M := by
  rw [Real.enorm_eq_ofReal_abs] at h
  exact (ENNReal.ofReal_le_ofReal_iff hM).mp h

private theorem error_mono {k : ℕ} {C D u x : ℝ} {a : ℕ → ℝ}
    (hu : 0 ≤ u) (hCD : C ≤ D)
    (h : ExpansionError (fun x => ‖x‖ₑ) k C u x a) :
    ExpansionError (fun x => ‖x‖ₑ) k D u x a :=
  h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCD (pow_nonneg hu _)))

private theorem spread_expansion (h2 : ObservationExpansion.Stmt) (h3 : SampledFunctionExpansion.Stmt)
    (η : Mollifier) (k : ℕ) :
    ∃ U θ C : ℝ, 0 < U ∧ 0 < θ ∧ 0 < C ∧
    ∃ (A : ℝ → ℝ≥0∞ → ℕ → ℝ) (B : ℕ → ℝ), B 0 = 1 ∧
      (∀ d ∈ Ioc (0 : ℝ) 1, ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
        A d l 0 = 1 ∧ ExpansionCoefficients (fun x => ‖x‖ₑ) k C θ d l.toReal (A d l) B) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (l : ℝ≥0∞) (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
        1 ≤ l → l < ⊤ → ∀ d v, WeakCoupling η U d v →
        ∀ μ, IsStationaryLaw η d v l μ →
          ExpansionError (fun x => ‖x‖ₑ) k C (referenceCoupling η d v) (spread μ) (A d l) := by
  obtain ⟨U, D, hU, hD, G, hGc, hG⟩ := velocity_expansion h2 h3 η k
  obtain ⟨V, σ, C, hV, hσ, hC, Y, Z, hZ₀, hYc, hY⟩ := height_observation_expansion h2 η k
  let θ := min σ 1
  let M := 1 + (D + C) / Real.log 2
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM : 0 < M := add_pos_of_pos_of_nonneg one_pos (div_nonneg (add_nonneg hD.le hC.le) hlog.le)
  let A (d : ℝ) (l : ℝ≥0∞) (j : ℕ) := (if j = 0 then 1 else 0) + (G d l j - Y d l j) / Real.log 2
  let B (j : ℕ) := (if j = 0 then 1 else 0) - Z j / Real.log 2
  refine ⟨min U V, θ, M, lt_min hU hV, lt_min hσ one_pos, hM, A, B,
    by simp [B, hZ₀], ?_, ?_⟩
  · intro d hd l hl hlt
    obtain ⟨hg₀, hcG⟩ := hGc d hd l hl hlt
    obtain ⟨hy₀, hcY⟩ := hYc d hd l hl hlt
    have hL : 1 ≤ l.toReal := by simpa using ENNReal.toReal_mono hlt.ne hl
    have hLinv : l.toReal⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
    have hLθ : l.toReal⁻¹ ≤ l.toReal ^ (-θ) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg (min_le_right _ _))
    have hδ : 0 ≤ d ^ θ + l.toReal ^ (-θ) :=
      add_nonneg (Real.rpow_nonneg hd.1.le _) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    refine ⟨by simp [A, hg₀, hy₀], fun j hj => ?_⟩
    obtain ⟨hy, hyz⟩ := KPZ.expansionCoefficients_mono hC.le le_rfl (min_le_left _ _) hd hL hcY j hj
    have h₁ := abs_of_enorm_le hC.le hy
    have h₂ := abs_of_enorm_le (mul_nonneg hC.le hδ) hyz
    have hG₁ := (hcG j hj).trans (mul_le_of_le_one_right hD.le hLinv)
    have hG₂ : |G d l j| ≤ D * (d ^ θ + l.toReal ^ (-θ)) :=
      (hcG j hj).trans (mul_le_mul_of_nonneg_left
      (hLθ.trans (le_add_of_nonneg_left (Real.rpow_nonneg hd.1.le _))) hD.le)
    simp only [Real.enorm_eq_ofReal_abs]
    refine ⟨ENNReal.ofReal_le_ofReal ?_, ENNReal.ofReal_le_ofReal ?_⟩
    · have hJ : |if j = 0 then (1 : ℝ) else 0| ≤ 1 := by split <;> norm_num
      unfold A
      refine (abs_add_le _ _).trans (add_le_add hJ ?_)
      rw [abs_div, abs_of_pos hlog]
      exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add hG₁ h₁)) hlog.le
    · have he : A d l j - B j = (G d l j - (Y d l j - Z j))/ Real.log 2 := by unfold A B; ring
      rw [he, abs_div, abs_of_pos hlog]
      calc
        _ ≤ (D * (d ^ θ + l.toReal ^ (-θ)) + C * (d ^ θ + l.toReal ^ (-θ))) / Real.log 2 :=
          div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add hG₂ h₂)) hlog.le
        _ ≤ _ := by
          rw [← add_mul, mul_div_right_comm]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hδ
  · intro Ω _ P _ l ξ hξ hl hlt d v hweak μ hμ
    let u := referenceCoupling η d v
    have hu := hweak.coupling_pos
    have hg := hG Ω P l ξ hξ hl hlt d v
      (Interval.weakCoupling_mono hweak (min_le_left _ _)) μ hμ
    obtain ⟨hiY, heY⟩ := hY Ω P l ξ hξ hl hlt d v
      (Interval.weakCoupling_mono hweak (min_le_right _ _)) μ hμ
    have h₁ := spread_velocity hξ hl hlt ⟨hweak.d_pos, hweak.d_le_one⟩ hweak.v_pos hμ hiY
    have h₂ : expansionPolynomial k u (A d l) =
        1 + (expansionPolynomial k u (G d l) - expansionPolynomial k u (Y d l)) / Real.log 2 := by
      simp only [expansionPolynomial, A, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        ← mul_div_assoc, mul_sub]
      rw [← Finset.sum_div, Finset.sum_sub_distrib]
      simp
    rw [ExpansionError]
    change ‖spread μ - expansionPolynomial k u (A d l)‖ₑ ≤ _
    rw [h₁, h₂, Real.enorm_eq_ofReal_abs]
    apply ENNReal.ofReal_le_ofReal
    have heY' : |(∫ p : Height × Ω, valueAlong η d v ξ 2 1 p.1 0 p.2 ∂μ.prod P) -
        expansionPolynomial k u (Y d l)| ≤ C * u ^ (k+1) :=
      abs_of_enorm_le (mul_nonneg hC.le (pow_nonneg hu.le _)) heY
    rw [show 1 + (velocity η d v l μ -
          ∫ p : Height × Ω, valueAlong η d v ξ 2 1 p.1 0 p.2 ∂μ.prod P) / Real.log 2 -
        (1 + (expansionPolynomial k u (G d l) - expansionPolynomial k u (Y d l)) / Real.log 2) =
        ((velocity η d v l μ - expansionPolynomial k u (G d l)) -
          ((∫ p : Height × Ω, valueAlong η d v ξ 2 1 p.1 0 p.2 ∂μ.prod P) -
            expansionPolynomial k u (Y d l))) / Real.log 2 by ring, abs_div, abs_of_pos hlog]
    calc
      _ ≤ (D * u ^ (k+1) + C * u ^ (k+1)) / Real.log 2 :=
        div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add hg heY')) hlog.le
      _ ≤ _ := by
        rw [← add_mul, mul_div_right_comm]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (pow_nonneg hu.le _)

/-- The three scalar measurements have expansions with free coefficient one. -/
public theorem scalarMeasurementsExpansion_of (h1 : KPZ.SmoothedCovarianceExpansion.Stmt)
    (h2 : KPZ.ObservationExpansion.Stmt) (h3 : KPZ.SampledFunctionExpansion.Stmt) :
    KPZ.ScalarMeasurementsExpansion.Stmt := by
  intro η k
  obtain ⟨U, θ, C, hU, hθ, hC, AS, BS, hBS, hSC, hSE⟩ := spread_expansion h2 h3 η k
  obtain ⟨V, σ, D, hV, hσ, hD, AV, AN, BV, BN, hBV, hBN, hVC, hVE⟩ :=
    variance_expansion h1 η k
  let A : Fin 3 → ℝ → ℝ≥0∞ → ℕ → ℝ := ![AS, AV, AN]
  let B : Fin 3 → ℕ → ℝ := ![BS, BV, BN]
  let M := max C D
  let ρ := min θ σ
  refine ⟨min U V, ρ, M, lt_min hU hV, lt_min hθ hσ, hC.trans_le (le_max_left _ _), A, B, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_⟩
    · fin_cases i <;> assumption
    · intro d hd l hl hlt
      have hL : 1 ≤ l.toReal := by simpa using ENNReal.toReal_mono hlt.ne hl
      obtain ⟨hs₀, hs⟩ := hSC d hd l hl hlt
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
      variance_integrals hξ hl hlt ⟨hweak.d_pos, hweak.d_le_one⟩ hweak.v_pos hμ
    have hES := hSE Ω P l ξ hξ hl hlt d v
      (Interval.weakCoupling_mono hweak (min_le_left _ _)) μ hμ
    obtain ⟨hEV, hEN⟩ := hVE Ω P l ξ hξ hl hlt d v
      (Interval.weakCoupling_mono hweak (min_le_right _ _)) μ hμ
    refine ⟨hMom, hP, hQ, fun i => ?_⟩
    fin_cases i
    · exact error_mono hweak.coupling_pos.le (le_max_left _ _) hES
    · exact error_mono hweak.coupling_pos.le (le_max_right _ _) hEV
    · exact error_mono hweak.coupling_pos.le (le_max_right _ _) hEN

end KPZ
