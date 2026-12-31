module

public import KPZ.Statements.SHF.Coupling
import KPZ.Proofs.SHF.Measurements.LimitSideEv
import KPZ.Proofs.SHF.Measurements.PrelimitMoments
import KPZ.Proofs.SHF.Measurements.SpreadPrelimit
public import KPZ.Proofs.SHF.Measurements.PrelimitIdentities
import KPZ.Proofs.SHF.Measurements.LscLimit
import KPZ.Proofs.SHF.Measurements.SeqFacts
import KPZ.Proofs.SHF.Coupling.Covariance
import KPZ.Proofs.Closed.FoundationsStationaryLaw
import KPZ.Proofs.Foundations.Flow.Pullback.Laws
import KPZ.Proofs.Foundations.Maps.Torus
import KPZ.Proofs.Common.Cell
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Proposition 5.3 (Convergence of the measurements): the assembly

Source: `paper-shf/sections/05-coupling.tex:74-98` (Proposition 5.3, `p.meas`, and its proof).

`measurementLimits : MeasurementLimits.Stmt`, with `C(r) = C₅.₂(log₊ max(r, 1))`, `C₅.₂` the
function of Lemma 5.2 (`covarianceBound`). For limit data along `φ` and `R > 0`:
* the limit side (`limit_side_ev`) with the prelimit positivity and uniform
  moments (`prelimit_pos`, `prelimit_moments`) gives `𝒩_R < ∞`, (e.N.id), the identity for
  `κ_T`, `E[F_{2T}(ν^{(k)}_0,0) - F_T(ν^{(k)}_0,0)] → E[F_{2T}(ν_0,0) - F_T(ν_0,0)]` and
  `½E[U^{(k)}(0)U^{(k)}(y)] → κ_T(y)`;
* the prelimit identities (`spread_prelimit`, `prelimitCovariance_eq_halfU`,
  `pointVariance_eq_halfU`, `measuredNoise_eq_halfU`) write the measurements of the mollified
  equation through these expectations for large `k`;
* Lemma 5.2 (`prelimit_bounds`) gives `𝒩^{(k)}_R ≥ 1` and `0 ≤ ½E[U^{(k)}(0)U^{(k)}(y)] ≤
  C (1 + |y|/R)^{-3}` on the cell for large `k`, hence `𝒩_R ≥ 1`, the bounds on `κ_T`, and the
  domination for `𝒬` (dominated convergence; `(1 + |y|)^{-3}` is integrable on the plane);
* `K_1(0) → log 2/(4π)` (`lsc_tendsto`) gives `𝒱^{(k)}_R → 𝒱_R`, and `g = 𝒬/𝒩³`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace KPZ.SHF.MeasurementsProof

open Foundations

/-- `log₊ max(r, 1) = log₊ r` for `r > 0`. -/
theorem log_max_one {r : ℝ} (hr : 0 < r) : max (Real.log (max r 1)) 0 = max (Real.log r) 0 := by
  rcases le_total r 1 with h | h
  · rw [max_eq_right h, Real.log_one, max_self, max_eq_right (Real.log_nonpos hr.le h)]
  · rw [max_eq_left h]

/-- A fixed point lies in the cells of sides tending to infinity, eventually. -/
theorem eventually_mem_cell {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) (z : Plane) :
    ∀ᶠ k in atTop, z ∈ cell (ENNReal.ofReal (L k)) := by
  filter_upwards [hL.eventually_gt_atTop (2 * ‖z‖)] with k hk
  intro i
  have hi : |z i| ≤ ‖z‖ := by
    have := PiLp.norm_apply_le z i
    rwa [Real.norm_eq_abs] at this
  have h2 : 2 * |z i| < L k := by linarith
  exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (by positivity) h2)).2 h2

variable {η : Mollifier} {R₀ : ℝ}

/-- **The prelimit facts for large `k`**: `0 ≤ ½E[U(0)U(y)] ≤ C (1 + |y|/R)^{-3}` on the cell of
side `L_k`, and `E[F_{2R²}(ν^{(k)}_0,0) - F_{R²}(ν^{(k)}_0,0)] ≥ 0`. -/
theorem eventually_prelimit_facts {C : ℝ → ℝ} (hC : ∀ (v R L : ℝ), 0 < v → v ≤ 1 →
      refCutoff v ≤ R → 8 * R ≤ L → ∀ (μ : Measure Height),
      IsStationaryLaw η (refCutoff v / R) v (ENNReal.ofReal (L / R)) μ →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace (ENNReal.ofReal (L / R)) → Ω → ℝ),
        IsRegularWhiteNoise (ENNReal.ofReal (L / R)) ξ P →
        1 ≤ spread μ ∧ spread μ ≤ C (max (Real.log R) 0) ∧
        ∀ y ∈ cell (ENNReal.ofReal (L / R)),
          0 ≤ prelimitCovariance η (refCutoff v / R) v μ P ξ 1 y ∧
          prelimitCovariance η (refCutoff v / R) v μ P ξ 1 y ≤
            C (max (Real.log R) 0) * (1 + ‖y‖) ^ (-3 : ℝ))
    (S : TwoFutureSequence η R₀) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {R : ℝ}
    (hR : 0 < R) :
    (∀ᶠ k in atTop, ∀ y ∈ cell (ENNReal.ofReal (S.side (φ k))),
      0 ≤ halfU S (φ k) R y ∧
      halfU S (φ k) R y ≤ C (max (Real.log (R / R₀)) 0) * (1 + ‖y‖ / R) ^ (-3 : ℝ)) ∧
    ∀ᶠ k in atTop, 0 ≤ ∫ ω, (measureHeight (2 * R ^ 2) (S.measure (φ k) 0 ω) 0 -
      measureHeight (R ^ 2) (S.measure (φ k) 0 ω) 0) ∂S.P (φ k) := by
  have hev := eventually_facts S.toStationarySequence hφ hR
  have hgood : ∀ᶠ k in atTop, S.v (φ k) ≤ 1 ∧ S.eps (φ k) ≤ 1 ∧ S.eps (φ k) ≤ R ∧
      8 ≤ S.side (φ k) ∧ 8 * R ≤ S.side (φ k) := by
    filter_upwards [hev] with k hk
    obtain ⟨hv, heps, hside⟩ := hk
    have h1 := le_max_left R 1
    have h2 := le_max_right R 1
    exact ⟨hv, heps.trans (min_le_right _ _), heps.trans (min_le_left _ _), by linarith,
      by linarith⟩
  -- a stationary law and a noise in units of `R`, for each large `k`
  have hex : ∀ᶠ k in atTop, ∃ μ : Measure Height,
      IsStationaryLaw η (S.eps (φ k) / R) (S.v (φ k)) (ENNReal.ofReal (S.side (φ k) / R)) μ := by
    filter_upwards [hgood] with k hk
    obtain ⟨-, -, heps, -, hside⟩ := hk
    obtain ⟨μ, hμ, -⟩ := stationaryLaw η (S.eps (φ k) / R) (S.v (φ k)) _
      (div_pos (S.eps_pos _) hR) (S.v_pos _).le
      (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by linarith) hR.le))
      ENNReal.ofReal_lt_top
    exact ⟨μ, hμ⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [hgood, hex] with k hk hk'
    obtain ⟨hv, heps1, heps, hside8, hside⟩ := hk
    obtain ⟨μ, hμ⟩ := hk'
    obtain ⟨Ω', mΩ', P', ξ', hP', hξ'⟩ := Pullback.regular_noise_exists
      (ENNReal.ofReal (S.side (φ k) / R)) (ENNReal.ofReal_pos.2 (div_pos (by linarith) hR))
    let := mΩ'
    have := hP'
    intro y hy
    have hmem : R⁻¹ • y ∈ cell (ENNReal.ofReal (S.side (φ k) / R)) := by
      rw [ENNReal.ofReal_div_of_pos hR, ← smul_mem_cell_iff ENNReal.ofReal_lt_top hR,
        smul_inv_smul₀ hR.ne']
      exact hy
    have h1 := prelimitCovariance_eq_halfU S hside8 heps1 hR hμ hξ' y
    have h2 := (prelimit_bounds hC S.toStationarySequence hv hR heps hside hμ hξ').2 _ hmem
    rw [h1] at h2
    have hn : ‖R⁻¹ • y‖ = ‖y‖ / R := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), inv_mul_eq_div]
    rw [hn] at h2
    exact h2
  · filter_upwards [hgood, hex] with k hk hk'
    obtain ⟨hv, -, heps, -, hside⟩ := hk
    obtain ⟨μ, hμ⟩ := hk'
    obtain ⟨Ω', mΩ', P', ξ', hP', hξ'⟩ := Pullback.regular_noise_exists
      (ENNReal.ofReal (S.side (φ k) / R)) (ENNReal.ofReal_pos.2 (div_pos (by linarith) hR))
    let := mΩ'
    have := hP'
    have h1 := (prelimit_bounds hC S.toStationarySequence hv hR heps hside hμ hξ').1
    rw [spread_prelimit S.toStationarySequence hR heps (by nlinarith) hμ] at h1
    have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
    by_contra hneg
    have := div_neg_of_neg_of_pos (lt_of_not_ge hneg) hlog
    linarith

end KPZ.SHF.MeasurementsProof
