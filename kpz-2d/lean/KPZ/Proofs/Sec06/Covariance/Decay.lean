module

public import KPZ.Statements.Sec10.Decay
public import KPZ.Statements.Sec06.Covariance
import KPZ.Proofs.Sec06.Covariance.Interpolation
import KPZ.Proofs.Foundations.WeakCoordinate.Coordinate
import KPZ.Proofs.Closed.FoundationsStationaryLaw
import KPZ.Proofs.Foundations.Flow.Stationary.Tools

/-! Transfer bounded covariance decay to the torus expansion coefficients
using the whole interval of small positive values of the weak coordinate,
Step 3 of the proof of Lemma 6.10. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace KPZ.CovarianceExpansion

open Foundations

/-- The uniform local expansion of a covariance yields decay of each of its
coefficients to arbitrary order. -/
public theorem torus_coefficients_decay (hDecay : BoundedCovarianceDecay.Stmt)
    (η : Mollifier) (k : ℕ) {u₀ α C : ℝ} (hu₀ : 0 < u₀) (hα : 1 ≤ α) (hC : 0 < C)
    (A : ℝ → ℝ≥0∞ → ℕ → ℝ × Plane → ℝ)
    (hA₀ : ∀ {d : ℝ} {l : ℝ≥0∞} {t : ℝ}, d ∈ Ioc (0 : ℝ) 1 → 1 ≤ l → l < ⊤ →
      t ∈ Icc (0 : ℝ) 1 → ∀ y, A d l 0 (t, y) = 0)
    (hLocal :
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (l : ℝ≥0∞) (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
      1 ≤ l → l < ⊤ → ∀ d v, WeakCoupling η u₀ d v → ∀ μ, IsStationaryLaw η d v l μ →
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ y : Plane,
      let u := referenceCoupling η d v
      let r := 1 + torusNorm l y
      u * Real.log r ≤ 1 →
      |stationaryMeanCovariance η d v μ P ξ t 1 0 y -
        expansionPolynomial k u (fun j => A d l j (t, y))| ≤ C * r ^ α * u ^ (k + 1)) :
    ∀ q : ℝ, 0 < q → ∃ D : ℝ, 0 < D ∧
    ∀ j ≤ k, ∀ t ∈ Icc (0 : ℝ) 1, ∀ y : Plane,
      ∀ d ∈ Ioc (0 : ℝ) 1, ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
        |A d l j (t, y)| ≤ D * (1 + torusNorm l y) ^ (-q) := by
  classical
  intro q hq
  let p := (k : ℝ) * (α + q) + q
  have hp : 0 < p := by dsimp [p]; positivity
  obtain ⟨B, hB, hBnd⟩ := hDecay η 1 p le_rfl hp
  obtain ⟨u₁, hu₁, hu₁b, inv, _, _, hInv, hWindow, _⟩ := weakCouplingCoordinate η
  let w := min u₀ u₁
  have hw : 0 < w := lt_min hu₀ hu₁
  obtain ⟨D, hD, hCof⟩ := coefficient_decay k w α C q B hw
    ((min_le_right _ _).trans hu₁b) hα hC.le hq hB
  refine ⟨D, hD, ?_⟩
  intro j hj t ht y d hd l hl hlt
  have hdl := (ENNReal.ofReal_le_one.mpr hd.2).trans hl
  obtain ⟨Ω, mΩ, P, ξ, hP, hξ⟩ := StationaryProof.exists_regular l (zero_lt_one.trans_le hl)
  let := mΩ
  let := hP
  let v (u : ℝ) := inv (u / (1 + u * (Real.log (1 / d) / (2 * Real.pi))))
  let μ (u : ℝ) : Measure Height := if h : 0 ≤ v u then
    (stationaryLaw η d (v u) l hd.1 h hdl hlt).exists.choose else 0
  let X (u : ℝ) := stationaryMeanCovariance η d (v u) (μ u) P ξ t 1 0 y
  let r := 1 + torusNorm l y
  apply hCof r (le_add_of_nonneg_right Metric.infDist_nonneg) X (fun j => A d l j (t, y))
    (hA₀ hd hl hlt ht y) _ j hj
  intro u hu huw hlog
  obtain ⟨hWeak, he⟩ := hInv d hd u ⟨hu, huw.trans (min_le_right _ _)⟩
  change referenceCoupling η d (v u) = u at he
  have hV : 0 ≤ v u := hWeak.v_pos.le
  have hμ : IsStationaryLaw η d (v u) l (μ u) := by
    change IsStationaryLaw η d (v u) l (if h : 0 ≤ v u then _ else 0)
    rw [dite_eq_left hV]
    exact (stationaryLaw η d (v u) l hd.1 hV hdl hlt).exists.choose_spec
  have hw₀ : WeakCoupling η u₀ d (v u) :=
    { hWeak with coupling_le := he.trans_le (huw.trans (min_le_left _ _)) }
  have hWin := (hWindow d (v u) hWeak).2.2.1
  have hloc := hLocal Ω P l ξ hξ hl hlt d (v u) hw₀ (μ u) hμ t ht y (by simpa only [he] using hlog)
  exact ⟨by simpa only [he] using hloc, (hBnd l hl hlt Ω P ξ hξ d (v u) hWin hd.2 _ hμ t ht y).2.2⟩

end KPZ.CovarianceExpansion
