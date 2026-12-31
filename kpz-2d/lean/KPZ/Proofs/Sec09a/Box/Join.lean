module

public import KPZ.Proofs.Sec09a.Box.Density
public import KPZ.Statements.Window
public import KPZ.Statements.Sec08.Cuts
import KPZ.Proofs.Sec08.Cuts

/-!
# Lemma 9.4: the join at the cuts `-t, 0, t, 2t`

From the proof of Lemma 9.4 ("By (8.14), `𝔉_{3t} ≥ 𝔉_{0,t}(0,x) + M +
𝔉_{2t,3t}(y,0) - CB + log Ξ`") with Lemma 8.7, here at the cut times
`-t, 0, t, 2t`, the outer ends `x₀, y₀` and the inner positions `p, q`.

* `join_three`: `CutsJoins.partIdentity`, last conjunct, at `k = 2`, for all `p, q` at once.
* `xi_tail`: `CutsJoins.partBounds`, tail of `log Ξ` at `k = 2`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace KPZ.Box

/-- `log Ξ` of the cuts at `-t, 0, t, 2t` with ends `x₀, y₀`. -/
noncomputable def logXi (η : Mollifier) (d v : ℝ) {Ω : Type} [MeasurableSpace Ω] (ξ : NoiseSpace ⊤ → Ω → ℝ) (t : ℝ)
    (x₀ y₀ : Plane) (ω : Ω) : ℝ :=
  twoEndedHeight η d v ξ (-t) (2 * t) x₀ y₀ ω -
    Real.log (cutMass η d v ξ (cutTimes t) x₀ y₀ ω).toReal

theorem cutTimes_spaced {t : ℝ} (ht : 2 ≤ t) :
    ∀ j : Fin (2 + 1), cutTimes t j.castSucc + 2 ≤ cutTimes t j.succ := by
  intro j
  fin_cases j <;> simp [cutTimes] <;> linarith

/-- **The join at three cuts** ((8.14), `k = 2`): almost surely, for all inner positions. -/
theorem join_three {η : Mollifier} {d v : ℝ} (hd : 0 < d) (hv : 0 < v) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsRegularWhiteNoise ⊤ ξ P) {t : ℝ} (ht : 2 ≤ t) (x₀ y₀ : Plane) :
    ∀ᵐ ω ∂P, ∀ p q : Plane,
      twoEndedHeight η d v ξ (-t) 0 x₀ p ω + twoEndedHeight η d v ξ 0 t p q ω +
        twoEndedHeight η d v ξ t (2 * t) q y₀ ω +
        Real.log (bridgeCutDensity (cutTimes t) x₀ y₀ ![p, q]) - 1 / 3 + logXi η d v ξ t x₀ y₀ ω ≤
      twoEndedHeight η d v ξ (-t) (2 * t) x₀ y₀ ω := by
  have h := (cutsJoins_partIdentity η d v ⊤ hd hv le_top Ω P ξ hξ 2 (by norm_num) (cutTimes t)
    (cutTimes_spaced ht) x₀ y₀).2.2.2
  filter_upwards [h] with ω hω p q
  have := hω ![p, q]
  rw [Fin.sum_univ_three, show (((2 : ℕ) : ℝ) / 6) = 1 / 3 by norm_num] at this
  exact this

/-- **The tail of `log Ξ`** (Lemma 8.7 under (8.1), `k = 2`). -/
theorem xi_tail (h2 : CutsJoins.partBounds.Stmt) (η : Mollifier) {Cw : ℝ} (hCw : 1 ≤ Cw) :
    ∃ CX : ℝ, 0 < CX ∧ ∀ {d v : ℝ}, TwoSidedWindow Cw d v →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
      ∀ {t : ℝ}, 2 ≤ t → ∀ x₀ y₀ : Plane, ∀ z : ℝ, 0 ≤ z →
        P {ω | z < |logXi η d v ξ t x₀ y₀ ω|} ≤ ENNReal.ofReal (CX * 2 * Real.exp (-z / 2)) := by
  obtain ⟨C, hC, H⟩ := h2 η Cw hCw
  refine ⟨C, hC, ?_⟩
  intro d v hw Ω _ P _ ξ hξ t ht x₀ y₀ z hz
  have := (H d v hw.toWindow ⊤ (by norm_num) le_top Ω P ξ hξ 2 (by norm_num) (cutTimes t)
    (cutTimes_spaced ht) x₀ y₀).2 z hz
  simpa [logXi, cutTimes] using this

end KPZ.Box
