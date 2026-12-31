module

public import SigmaModel.Proofs.Screen.GridScore.Energy
public import SigmaModel.Statements.Screen.Decrease
public import SigmaModel.Proofs.Screen.HoleLabel.TileCost
public import SigmaModel.Proofs.FormCalc.Cost.Box
public import SigmaModel.Proofs.FormCalc.Cost.TraceRatio
public import SigmaModel.Proofs.FormCalc.Subdivision.SpeedScale
public import SigmaModel.Proofs.FormCalc.Subdivision.CostSubWeighted
public import SigmaModel.Proofs.Bg.Laws.Tower.Tower
public import SigmaModel.Proofs.Tools.SphereBasics.Fibres
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
ScreenGridProjectedScore, L6102–L6108: average the retained tile costs.
For tiles at or above the entry scale use the decrease proposition at the tile's side.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.ScreenGridScore

open Bg FormCalc ScreenHoleLabelEnergy

variable {n t w : ℕ}

theorem update_subset (hn : 0 < n) (β : ℝ) {X Y : Finset (Site t w)} (hYX : Y ⊆ X)
    (μ : Measure (Config (Site t w) n)) (hμ : μ.bind (condUpdate β X) = μ) :
    μ.bind (condUpdate β Y) = μ := by
  obtain ⟨κ, hκ, he⟩ := CondUpdateKernel.proof n t w hn β X
  obtain ⟨κ', hκ', he'⟩ := CondUpdateKernel.proof n t w hn β Y
  have h1 : Measurable (condUpdate β X : Config (Site t w) n → _) := by
    convert κ.measurable using 1
    exact funext (fun η => (he η).symm)
  have h2 : Measurable (condUpdate β Y : Config (Site t w) n → _) := by
    convert κ'.measurable using 1
    exact funext (fun η => (he' η).symm)
  calc
    μ.bind (condUpdate β Y) = (μ.bind (condUpdate β X)).bind (condUpdate β Y) := by
      rw [hμ]
    _ = μ.bind (fun η => (condUpdate β X η).bind (condUpdate β Y)) :=
      Measure.bind_bind h1.aemeasurable h2.aemeasurable
    _ = μ := by
      simp_rw [(CondTower.proof n t w hn β Y X hYX _).1]
      exact hμ

theorem traceBound_mono (L r₀ J : ℕ) (β : ℝ) (B : ℕ → ℝ)
    {X Y : Finset (Site t w)} (hYX : Y ⊆ X)
    (μ : Measure (Config (Site t w) n)) :
    screenTraceBound L r₀ J β B Y μ ≤ screenTraceBound L r₀ J β B X μ := by
  unfold screenTraceBound
  refine sup_le_sup le_rfl (iSup_le fun j => iSup_le fun a => ?_)
  exact le_iSup₂_of_le j ⟨⟨a.val, hYX a.val.property⟩, a.property.trans hYX⟩ le_rfl

theorem tile_trace_integrable (hn : 3 ≤ n) {β d : ℝ} (hβ : 0 < β) (hd : 0 < d)
    (a : Site t w) {ell : ℕ} (hell : 0 < ell)
    (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ] :
    Integrable (fun η => β * traceRatio β d a ell η) μ := by
  obtain ⟨hm, hb, _⟩ := (TraceRatioBounds.proof n t w (by omega) β hβ a ell hell).1 d hd
  exact Integrable.of_bound (measurable_const.mul hm).aestronglyMeasurable β
    (.of_forall fun η => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hβ.le (hb η).1)]
      exact mul_le_of_le_one_right hβ.le (hb η).2)

theorem average_high_trace (hn : 3 ≤ n) {L J i : ℕ} (hi : J ≤ i)
    {K β : ℝ} {B : ℕ → ℝ} (hL : 2 ≤ L) (hd : IsScreenScaleData n L J K β B)
    (C : ℝ) (hC : 0 ≤ C)
    (hDecrease : ∀ (β' : ℝ) (B' : ℕ → ℝ) (J' : ℕ),
      IsScreenScaleData n L J' K β' B' → ∀ (t' w' k : ℕ),
      J' ≤ k → IsScreenBox t' w' (L ^ k) →
      ∀ (a : Site t' w') (h : ℝ), √((L ^ J' : ℕ) * (L : ℝ) ^ k) ≤ h →
      ∀ (μ : Measure (Config (Site t' w') n)) [IsProbabilityMeasure μ],
      μ.bind (condUpdate β' (square a (L ^ k))) = μ →
      screenTraceBound L (L ^ J') J' β' B' (square a (L ^ k)) μ < ⊤ →
      (∫ η, β' * traceCost (condLaw β' (square a (L ^ k)) η) (β' / h ^ 2) ∂μ) ≤
        C * (screenTraceBound L (L ^ J') J' β' B' (square a (L ^ k)) μ).toReal /
          (1 + Real.log ((L : ℝ) ^ k / (L ^ J' : ℕ))))
    (X : Finset (Site t w)) (a : Site t w) (hQ : square a (L ^ i) ⊆ X)
    (hbox : IsScreenBox t w (L ^ i))
    (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ]
    (hμ : μ.bind (condUpdate β X) = μ)
    (hM : screenTraceBound L (L ^ J) J β B X μ < ⊤) :
    (∫ η, β * traceRatio β ((L : ℝ) ^ i) a (L ^ i) η ∂μ) ≤
      C * (screenTraceBound L (L ^ J) J β B X μ).toReal /
        (1 + Real.log ((L : ℝ) ^ i / (L ^ J : ℕ))) := by
  let Q := square a (L ^ i)
  have hm := traceBound_mono L (L ^ J) J β B hQ μ
  have hm' := lt_of_le_of_lt hm hM
  have h1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hp : (L : ℝ) ^ J ≤ (L : ℝ) ^ i := pow_le_pow_right₀ h1 hi
  have hr : √((L ^ J : ℕ) * (L : ℝ) ^ i) ≤ (L : ℝ) ^ i := by
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · push_cast
      nlinarith [mul_le_mul_of_nonneg_right hp (show 0 ≤ (L : ℝ) ^ i by positivity)]
  have h := hDecrease β B J hd t w i hi hbox a ((L : ℝ) ^ i) hr μ
    (update_subset (by omega) β hQ μ hμ) hm'
  have hlog : 0 < 1 + Real.log ((L : ℝ) ^ i / (L ^ J : ℕ)) := by
    have he : (1 : ℝ) ≤ (L : ℝ) ^ i / (L ^ J : ℕ) := by
      push_cast
      exact (one_le_div (by positivity)).2 hp
    linarith [Real.log_nonneg he]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hnon : 0 ≤ (∫ η, β * traceCost (condLaw β Q η) (β / ((L : ℝ) ^ i) ^ 2) ∂μ) := by
    apply integral_nonneg
    intro η
    have ht := ((TraceRatioBounds.proof n t w (by omega) β (by linarith [hd.1])
      a (L ^ i) hbox.1).1 ((L : ℝ) ^ i) (by positivity)).2.1 η
    unfold traceRatio at ht
    have hp := mul_nonneg ht.1 (show 0 ≤ (n : ℝ) - 1 by linarith)
    rw [div_mul_cancel₀ _ (show (n : ℝ) - 1 ≠ 0 by linarith)] at hp
    exact mul_nonneg (by linarith [hd.1]) hp
  calc
    _ = (∫ η, β * traceCost (condLaw β Q η) (β / ((L : ℝ) ^ i) ^ 2) ∂μ) /
        ((n : ℝ) - 1) := by
      rw [← integral_div]
      congr 1
      funext η
      simp only [traceRatio, Q, mul_div_assoc]
    _ ≤ _ := (div_le_self hnon hn1).trans (h.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono hM.ne hm) hC) hlog.le))

/-- Integrated subdivision with a common comparison radius for all tiles. -/
theorem integrated_tiles (hn : 3 ≤ n) {β : ℝ} (hβ : 0 < β)
    (ell : ℕ) (hell : 0 < ell) {d : ℝ} (hd : 0 < d) (hde : d ≤ ell)
    (X D Q : Finset (Site t w)) (hDX : D ⊆ X) (hQ : Tiles D ell Q)
    (s : Site t w → ℝ) (hs : ∀ x ∈ D, (ell : ℝ) ≤ s x)
    (A : Fin n × Fin n) (hA : A ∈ planes n)
    (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ]
    (hμ : μ.bind (condUpdate β X) = μ) {C : ℝ}
    (hC : ∀ a ∈ Q, (∫ η, β * traceRatio β d a ell η ∂μ) ≤ C) :
    let V := fun η => screenRotation (screenWeightedLaw β X η (fun _ => 1))
      β (fun x : X => s x) (source X D) (planeGen A.1 A.2)
    (ell : ℝ) ^ 2 * (∫ η, minCost (fun x : X => s x / √β) (V η) ∂μ) ≤
      ((n : ℝ) - 1) * D.card * C := by
  classical
  intro V
  have hi := (fibre_integrable (β := β) FibreLabelsMeasurable.proof (by omega)
    X (fun _ => 1) measurable_const (fun _ => le_rfl) zero_le_one
    (fun x : X => s x) Finset.univ (source X D) _ (plane_skew A) μ).2.1
  let G (a : Site t w) (η : Config (Site t w) n) :=
    ∫ q, β * traceRatio β d a ell (glue X q η) ∂condLaw β X η
  have hf (a : Site t w) := CondLawFubini.proof n t w (by omega) β μ X hμ ℝ
    (fun η => β * traceRatio β d a ell η) (tile_trace_integrable hn hβ hd a hell μ)
  let P (η : Config (Site t w) n) := ∑ a ∈ Q,
    ((n : ℝ) - 1) * (square a ell).card * G a η
  have hPi (a : Site t w) : Integrable (fun η =>
      ((n : ℝ) - 1) * (square a ell).card * G a η) μ := (hf a).2.1.const_mul _
  have hsub (η : Config (Site t w) n) :
      (ell : ℝ) ^ 2 * minCost (fun x : X => s x / √β) (V η) ≤ P η := by
    have h := subdivision CostSubWeighted.proof SpeedScale.proof BoxCost.proof
      TraceRatioBounds.proof hn hβ ell hell d hd hde X ∅ Q (hQ.covers.symm ▸ hQ)
      (fun a ha => ⟨(tiles_subset hQ ha).trans hDX, Finset.disjoint_empty_right _⟩)
      s (fun a ha x hx => hs x (tiles_subset hQ ha hx)) η A hA
      (fun _ => 1) 1 (fun _ => le_rfl) (fun _ => 0) contDiff_const
      (fun _ _ _ => rfl) (by simp)
    rw [hQ.covers] at h
    simpa only [P, G, weighted_one, V, source] using h
  rw [← integral_const_mul]
  refine (integral_mono (hi.const_mul _) (integrable_finsetSum Q fun a _ => hPi a) hsub).trans ?_
  rw [integral_finsetSum Q (fun a _ => hPi a)]
  calc
    _ ≤ ∑ a ∈ Q, ((n : ℝ) - 1) * (square a ell).card * C := by
      apply Finset.sum_le_sum
      intro a ha
      rw [integral_const_mul, (hf a).2.2]
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      exact mul_le_mul_of_nonneg_left (hC a ha) (by positivity)
    _ = _ := by
      rw [← tiles_card hQ, Nat.cast_sum, Finset.mul_sum, Finset.sum_mul]

end SigmaModel.ScreenGridScore

