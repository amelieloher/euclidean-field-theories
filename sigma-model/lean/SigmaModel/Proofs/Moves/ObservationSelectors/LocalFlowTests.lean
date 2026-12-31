module

public import SigmaModel.Proofs.Moves.ObservationSelectors.TimeJets

/-!
# Approximation by local flow tests
P2:L1726–1738.

The finite differences use an increment function on pairs of fine configurations. Both signs
of time stay in the chart when the moved bonds start with a strict margin.
-/

public section

open Set SigmaModel.Compact SigmaModel.MovesInitialSelectors

namespace SigmaModel.CompactObservationSelectors

noncomputable section

variable {R n : ℕ} [NeZero R]

omit [NeZero R] in
theorem flow_chart_small_time {hn : 3 ≤ n} {η : Site R R → ℝ}
    (hη : ∀ x, 0 ≤ η x ∧ η x ≤ 1) {A : Finset (Site R R)} (hfix : ∀ x ∉ A, η x = 0)
    {q : Config (Site R R) n} {τ : ℝ} (hq : q ∈ chart τ)
    (hch : ∀ e : Bond R, e.1 ∈ A ∨ e.tip ∈ A → chord q e ≤ τ / 2)
    (z : Sph n) {u : ℝ} (hu : |u| < τ / 8) :
    fineFlow hn η z u q ∈ chart τ := by
  let Q := fineFlow hn η z u q
  have hdisp (x : Site R R) : ‖(Q x : Amb n) - q x‖ ≤ 2 * |u| := by
    change ‖(fineFlow hn η z u q x : Amb n) - q x‖ ≤ _
    rw [fineFlow_isProjected hn η z q u x, ← PairTrace.projectedFlow_zero (η x) z (q x)]
    have h := projectedFlow_lipschitz (a := η x) (C := 2) (hη x).1 (by linarith [(hη x).2])
      z (q x) u 0
    simpa only [sub_zero] using h
  intro e
  by_cases he : e.1 ∈ A ∨ e.tip ∈ A
  · have h₂ := norm_sub_le ((q e.1 : Amb n) - q e.tip) ((Q e.tip : Amb n) - q e.tip)
    have h₃ := norm_add_le ((Q e.1 : Amb n) - q e.1) ((q e.1 : Amb n) - Q e.tip)
    have eh : (Q e.1 : Amb n) - Q e.tip =
        ((Q e.1 : Amb n) - q e.1) + ((q e.1 : Amb n) - Q e.tip) := by abel
    have eh' : (q e.1 : Amb n) - Q e.tip =
        ((q e.1 : Amb n) - q e.tip) - ((Q e.tip : Amb n) - q e.tip) := by abel
    change chord Q e < τ
    unfold chord at *
    rw [← eh'] at h₂
    rw [eh]
    linarith [hch e he, hdisp e.1, hdisp e.tip]
  · have h₁ := fineFlow_fixed hn z u q (hfix e.1 (fun h => he (Or.inl h)))
    have h₂ := fineFlow_fixed hn z u q (hfix e.tip (fun h => he (Or.inr h)))
    change chord (fineFlow hn η z u q) e < τ
    simpa only [chord, h₁, h₂] using hq e

/-- The two centred differences of a computed energy increment. -/
@[expose] def differenceTests (h : ℝ) (g : ℝ → ℝ) : ℝ × ℝ :=
  ((g h - g (-h)) / (2 * h), (g h + g (-h) - 2 * g 0) / h ^ 2)


end
end SigmaModel.CompactObservationSelectors
