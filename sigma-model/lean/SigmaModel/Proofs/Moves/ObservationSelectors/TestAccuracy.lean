module

public import SigmaModel.Proofs.Moves.ObservationSelectors.SmoothedWeight
public import SigmaModel.Proofs.Moves.ObservationSelectors.EnergyJets
public import SigmaModel.Proofs.Moves.IncrementDiff.Proof

/-!
# Accuracy of the direction tests for CompactObservationSelectors
P2:L1726–1738.

The retraction error and the cap perturbation error enter the same
finite-difference estimate. The first and second derivatives refer to the
true, scaled spin energy.
-/

public section

open Set SigmaModel.Compact

namespace SigmaModel.CompactObservationSelectors

noncomputable section

variable {R n : ℕ} [NeZero R]

/-- Accuracy at a nearby read field, with constants uniform in the torus side. -/
theorem direction_accuracy (hn : 3 ≤ n) {τ C agr J K : ℝ} (hτ : 0 < τ) (hτ₁ : τ < 1)
    (hagr : 0 < agr) (hJ : 0 ≤ J) (N : ℕ) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (R : ℕ) [NeZero R] (P : WeightData R n),
      ∀ (F : Config (Site R R) n → ℝ),
        ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F) (ambientChart (chart τ)) →
        (∀ q ∈ chart τ, ∀ j, 1 ≤ j → j ≤ 3 → ∀ (I : Fin j → Site R R) (v : Fin j → Amb n),
          (∀ i, ‖v i‖ ≤ 1) → |jet F q I v| ≤ J) →
      P.supportSites.card ≤ N →
      (∀ x, 0 ≤ P.cutoff x ∧ P.cutoff x ≤ 1) → (∀ x ∉ P.supportSites, P.cutoff x = 0) →
      ∀ (s : ℕ), P.step = Real.exp (-agr * s / 3) → P.step < τ / 64 →
      ∀ (q v : Config (Site R R) n), q ∈ chart τ →
      (∀ e : Bond R, e.1 ∈ P.supportSites ∨ e.tip ∈ P.supportSites → chord q e ≤ τ / 2) →
      ∀ z : Sph n,
      (∀ t ∈ Ioo (-(τ / 64)) (τ / 64), |P.energy hn v z t -
        (F (fineFlow hn P.cutoff z t q) - F q)| ≤ K * (C * N + 1) * Real.exp (-agr * s)) →
      let e := differenceTests P.step (P.energy hn v z)
      |e.1 - flowFirst P.cutoff F q z| ≤ B * P.step ∧
      |e.2 - flowSecond P.cutoff F q z| ≤ B * P.step := by
  obtain ⟨D, hD, hfD⟩ := flow_time_third n hn N J hJ
  let A := max D (K * (C * N + 1))
  have hA : 0 < A := hD.trans_le (le_max_left _ _)
  obtain ⟨B, hB, hdiff⟩ := CompactIncrementDifferences.proof A agr (τ / 64)
    hA hagr (by positivity)
  refine ⟨B, hB, fun R _ P F hF hjet hcard hη hoff s hstep hsmall q v hq hch z herr => ?_⟩
  let f (t : ℝ) := normalizedExtension F (fun x => projectedFlow (P.cutoff x) t z (q x))
  have hf (t : ℝ) (ht : t ∈ Ioo (-(τ / 64)) (τ / 64)) :
      ContDiffAt ℝ 3 f t ∧ |deriv (deriv (deriv f)) t| ≤ D := by
    have ht₁ : |t| < τ / 8 := (abs_lt.mpr ht).trans (by linarith)
    exact hfD R τ F hF hjet P.supportSites hcard P.cutoff hη hoff z q t (by linarith)
      (flow_chart_small_time hη hoff hq hch z ht₁)
  have hval (t : ℝ) : f t = F (fineFlow hn P.cutoff z t q) := by
    unfold f
    simp only [← fineFlow_isProjected hn P.cutoff z q t]
    rw [CompactLocalCentres.normalizedExtension_coe]
  have hf₀ : f 0 = F q := by rw [hval, fineFlow_zero]; rfl
  have he (t : ℝ) (ht : t ∈ Ioo (-(τ / 64)) (τ / 64)) :
      |P.energy hn v z t - (f t - f 0)| ≤ A * Real.exp (-agr * s) := by
    rw [hval, hf₀]
    exact (herr t ht).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))
  rw [hstep] at hsmall ⊢
  exact hdiff s f (P.energy hn v z) (fun t ht => (hf t ht).1.contDiffWithinAt)
    (fun t ht => (hf t ht).2.trans (le_max_left _ _)) he hsmall

/-- The strict and weak numerical margins permit a perturbation of the curvature threshold. -/
theorem curvature_thresholds {a d h h' H : ℝ} (hH : 0 < H) (hh : H ≤ h)
    (he : |a - d| ≤ H / 12) (hnear : |h' - h| ≤ H / 12) :
    (d ≤ -4 * h → a ≤ -(3 * h')) ∧
    (a ≤ -(3 * h') → d ≤ -2 * h) := by
  rcases abs_le.mp he with ⟨ha, ha'⟩
  rcases abs_le.mp hnear with ⟨hd, hd'⟩
  exact ⟨fun hs => by linarith, fun hw => by linarith⟩

/-- Robust square-mass and ratio tests, in both directions. -/
theorem mass_thresholds {a b a' b' amin Λ T E : ℝ}
    (hΛ : 0 < Λ) (hamin : 0 < amin) (hE1 : E ≤ amin / 4) (hE2 : E ≤ T)
    (hE3 : (3 * Λ / 2 + 1) * E ≤ Λ * amin / 4)
    (h₁ : |a' - a| ≤ E) (h₂ : |b' - b| ≤ E) :
    ((amin ≤ a ∧ a ≤ 10 * T ∧ b ≤ Λ * a) →
      3 * amin / 4 ≤ a' ∧ a' ≤ 11 * T ∧ b' ≤ (3 * Λ / 2) * a') ∧
    ((3 * amin / 4 ≤ a' ∧ a' ≤ 11 * T ∧ b' ≤ (3 * Λ / 2) * a') →
      amin / 2 ≤ a ∧ a ≤ 12 * T ∧ b ≤ 2 * Λ * a) := by
  have hE : 0 ≤ E := (abs_nonneg _).trans h₁
  rcases abs_le.mp h₁ with ⟨ha, ha'⟩
  rcases abs_le.mp h₂ with ⟨hb, hb'⟩
  constructor
  · rintro ⟨hmin, hmax, hr⟩
    have hp : 3 * amin / 4 ≤ a' := by linarith
    refine ⟨hp, by linarith, ?_⟩
    have h₃ := mul_le_mul_of_nonneg_left (show a ≤ a' + E by linarith) hΛ.le
    have h₄ := mul_le_mul_of_nonneg_left hp (show 0 ≤ Λ / 2 by positivity)
    nlinarith
  · rintro ⟨hmin, hmax, hr⟩
    have hp : amin / 2 ≤ a := by linarith
    refine ⟨hp, by linarith, ?_⟩
    have h₃ := mul_le_mul_of_nonneg_left (show a' ≤ a + E by linarith)
      (show 0 ≤ 3 * Λ / 2 by positivity)
    have h₄ := mul_le_mul_of_nonneg_left hp (show 0 ≤ Λ / 2 by positivity)
    nlinarith

end
end SigmaModel.CompactObservationSelectors

