module

public import SigmaModel.Proofs.Moves.Flow.PowerCertificate
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
public import SigmaModel.Proofs.Compact.PassExtension.Geometry

/-!
# Chart and energy certificates for CompactObservationSelectors
P2:L1594–1598, L1640–1648, L1686–1696, L1724.

A touched-bond guard allows the descent lemma to start from either endpoint in the chart.
The displacement and weighted-energy estimates then control the fractional path.
-/

public section

namespace SigmaModel.CompactObservationSelectors

open SigmaModel.Compact

variable {R n : ℕ}

private theorem chord_le_add {q Q : Config (Site R R) n} {u : ℝ}
    (h : ∀ x, ‖(Q x : Amb n) - q x‖ ≤ u) (e : Bond R) :
    chord Q e ≤ chord q e + 2 * u := by
  have he : (Q e.1 : Amb n) - Q e.tip =
      ((Q e.1 : Amb n) - q e.1) + ((q e.1 : Amb n) - q e.tip) +
        ((q e.tip : Amb n) - Q e.tip) := by abel
  unfold chord
  rw [he]
  have h₁ := norm_add_le (((Q e.1 : Amb n) - q e.1) + ((q e.1 : Amb n) - q e.tip))
    ((q e.tip : Amb n) - Q e.tip)
  have h₂ := norm_add_le ((Q e.1 : Amb n) - q e.1) ((q e.1 : Amb n) - q e.tip)
  have h₃ := h e.tip
  rw [norm_sub_rev] at h₃
  linarith [h e.1]

theorem endpoint_charts {τ : ℝ} (hτ : 0 < τ) {A : Finset (Site R R)}
    {q q' : Config (Site R R) n} (hfix : ∀ x ∉ A, q' x = q x)
    (hguard : ∀ e : Bond R, e.1 ∈ A ∨ e.tip ∈ A →
      chord q e ≤ τ / 8 ∧ chord q' e ≤ τ / 8)
    (hchart : q ∈ chart τ ∨ q' ∈ chart τ) : q ∈ chart τ ∧ q' ∈ chart τ := by
  suffices ∀ e : Bond R, chord q e < τ ∧ chord q' e < τ from
    ⟨fun e => (this e).1, fun e => (this e).2⟩
  intro e
  by_cases he : e.1 ∈ A ∨ e.tip ∈ A
  · obtain ⟨h, h'⟩ := hguard e he
    exact ⟨by linarith, by linarith⟩
  · have heq : chord q' e = chord q e := by
      simp only [chord, hfix _ (fun h => he (Or.inl h)), hfix _ (fun h => he (Or.inr h))]
    rcases hchart with h | h
    · exact ⟨h e, heq ▸ h e⟩
    · exact ⟨heq ▸ h e, h e⟩

theorem chart_along_flow [NeZero R] {τ : ℝ} (hτ : 0 < τ) {A : Finset (Site R R)}
    {q Q : Config (Site R R) n} (hq : q ∈ chart τ) (hfix : ∀ x ∉ A, Q x = q x)
    (hguard : ∀ e : Bond R, e.1 ∈ A ∨ e.tip ∈ A → chord q e ≤ τ / 16)
    (hdisp : ∀ x, ‖(Q x : Amb n) - q x‖ ≤ τ / 64) :
    Q ∈ chart τ ∧ ∀ e : Bond R, e.1 ∈ A ∨ e.tip ∈ A → chord Q e ≤ 3 * τ / 32 := by
  have ht (e : Bond R) (he : e.1 ∈ A ∨ e.tip ∈ A) : chord Q e ≤ 3 * τ / 32 := by
    linarith [chord_le_add hdisp e, hguard e he]
  refine ⟨fun e => ?_, ht⟩
  by_cases he : e.1 ∈ A ∨ e.tip ∈ A
  · have := ht e he
    linarith
  · have heq : chord Q e = chord q e := by
      simp only [chord, hfix _ (fun h => he (Or.inl h)), hfix _ (fun h => he (Or.inr h))]
    rw [heq]
    exact hq e

/-- The chart-independent endpoint guard gives the rule's chord margin. -/
theorem chordMargin_of_fixed {Y B : Type*} [DecidableEq B] {block : Site R R → B}
    {obs : Y → B} {j : MoveRule (Site R R) Y B block obs n} {τ : ℝ}
    (A : j.Mark → Finset (Site R R))
    (hfix : ∀ r mark x, x ∉ A mark → (j.map mark r).1 x = r.1 x)
    (hguard : ∀ r mark, (r, mark) ∈ j.support → ∀ e : Bond R,
      e.1 ∈ A mark ∨ e.tip ∈ A mark →
      chord r.1 e ≤ τ / 8 ∧ chord (j.map mark r).1 e ≤ τ / 8) :
    j.ChordMargin τ := by
  intro r mark hs e
  by_cases he : e.1 ∈ A mark ∨ e.tip ∈ A mark
  · exact Or.inr (hguard r mark hs e he)
  · exact Or.inl ⟨(hfix r mark _ (fun h => he (Or.inl h))).symm,
      (hfix r mark _ (fun h => he (Or.inr h))).symm⟩

/-- Descent of the high-flow power certificate applies to every full weighted energy. -/
theorem high_flow_weighted_decrease [NeZero R] (hR : 3 ≤ R) {rate : ℝ} (hrate : 0 ≤ rate)
    {y : Site R R} {k : ℕ} {q q' : Config (Site R R) n}
    (hfix : ∀ x ∉ ball y k, q' x = q x)
    (hcert : decreasesCertificate rate (2 * k + 1) (ball y k) q q') :
    ∀ x, weightedEnergy rate q' x ≤ weightedEnergy rate q x := by
  apply CompactPowerCertificate.proof n R hR rate _ hrate q q' (ball y k) y
  · exact fun x hx => (hfix x hx).symm
  · intro e he
    have ht : siteDist e.1 e.tip ≤ 1 := Bg.PathGeometry.dist_step_le e
    have h₁ := Bg.PathGeometry.dist_triangle y e.1 e.tip
    have h₂ := Bg.PathGeometry.dist_triangle y e.tip e.1
    rw [Bg.PathGeometry.dist_comm e.tip e.1] at h₂
    have hmax (x : Site R R) (hx : x ∈ ball y k) : siteDist y x ≤ 2 * k := by
      have h := (CompactPass.mem_ball_iff y x k).mp hx
      unfold siteMaxDist at h
      unfold siteDist
      omega
    have hh : siteDist y e.1 ≤ 2 * k + 1 ∧ siteDist y e.tip ≤ 2 * k + 1 := by
      rcases he with he | he
      · have := hmax _ he
        omega
      · have := hmax _ he
        omega
    exact ⟨(min_le_left _ _).trans hh.1, hh⟩
  · exact hcert

end SigmaModel.CompactObservationSelectors
