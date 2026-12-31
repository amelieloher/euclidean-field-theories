module

public import SigmaModel.Proofs.Del.SampleJoin.EdgeTransfer

/-!
# Deletion ratios, scales and margins for DelSampleJoin

The cutoff tails are small at a fixed large ratio. The minimum lattice scale
then controls shrinking profiles, and the ball margin leaves room for both
the cutoff and the prescribed insertion event, P2:L4509–4519.
-/

public section

namespace SigmaModel.DelSampleJoin

open Compact Del

theorem rules_sampling_bounds {L : ℕ} {r : Rules 3 L} (hr : r.Valid) :
    2 ≤ L ∧ 0 < r.t.τ ∧ 0 < r.t.ε ∧ 0 < r.τzero ∧ r.τzero < r.t.τ / 8 ∧
      8 * r.t.T ≤ r.τzero ^ Compact.p := by
  have hL := hr.2.1
  have ht := hr.2.2.2.2.1
  have hτ : 0 < r.t.τ := by unfold Tests.Valid at ht; tauto
  have hε : 0 < r.t.ε := by unfold Tests.Valid at ht; tauto
  refine ⟨by omega, hτ, hε, ?_⟩
  unfold Rules.Valid at hr
  tauto

theorem choose_path_margin {L : ℕ} {r : Rules 3 L} (hr : r.Valid) {s : ℝ} (hs : 0 < s) :
    let b := min r.t.τ r.t.ε / 4
    0 < b ∧ ∃ δ : ℝ, 0 < δ ∧ b + 2 * (2 * δ) ≤ min r.t.τ r.t.ε ∧
      r.τzero + 2 * (2 * δ) ≤ r.t.τ ∧ 2 * (2 * δ) ≤ s ^ (-4 : ℝ) := by
  intro b
  obtain ⟨_, hτ, hε, _, hzero, _⟩ := rules_sampling_bounds hr
  have hmin : 0 < min r.t.τ r.t.ε := lt_min hτ hε
  have hb : 0 < b := by positivity
  let δ := min (b / 4) (s ^ (-4 : ℝ) / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδb : δ ≤ b / 4 := min_le_left _ _
  have hδs : δ ≤ s ^ (-4 : ℝ) / 4 := min_le_right _ _
  have hbτ := min_le_left r.t.τ r.t.ε
  exact ⟨hb, δ, hδ, by dsimp [b] at hδb ⊢; linarith, by dsimp [b] at hδb; linarith, by linarith⟩

theorem choose_profile_controls (increment : DelSmoothIncrement.Stmt)
    {L : ℕ} {rules : Rules 3 L} (hrules : rules.Valid)
    {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ) {frame : Sph 3 → Sph 3} (hframe : Del.IsFrame frame)
    {b e eps : ℝ} (hb : 0 < b) (he : 0 < e) (hreserve : e ≤ eps / 2) :
    ∃ Dmin : ℝ, 1 ≤ Dmin ∧ ∀ D ≥ Dmin,
      ∃ smin : ℝ, 1 ≤ smin ∧ ∀ s ≥ smin, Nonempty (ProfileControls rules ψ frame b e eps D s) := by
  obtain ⟨C₁, hC₁, hmove⟩ := move_transfer increment hrules hψ
  obtain ⟨C₂, hC₂, hshrink⟩ := shrink_transfer increment hrules hψ hframe he hb
  let Dmin := max 1 (max (C₁ / e) (C₂ / e))
  have hDmin : 1 ≤ Dmin := le_max_left _ _
  refine ⟨Dmin, hDmin, fun D hD => ?_⟩
  have hD' := hDmin.trans hD
  have htail (C : ℝ) (hC : C / e ≤ D) : C / D ^ 2 ≤ e := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hprod := (div_le_iff₀ he).mp hC
    have hs : D ≤ D ^ 2 :=
      by nlinarith only [mul_nonneg (sub_nonneg.mpr hD') (show 0 ≤ D by linarith)]
    exact hprod.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hs he.le)
  have h₁ := htail C₁ (((le_max_left _ _).trans (le_max_right _ _)).trans hD)
  have h₂ := htail C₂ (((le_max_right _ _).trans (le_max_right _ _)).trans hD)
  obtain ⟨s₀, b₀, K, hs₀, hb₀, hK, hS⟩ := hshrink D hD'
  refine ⟨max 4 s₀, hs₀.trans (le_max_right _ _), fun s hs => ?_⟩
  exact ⟨⟨C₁, C₂, s₀, b₀, K, he, hreserve, hb, hD', (le_max_left _ _).trans hs,
    (le_max_right _ _).trans hs, hb₀, hK, h₁, h₂, hmove, hS⟩⟩

end SigmaModel.DelSampleJoin
