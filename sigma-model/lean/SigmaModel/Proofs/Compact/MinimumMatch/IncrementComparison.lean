module

public import SigmaModel.Proofs.Compact.MinimumMatch.Copy

/-!
# Compare conditional-energy increments at corresponding sites, P2:L1070.
-/

public section

namespace SigmaModel.CompactMinimumComparison

open Compact Finset

private theorem area_single {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    {T : Config X n} (z z' : TangentCoords T) (x : X)
    (h : ∀ y ≠ x, z y = z' y) :
    (∑ y, Real.log (1 - ‖z' y‖ ^ 2)) - (∑ y, Real.log (1 - ‖z y‖ ^ 2)) =
      Real.log (1 - ‖z' x‖ ^ 2) - Real.log (1 - ‖z x‖ ^ 2) := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single x]
  · intro y _ hy
    rw [h y hy, sub_self]
  · simp

/-- Increments of the area corrections of the copied spin only differ by the
distance of the two poles. -/
theorem W_increment_compare {g g' : Grid} {n : ℕ} (φ : ℝ → ℝ) {b E δ : ℝ}
    (hb : 0 < b)
    (U : Config g.X n → ℝ) (U' : Config g'.X n → ℝ)
    (V : Config g.Y n) (V' : Config g'.Y n) (T : Config g.X n) (T' : Config g'.X n)
    (z₀ z₁ : TangentCoords T) (z₀' z₁' : TangentCoords T')
    (h₀ : ∀ y, ‖z₀ y‖ ≤ 1 / 2) (h₁ : ∀ y, ‖z₁ y‖ ≤ 1 / 2)
    (h₀' : ∀ y, ‖z₀' y‖ ≤ 1 / 2) (h₁' : ∀ y, ‖z₁' y‖ ≤ 1 / 2)
    (x : g.X) (x' : g'.X) (hz : ∀ y ≠ x, z₀ y = z₁ y)
    (hz' : ∀ y ≠ x', z₀' y = z₁' y)
    (hT : ‖(T x : Amb n) - T' x'‖ ≤ δ)
    (hq₀ : Bg.spinGraphChart (T x) (z₀ x) = Bg.spinGraphChart (T' x') (z₀' x'))
    (hq₁ : Bg.spinGraphChart (T x) (z₁ x) = Bg.spinGraphChart (T' x') (z₁' x')) :
    let q₀ := graphConfig T z₀ (fun y => (h₀ y).trans (by norm_num))
    let q₁ := graphConfig T z₁ (fun y => (h₁ y).trans (by norm_num))
    let q₀' := graphConfig T' z₀' (fun y => (h₀' y).trans (by norm_num))
    let q₁' := graphConfig T' z₁' (fun y => (h₁' y).trans (by norm_num))
    |(U q₁ - U q₀) - (U' q₁' - U' q₀')| ≤ E →
    g.Wzero φ q₁ V - g.Wzero φ q₀ V = g'.Wzero φ q₁' V' - g'.Wzero φ q₀' V' →
    |(g.W φ b U V z₁ - g.W φ b U V z₀) -
      (g'.W φ b U' V' z₁' - g'.W φ b U' V' z₀')| ≤ E + 4 * δ / b := by
  dsimp only
  intro hU hN
  have ha₀ := area_log_compare (T x) (T' x')
    (graphConfig T z₀ (fun y => (h₀ y).trans (by norm_num)) x)
    (z₀ x) (z₀' x') (h₀ x) (h₀' x') rfl hq₀.symm
  have ha₁ := area_log_compare (T x) (T' x')
    (graphConfig T z₁ (fun y => (h₁ y).trans (by norm_num)) x)
    (z₁ x) (z₁' x') (h₁ x) (h₁' x') rfl hq₁.symm
  have harea : |(Real.log (1 - ‖z₁ x‖ ^ 2) - Real.log (1 - ‖z₀ x‖ ^ 2)) -
      (Real.log (1 - ‖z₁' x'‖ ^ 2) - Real.log (1 - ‖z₀' x'‖ ^ 2))| ≤ 8 * δ := by
    rw [show (Real.log (1 - ‖z₁ x‖ ^ 2) - Real.log (1 - ‖z₀ x‖ ^ 2)) -
      (Real.log (1 - ‖z₁' x'‖ ^ 2) - Real.log (1 - ‖z₀' x'‖ ^ 2)) =
      (Real.log (1 - ‖z₁ x‖ ^ 2) - Real.log (1 - ‖z₁' x'‖ ^ 2)) -
      (Real.log (1 - ‖z₀ x‖ ^ 2) - Real.log (1 - ‖z₀' x'‖ ^ 2)) by ring]
    have h := abs_add_le
      (Real.log (1 - ‖z₁ x‖ ^ 2) - Real.log (1 - ‖z₁' x'‖ ^ 2))
      (-(Real.log (1 - ‖z₀ x‖ ^ 2) - Real.log (1 - ‖z₀' x'‖ ^ 2)))
    rw [← sub_eq_add_neg, abs_neg] at h
    exact h.trans (by linarith)
  rw [W_graph_value φ b U V T z₁ (fun y => (h₁ y).trans (by norm_num)),
    W_graph_value φ b U V T z₀ (fun y => (h₀ y).trans (by norm_num)),
    W_graph_value φ b U' V' T' z₁' (fun y => (h₁' y).trans (by norm_num)),
    W_graph_value φ b U' V' T' z₀' (fun y => (h₀' y).trans (by norm_num))]
  rw [show ∀ u₀ u₁ u₀' u₁' n₀ n₁ n₀' n₁' a₀ a₁ a₀' a₁' : ℝ,
      n₁ - n₀ = n₁' - n₀' →
      (u₁ + n₁ + a₁ / (2 * b) - (u₀ + n₀ + a₀ / (2 * b))) -
        (u₁' + n₁' + a₁' / (2 * b) - (u₀' + n₀' + a₀' / (2 * b))) =
        (u₁ - u₀) - (u₁' - u₀') + ((a₁ - a₀) - (a₁' - a₀')) / (2 * b) by
    intros
    simp only [sub_div]
    linarith]
  · rw [area_single z₀ z₁ x hz, area_single z₀' z₁' x' hz']
    refine (abs_add_le _ _).trans (add_le_add hU ?_)
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * b)]
    exact (div_le_div_of_nonneg_right harea (by positivity)).trans_eq (by ring)
  · exact hN

end SigmaModel.CompactMinimumComparison
