module

public import SigmaModel.Defs.Replace.Energy
public import SigmaModel.Proofs.Compact.Increment.Geometry
public import Mathlib.Tactic.FinCases

/-! Energy bounds for CompactReplacementSpread, P2:L1373–1377.
-/

public section

namespace SigmaModel.Replace

open Compact

/-- A coordinate square contains its centre for every period and radius. -/
theorem centre_mem_ball {R : ℕ} (x : Site R R) (r : ℕ) : x ∈ ball x r := by
  simp only [ball, square, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  exact ⟨r, r, ⟨by omega, by omega⟩, by ext <;> simp⟩

/-- The nearest neighbours of the centre belong to every square of radius at least one. -/
theorem neighbours_mem_ball {R : ℕ} (x : Site R R) (r : ℕ) (hr : 1 ≤ r) (i : Fin 2) :
    x + step R R i ∈ ball x r ∧ x - step R R i ∈ ball x r := by
  simp only [ball, square, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  fin_cases i
  · exact ⟨⟨s+2, s+1, ⟨by omega, by omega⟩, by ext <;> simp [step]; ring⟩,
      ⟨s, s+1, ⟨by omega, by omega⟩, by ext <;> simp [step]; ring⟩⟩
  · exact ⟨⟨s+1, s+2, ⟨by omega, by omega⟩, by ext <;> simp [step]; ring⟩,
      ⟨s+1, s, ⟨by omega, by omega⟩, by ext <;> simp [step]; ring⟩⟩

/-- The normalized energy is nonnegative for nonnegative penalty strength. -/
theorem F_nonneg {R : ℕ} [NeZero R] {lam u : ℝ} (hlam : 0 ≤ lam)
    (v : Site R R → Amb 3) (x : Site R R) (l : ℝ) : 0 ≤ F lam u v x l := by
  unfold F E energy W scale
  positivity

/-- Normalized energy increases with the square radius. -/
theorem F_mono {R : ℕ} [NeZero R] {lam u : ℝ} (hlam : 0 ≤ lam)
    (v : Site R R → Amb 3) (x : Site R R) : Monotone (F lam u v x) := by
  intro a b hab
  unfold F E energy
  apply div_le_div_of_nonneg_right _ (by unfold scale; positivity)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · have h := ball_mono_radius x (Nat.floor_mono hab)
    intro e he
    simp only [insideBonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      and_true] at he ⊢
    exact ⟨h he.1, h he.2⟩
  · intro e _ _
    unfold W
    positivity

/-- The central bond supplies u² to the normalized energy on every square of radius
at least one, with either endpoint used as the centre. -/
theorem central_bond_lower {R : ℕ} [NeZero R] (P : Problem R)
    (hP : P.Local) {l : ℝ} (hl : 1 ≤ l) : P.u ^ 2 ≤ P.F l := by
  obtain ⟨hv, -, hδu, -, -⟩ := hP
  have hζ : 0 < P.d.ζ := hv.2.2.1
  have hδ : 0 < P.d.δ := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hδ, _⟩ := hv
    exact hδ
  have hu : 0 < P.u := hδ.trans_le hδu
  have hlam : 0 ≤ lambda P.d := by unfold lambda; positivity
  have hS : 0 < scale (lambda P.d) P.u := by unfold scale; positivity
  have hr : 1 ≤ radius l := Nat.le_floor (by simpa using hl)
  have hmem : P.central ∈ insideBonds (ball P.x (radius l)) := by
    have hs := centre_mem_ball P.x (radius l)
    have hn := neighbours_mem_ball P.x (radius l) hr P.central.2
    simp only [insideBonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
    rcases P.end_mem with h | h
    · refine ⟨h ▸ hs, ?_⟩
      simp only [Bond.tip]; rw [h]; exact hn.1
    · refine ⟨?_, h ▸ hs⟩
      have : P.central.1 = P.x - step R R P.central.2 := by rw [← h]; simp [Bond.tip]
      rw [this]; exact hn.2
  have hW : W (lambda P.d) ‖diff (Replace.ambient P.q) P.central‖ ≤
      E (lambda P.d) (Replace.ambient P.q) P.x l := by
    unfold E energy
    exact Finset.single_le_sum (f := fun e => W (lambda P.d) ‖diff (Replace.ambient P.q) e‖)
      (fun e _ => by unfold W; positivity) hmem
  have hn : ‖diff (Replace.ambient P.q) P.central‖ = P.u := by
    unfold diff Replace.ambient Problem.u chord; exact norm_sub_rev _ _
  have hWu : W (lambda P.d) P.u = P.u ^ 2 * scale (lambda P.d) P.u := by
    unfold W scale Compact.p
    rw [show (5/2:ℝ) = 2 + 1/2 by norm_num, Real.rpow_add hu, Real.sqrt_eq_rpow]
    norm_cast; ring
  rw [hn, hWu] at hW
  exact (le_div_iff₀ hS).2 hW

end SigmaModel.Replace
