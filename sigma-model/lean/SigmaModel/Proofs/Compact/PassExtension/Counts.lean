module

public import SigmaModel.Proofs.Compact.PassExtension.Locality

/-! Uniform support sizes and allocation row masses for P2:L1510. -/

public section

namespace SigmaModel.CompactPass
open Compact

theorem ball_card {R : ℕ} [NeZero R] (Y : Site R R) (r : ℕ) :
    (ball Y r).card ≤ (2 * r + 1) ^ 2 := by
  have he : ball Y r = Finset.univ.filter (fun Z => siteMaxDist Y Z ≤ r) := by
    ext Z
    simp [mem_ball_iff]
  rw [he]
  exact ScreenChains.ball_card Y r

theorem bond_count {R : ℕ} [NeZero R] (s : Finset (Bond R))
    (P : Finset (Site R R)) (h : ∀ e ∈ s, e.1 ∈ P) :
    s.card ≤ 2 * P.card := by
  classical
  have hs : s ⊆ P ×ˢ (Finset.univ : Finset (Fin 2)) := by
    intro e he
    simp [h e he]
  exact (Finset.card_le_card hs).trans_eq (by simp [Finset.card_product, mul_comm])

theorem guard_card (g : Grid) (hg : g.Legal) (j : g.TestLabel) (r : ℕ) :
    (g.guardPatch r j).card ≤ (2 * (r + 1) + 1) ^ 2 :=
  (Finset.card_le_card (guard_subset_ball g hg j r)).trans (ball_card _ _)

theorem RawData.H_mass {g : Grid} {n : ℕ} (D : RawData g n) (hA : D.A.Bounds)
    (a : g.InputChord) :
    ∑ e, D.A.H a e ≤ (2 * (2 * D.radius + 1 : ℕ) ^ 2 : ℕ) / (4 : ℝ) := by
  classical
  let s := Finset.univ.filter (fun e => D.A.H a e ≠ 0)
  have hs : ∑ e, D.A.H a e = ∑ e ∈ s, D.A.H a e := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro e _ he
    simpa [s] using he
  rw [hs]
  have hcount := (bond_count s (D.patch (.inl a)) (fun e he =>
    (D.patch_H a e (by simpa [s] using he)).1)).trans
      (Nat.mul_le_mul_left _ (ball_card (g.testCentre (.inl a)) D.radius))
  calc
    _ ≤ ∑ _e ∈ s, (1 / 4 : ℝ) := by
      apply Finset.sum_le_sum
      intro e _
      exact (Finset.single_le_sum (fun a _ => (hA.1 a e).2) (Finset.mem_univ a)).trans
        (hA.2.2.1 e)
    _ = (s.card : ℝ) / 4 := by simp [div_eq_mul_inv]
    _ ≤ _ := by gcongr

theorem bCoeff_mass (g : Grid) (hg : g.Legal) (hL : 10 ≤ g.L)
    (φ : ℝ → ℝ) (hφ : IsBump φ) (C₂ : ℝ) (hC₂ : 0 < C₂)
    (a : g.InputChord) :
    0 ≤ ∑ x, g.bCoeff φ C₂ a x ∧ ∑ x, g.bCoeff φ C₂ a x ≤ max 2 C₂ := by
  classical
  cases a with
  | inl e =>
    have h (x : g.X) : (if x = e.1 ∨ x = e.tip then (1 : ℝ) else 0) ≤
        (if x = e.1 then 1 else 0) + (if x = e.tip then 1 else 0) := by
      split_ifs <;> norm_num at *
      aesop
    simp only [Grid.bCoeff]
    refine ⟨Finset.sum_nonneg (fun x _ => by split_ifs <;> norm_num), ?_⟩
    exact (Finset.sum_le_sum fun x _ => h x).trans
      (by norm_num [Finset.sum_add_distrib])
  | inr Y =>
    simp only [Grid.bCoeff, ← Finset.mul_sum, CompactMargins.Q_sum g hg hL hφ, mul_one]
    exact ⟨hC₂.le, le_max_right _ _⟩

theorem J_mass (g : Grid) (hg : g.Legal) (hL : 10 ≤ g.L)
    (φ : ℝ → ℝ) (hφ : IsBump φ) (d : Tests) (hd : d.Valid)
    (C C₁ c₁ C₂ c₂ : ℝ) (hC : 0 < C) (hC₂ : 0 < C₂) (M : ℕ) (a : g.InputChord) :
    ∑ x, (Allocation.literal g d C (g.aCoeff C₁ c₁ C₂ c₂ d.τ M)
      (g.bCoeff φ C₂)).J a x ≤
        C * (max 1 (d.h ^ (-1 / 4 : ℝ))) * d.kpen ^ (1 / 4 : ℝ) *
          (max 2 C₂) ^ (3 / 2 : ℝ) * max 2 C₂ := by
  obtain ⟨h₀, h₁⟩ := bCoeff_mass g hg hL φ hφ C₂ hC₂ a
  simp only [Allocation.literal, ← Finset.mul_sum]
  have hi : g.inputScale d a ^ (-1 / 4 : ℝ) ≤ max 1 (d.h ^ (-1 / 4 : ℝ)) := by
    cases a with
    | inl e => simp [Grid.inputScale]
    | inr Y => exact le_max_right _ _
  have hi' : 0 ≤ g.inputScale d a ^ (-1 / 4 : ℝ) := by
    cases a <;> simp [Grid.inputScale, Real.rpow_nonneg hd.1.le]
  have hkp := Real.rpow_nonneg hd.2.1.le (1 / 4 : ℝ)
  have hr := Real.rpow_le_rpow h₀ h₁ (by norm_num : (0 : ℝ) ≤ 3 / 2)
  gcongr

end SigmaModel.CompactPass


