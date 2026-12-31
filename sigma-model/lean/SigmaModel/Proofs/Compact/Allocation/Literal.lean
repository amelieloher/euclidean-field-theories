module

public import SigmaModel.Proofs.Compact.Allocation.CoeffBounds
public import SigmaModel.Proofs.Compact.Allocation.Penalty

/-!
# Bounds and domination for the literal allocation (P2:L1134–1143)
-/

public section

open Finset

namespace SigmaModel.Compact.AllocationProof

theorem literal_bounds (g : Grid) (d : Tests) {C R N D E : ℝ}
    (a : g.InputChord → Bond g.coarse → ℝ) (b : g.InputChord → g.X → ℝ)
    (hC : 0 < C) (hk : 0 < d.kpen) (hh : 1 ≤ d.h)
    (hr : 0 ≤ R) (hn : 0 ≤ N) (hd : 0 ≤ D)
    (h : RowColumns g (Allocation.literal g d C a b) R N D E)
    (hf : C * R ^ (3/2 : ℝ) * (R * ((g.L : ℝ)+1)^2) ≤ 1/8)
    (hN : C * d.h ^ (-1/4 : ℝ) * N ^ (3/2 : ℝ) * N ≤ 1/8)
    (hB : C * d.kpen ^ (1/4 : ℝ) * D ^ (3/2 : ℝ) * E ≤ 1/2) :
    (Allocation.literal g d C a b).Bounds := by
  let A := Allocation.literal g d C a b
  have hs (j : g.InputChord) : 1 ≤ g.inputScale d j := by
    cases j <;> simp [Grid.inputScale, hh]
  have hspos (j : g.InputChord) : 0 < g.inputScale d j := (by norm_num : (0:ℝ)<1).trans_le (hs j)
  have hsle (j : g.InputChord) : g.inputScale d j ^ (-1/4 : ℝ) ≤ 1 := by
    rw [← Real.rpow_zero (g.inputScale d j)]
    exact Real.rpow_le_rpow_of_exponent_le (hs j) (by norm_num)
  have ha (j : g.InputChord) : 0 ≤ ∑ e, a j e := sum_nonneg fun e _ => h.a_nonneg j e
  have hb (j : g.InputChord) : 0 ≤ ∑ x, b j x := sum_nonneg fun x _ => h.b_nonneg j x
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j e
    refine ⟨h.a_nonneg j e, ?_⟩
    simp only [Allocation.literal]
    have : 0 ≤ a j e := h.a_nonneg j e
    exact mul_nonneg (mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg (hspos j).le _))
      (Real.rpow_nonneg (ha j) _)) this
  · intro j x
    refine ⟨h.b_nonneg j x, ?_⟩
    simp only [Allocation.literal]
    have : 0 ≤ b j x := h.b_nonneg j x
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC.le
      (Real.rpow_nonneg (hspos j).le _)) (Real.rpow_nonneg hk.le _))
        (Real.rpow_nonneg (hb j) _)) this
  · intro e
    rw [Fintype.sum_sum_type]
    have h₁ : ∑ f : Bond g.fine, A.H (.inl f) e ≤ 1/8 := by
      calc
        _ ≤ ∑ f : Bond g.fine, (C * R ^ (3/2 : ℝ)) * a (.inl f) e := by
          apply sum_le_sum
          intro f _
          simp only [A, Allocation.literal, Grid.inputScale, Real.one_rpow, mul_one]
          have : ∑ z, a (.inl f) z ≤ R := h.fine_row f
          have : 0 ≤ a (.inl f) e := h.a_nonneg (.inl f) e
          have := ha (.inl f)
          gcongr
        _ ≤ _ := by
          rw [← mul_sum]
          exact (mul_le_mul_of_nonneg_left (h.fine_col e) (by positivity)).trans hf
    have h₂ : ∑ Y : g.Y, A.H (.inr Y) e ≤ 1/8 := by
      calc
        _ ≤ ∑ Y : g.Y, (C * d.h ^ (-1/4 : ℝ) * N ^ (3/2 : ℝ)) * a (.inr Y) e := by
          apply sum_le_sum
          intro Y _
          simp only [A, Allocation.literal, Grid.inputScale]
          have : ∑ z, a (.inr Y) z ≤ N := h.noise_row Y
          have : 0 ≤ a (.inr Y) e := h.a_nonneg (.inr Y) e
          have := ha (.inr Y)
          gcongr
        _ ≤ _ := by
          rw [← mul_sum]
          exact (mul_le_mul_of_nonneg_left (h.noise_col e) (by positivity)).trans hN
    linarith
  · intro x
    calc
      _ ≤ ∑ j, (C * d.kpen ^ (1/4 : ℝ) * D ^ (3/2 : ℝ)) * b j x := by
        apply sum_le_sum
        intro j _
        simp only [Allocation.literal]
        have : ∑ y, b j y ≤ D := h.b_row j
        have := hsle j
        have : 0 ≤ b j x := h.b_nonneg j x
        have := hb j
        calc
          _ ≤ C * 1 * d.kpen ^ (1/4 : ℝ) * D ^ (3/2 : ℝ) * b j x := by gcongr
          _ = _ := by ring
      _ ≤ _ := by
        rw [← mul_sum]
        exact (mul_le_mul_of_nonneg_left (h.b_col x) (by positivity)).trans hB

theorem literal_dominates (g : Grid) (d : Tests) {c C A₀ R N D E : ℝ}
    (a : g.InputChord → Bond g.coarse → ℝ) (b : g.InputChord → g.X → ℝ)
    (hd : d.Valid) (hp : PenaltyBounds d c C A₀)
    (h : RowColumns g
      (Allocation.literal g d (C * (2 ^ (5/2 : ℝ))^2 / c) a b) R N D E)
    (hf : A₀ * (R + Real.sqrt d.kpen * D) ≤ 1/2)
    (hn : A₀ * (N + Real.sqrt d.kpen * D) ≤ Real.sqrt d.h / 2)
    {n : ℕ} (φ : ℝ → ℝ) (q : Config g.X n) (V : Config g.Y n) (S : Config g.X n)
    (ht : ∀ j, g.inputChord φ q V j ≤
      (∑ e, a j e * chord V e) + ∑ x, b j x * residualChord q S x) :
    (Allocation.literal g d (C * (2 ^ (5/2 : ℝ))^2 / c) a b).Dominates φ d q V S := by
  intro j
  have hscale : 0 < g.inputScale d j := by cases j <;> simp [Grid.inputScale, hd.1]
  have hsmall : A₀ * ((∑ e, a j e) + Real.sqrt d.kpen * ∑ x, b j x) ≤
      Real.sqrt (g.inputScale d j) / 2 := by
    have hbr := h.b_row j
    cases j with
    | inl f =>
      simp only [Grid.inputScale, Real.sqrt_one]
      exact (mul_le_mul_of_nonneg_left
        (add_le_add (h.fine_row f) (mul_le_mul_of_nonneg_left hbr (Real.sqrt_nonneg _)))
        hp.threshold_pos.le).trans hf
    | inr Y =>
      simp only [Grid.inputScale]
      exact (mul_le_mul_of_nonneg_left
        (add_le_add (h.noise_row Y) (mul_le_mul_of_nonneg_left hbr (Real.sqrt_nonneg _)))
        hp.threshold_pos.le).trans hn
  have hδ : 0 < d.δ := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp' := penalty_allocate hp hscale hd.2.1 hδ (a j) (b j)
    (chord V) (residualChord q S) (h.a_nonneg j) (h.b_nonneg j)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (show 0 ≤ g.inputChord φ q V j by cases j <;> exact norm_nonneg _) (ht j) hsmall
  refine hp'.trans_eq ?_
  simp only [Allocation.literal, mul_assoc, ← mul_sum]
  ring

end SigmaModel.Compact.AllocationProof


