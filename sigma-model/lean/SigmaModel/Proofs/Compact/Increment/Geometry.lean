module

public import SigmaModel.Defs.Moves.Reflection

/-! Coordinate-square geometry for the increments, P2:L1175–1179 and L1222. -/

public section

namespace SigmaModel.Compact

/-- Centring a larger coordinate square retains the smaller square, even across the cut. -/
theorem ball_mono_radius {R : ℕ} (x : Site R R) {r t : ℕ} (h : r ≤ t) :
    ball x r ⊆ ball x t := by
  intro y hy
  simp only [ball, square, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists] at hy ⊢
  obtain ⟨i, j, ⟨hi, hj⟩, rfl⟩ := hy
  refine ⟨i + (t - r), j + (t - r), ⟨by omega, by omega⟩, ?_⟩
  have ht : ((t - r : ℕ) : ZMod R) = (t : ZMod R) - (r : ZMod R) := by
    rw [Nat.cast_sub h]
  apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Nat.cast_add, ht] <;> abel

/-- Cardinality bound for a coordinate square; no injectivity assumption on the projection. -/
theorem ball_card_le_square {R : ℕ} (x : Site R R) (r : ℕ) :
    (ball x r).card ≤ (2 * r + 1) ^ 2 := by
  unfold ball square
  exact Finset.card_image_le.trans (by simp [Finset.card_product, pow_two])

/-- The inner core of a centred square is the concentric coordinate square. -/
theorem centered_squareCore {R : ℕ} (x : Site R R) (r s : ℕ) :
    squareCore (x - (((r + s : ℕ) : ZMod R), ((r + s : ℕ) : ZMod R)))
      (2 * (r + s)) s = ball x r := by
  unfold squareCore ball
  have hsize : 2 * (r + s) + 1 - 2 * s = 2 * r + 1 := by omega
  rw [hsize]
  congr 1
  apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Nat.cast_add] <;> abel

end SigmaModel.Compact
