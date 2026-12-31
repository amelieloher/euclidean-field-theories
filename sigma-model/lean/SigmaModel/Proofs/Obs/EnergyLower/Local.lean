module

public import SigmaModel.Proofs.Obs.EnergyLower.ResidualSum
public import SigmaModel.Proofs.Obs.EnergyLower.Gains

/-! Combining gains and losses for EnergyLower (L1294–L1297). -/

public section

namespace SigmaModel.ObsEnergyLower

open Classical

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G'] [Fintype G] [Fintype G']
    {n : ℕ} {X : Data G G' n} {A : ℕ → ℝ}

/-- The numerical requirements on the uniform gain and loss constants. -/
structure GainBudget (B K C Cmask t : ℝ) (X : Data G G' n) : Prop where
  t_nonneg : 0 ≤ t
  fine : t ≤ min (X.c₀ / 128) (X.d / 4)
  block : t ≤ 1 / 2
  coarse : t ≤ X.c₀ / 2 - X.d
  short_gain : B * K / X.g.side ≤ √X.c₀ / 8
  long_gain : (B * K / X.g.side) * √X.c₀ ≤ X.d / 4
  W : B * K + 1 ≤ X.W
  loss : B * K / X.g.side * (B * Cmask + B) + K * B * C / X.g.side ≤ X.d / 2

theorem local_energy (h : Valid X A) {c B D τ K C Cmask t N : ℝ}
    (hb : Bounds X c B D τ) (hg : GainBudget B K C Cmask t X)
    (hc : 0 ≤ c) (hB : 1 ≤ B) (hD : 1 ≤ D) (hτ : 0 ≤ τ)
    (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hz : ∀ r : RowOf G', X.Near (6 * X.M) (X.base (rowSite r)) →
      ‖X.energy.ζ r‖ ≤ K * X.u)
    (hmean : ∀ Y, ‖meanError X Y‖ ≤ 256 * (X.g.side : ℝ) ^ 2 * X.u ^ 2 +
      C / X.g.side * meanLong X Y)
    (hcount : ∀ f : EdgeOf G, ∑ e ∈ X.fine,
      Real.exp (-(1 / X.R) * X.T.placeDist (X.T.bondPlace e) (X.T.bondPlace f)) ≤ Cmask)
    (hcard : (X.coarse.card : ℝ) ≤ N * (X.M : ℝ) ^ 2 * X.m.card)
    (herr : (K * N * ((16 * D ^ 2 + 8 * D ^ 3) + 512 * B * (X.g.side : ℝ) ^ 2)) *
      (X.M : ℝ) ^ 2 * (X.u * τ + X.u ^ 3) ≤ t / 2 * X.u ^ 2) :
    t / 2 * X.u ^ 2 * X.m.card ≤ assignedEnergy X.energy X.g X.T X.T' X.M X.m := by
  let a := B * K / (X.g.side : ℝ)
  have hB₀ : 0 ≤ B := by linarith
  have hside := side_pos h
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hshift (i : Fin 2) (e : EdgeOf G) (he : e ∈ X.fine) :
      ‖X.energy.zw (Sum.inl (i, e))‖ ≤ a * X.u := by
    convert fine_shift h hb hc hK hz e he i using 1
    dsimp [a]
    ring
  have hblock (Y : G') (hY : Y ∈ X.blocks) :
      ‖X.energy.zw (Sum.inr Y)‖ ≤ (B * K) * X.u := by
    exact (block_shift h hb hc hK hz Y hY).trans_eq (by ring)
  have hF := fine_gain h hg.short_gain hg.long_gain hg.fine (hshift 0)
  have hY := block_gain h hg.block hg.W hblock
  have hO := coarse_gain h hg.t_nonneg hg.coarse
  have hm := mask_loss h hb hc ha hB₀ (hshift 1) hcount
  have hr := residual_loss h hb hc hB₀ hD hτ hC hK hmean hz hcard
  have hcardM : (X.m.card : ℝ) ≤
      X.markedFine.card + X.markedBlock.card + X.markedCoarse.card := by
    exact_mod_cast mark_count (X := X)
  have hmarks := mul_le_mul_of_nonneg_left hcardM
    (mul_nonneg hg.t_nonneg (sq_nonneg X.u))
  have hreserve := mul_le_mul_of_nonneg_right hg.loss
    (mul_nonneg h.upos.le (Finset.sum_nonneg fun _ _ => norm_nonneg _ :
      0 ≤ ∑ e ∈ X.longs, ‖X.T.diff X.q e‖))
  have herror := mul_le_mul_of_nonneg_right herr (Nat.cast_nonneg (α := ℝ) X.m.card)
  have ht := assigned_ge (X := X)
  dsimp [a] at hm hF
  simp only [div_eq_mul_inv] at hreserve hm hr hF
  nlinarith only [hmarks, hreserve, herror, hF, hY, hO, hm, hr, ht]

end SigmaModel.ObsEnergyLower
