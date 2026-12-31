module

public import SigmaModel.Proofs.Obs.EnergyLower.Residual

/-! Sum of the adjoint and isometry losses for EnergyLower (L1289–L1292). -/

public section

namespace SigmaModel.ObsEnergyLower

open Classical EnergyLowerAt ObsEnergy
open scoped RealInnerProductSpace

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G'] [Fintype G] [Fintype G']
    {n : ℕ} {X : Data G G' n} {A : ℕ → ℝ} {c B D τ C K : ℝ}

omit [Fintype G] in
private theorem row_sum_on_assigned (hb : Bounds X c B D τ) (hc : 0 ≤ c) (Y : G') :
    ∑ f ∈ X.coarse, ∑ i : Fin 2, |X.cut.isoM (Sum.inr Y) (i, f)| ≤ B := by
  have hrow := rowAbs_of_weighted hb.M₂.kept hc (fun _ _ => dist_nonneg X.T' _ _)
  calc
    _ ≤ ∑ f : EdgeOf G', ∑ i : Fin 2, |X.cut.isoM (Sum.inr Y) (i, f)| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    _ = ∑ r : RowOf G', |X.cut.isoM (Sum.inr Y) r| := by
      exact (Fintype.sum_prod_type_right (fun r : RowOf G' => |X.cut.isoM (Sum.inr Y) r|)).symm
    _ ≤ B := by simpa only [tsum_fintype, Real.norm_eq_abs] using (hrow Y).2

private theorem sum_meanLongAt (h : Valid X A) (hb : Bounds X c B D τ)
    (hc : 0 ≤ c) (hB : 0 ≤ B) :
    ∑ f ∈ X.coarse, ∑ i : Fin 2, meanLongAt X (i, f) ≤
      B * ∑ e ∈ X.longs, ‖X.T.diff X.q e‖ := by
  calc
    _ = ∑ Y ∈ X.means, (∑ f ∈ X.coarse, ∑ i : Fin 2,
          |X.cut.isoM (Sum.inr Y) (i, f)|) * meanLong X Y := by
      simp only [meanLongAt, Finset.sum_mul]
      calc
        _ = ∑ f ∈ X.coarse, ∑ Y ∈ X.means, ∑ i : Fin 2,
            |X.cut.isoM (Sum.inr Y) (i, f)| * meanLong X Y :=
          Finset.sum_congr rfl fun f _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ ≤ B * ∑ Y ∈ X.means, meanLong X Y := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun Y _ =>
        mul_le_mul_of_nonneg_right (row_sum_on_assigned hb hc Y) (meanLong_nonneg Y)
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_meanLong h) hB

private theorem residual_at (h : Valid X A) (hb : Bounds X c B D τ)
    (hc : 0 ≤ c) (hD : 1 ≤ D) (hτ : 0 ≤ τ) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hm : ∀ Y, ‖meanError X Y‖ ≤ 256 * (X.g.side : ℝ) ^ 2 * X.u ^ 2 +
      C / X.g.side * meanLong X Y)
    (hz : ∀ r : RowOf G', X.Near (6 * X.M) (X.base (rowSite r)) →
      ‖X.energy.ζ r‖ ≤ K * X.u)
    (f : EdgeOf G') (hf : f ∈ X.coarse) :
    -(K * X.u * ((16 * D ^ 2 + 8 * D ^ 3) * τ +
      512 * B * (X.g.side : ℝ) ^ 2 * X.u ^ 2 +
        C / X.g.side * ∑ i : Fin 2, meanLongAt X (i, f))) ≤
        X.energy.U f + X.energy.Z f := by
  have hu := h.upos
  have hn : X.Near (5 * X.M) (X.base f.1) := (Finset.mem_filter.mp hf).2
  have hζ (i : Fin 2) : ‖X.energy.ζ (i, f)‖ ≤ K * X.u :=
    hz (i, f) (near_mono (by linarith [M_pos h]) hn)
  have hU (i : Fin 2) :
      -(K * X.u * (8 * D ^ 2 * τ + 256 * B * (X.g.side : ℝ) ^ 2 * X.u ^ 2 +
        C / X.g.side * meanLongAt X (i, f))) ≤
        ⟪X.energy.ζ (i, f), uRow X (i, f)⟫ := by
    have hnorm := uRow_bound h hb hc hD hτ hC hm (i, f) hn
    have hh := mul_le_mul (hζ i) hnorm (norm_nonneg _) (by positivity : 0 ≤ K * X.u)
    have hi := (neg_abs_le _).trans (le_rfl : _ ≤ ⟪X.energy.ζ (i, f), uRow X (i, f)⟫)
    linarith [abs_real_inner_le_norm (X.energy.ζ (i, f)) (uRow X (i, f))]
  have hZ (i : Fin 2) : -(K * X.u * (8 * D ^ 3 * τ)) ≤
      ⟪X.energy.ζ (i, f), zRow X (i, f)⟫ := by
    have hh := mul_le_mul (hζ i) (zRow_bound h hb hD hτ (i, f))
      (norm_nonneg _) (by positivity : 0 ≤ K * X.u)
    have hi := neg_abs_le ⟪X.energy.ζ (i, f), zRow X (i, f)⟫
    linarith [abs_real_inner_le_norm (X.energy.ζ (i, f)) (zRow X (i, f))]
  have hU' := add_le_add (hU 0) (hU 1)
  have hZ' := add_le_add (hZ 0) (hZ 1)
  change _ ≤ (∑ i : Fin 2, ⟪X.energy.ζ (i, f), uRow X (i, f)⟫) +
    (∑ i : Fin 2, ⟪X.energy.ζ (i, f), zRow X (i, f)⟫) / 2
  simp only [Fin.sum_univ_two]
  linarith only [hU', hZ']

theorem residual_loss (h : Valid X A) (hb : Bounds X c B D τ)
    (hc : 0 ≤ c) (hB : 0 ≤ B) (hD : 1 ≤ D) (hτ : 0 ≤ τ) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hm : ∀ Y, ‖meanError X Y‖ ≤ 256 * (X.g.side : ℝ) ^ 2 * X.u ^ 2 +
      C / X.g.side * meanLong X Y)
    (hz : ∀ r : RowOf G', X.Near (6 * X.M) (X.base (rowSite r)) →
      ‖X.energy.ζ r‖ ≤ K * X.u)
    {N : ℝ} (hcard : (X.coarse.card : ℝ) ≤ N * (X.M : ℝ) ^ 2 * X.m.card) :
    -(K * B * C / X.g.side * X.u * ∑ e ∈ X.longs, ‖X.T.diff X.q e‖) -
      (K * N * ((16 * D ^ 2 + 8 * D ^ 3) + 512 * B * (X.g.side : ℝ) ^ 2)) *
        (X.M : ℝ) ^ 2 * (X.u * τ + X.u ^ 3) * X.m.card ≤
      ∑ f ∈ X.coarse, (X.energy.U f + X.energy.Z f) := by
  have hu := h.upos
  have hside := side_pos h
  have hsum := Finset.sum_le_sum fun f hf => residual_at h hb hc hD hτ hC hK hm hz f hf
  have hmean := sum_meanLongAt h hb hc hB
  simp only [mul_add, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul] at hsum
  have hmean' := mul_le_mul_of_nonneg_left hmean
    (show 0 ≤ K * X.u * (C / X.g.side) by positivity)
  have hcard' := mul_le_mul_of_nonneg_right hcard
    (show 0 ≤ K * X.u * ((16 * D ^ 2 + 8 * D ^ 3) * τ +
      512 * B * (X.g.side : ℝ) ^ 2 * X.u ^ 2) by positivity)
  have hN : 0 ≤ N * (X.M : ℝ) ^ 2 * X.m.card :=
    (Nat.cast_nonneg _).trans hcard
  have herror := mul_le_mul_of_nonneg_left
    (show (16 * D ^ 2 + 8 * D ^ 3) * τ + 512 * B * (X.g.side : ℝ) ^ 2 * X.u ^ 2 ≤
      ((16 * D ^ 2 + 8 * D ^ 3) + 512 * B * (X.g.side : ℝ) ^ 2) * (τ + X.u ^ 2) by
      nlinarith only [show 0 ≤ (16 * D ^ 2 + 8 * D ^ 3) * X.u ^ 2 by positivity,
        show 0 ≤ 512 * B * (X.g.side : ℝ) ^ 2 * τ by positivity])
    (show 0 ≤ K * X.u * (N * (X.M : ℝ) ^ 2 * X.m.card) by positivity)
  rw [Finset.sum_add_distrib]
  simp only [div_eq_mul_inv] at hsum hmean' ⊢
  nlinarith only [hsum, hmean', hcard', herror]

end SigmaModel.ObsEnergyLower
