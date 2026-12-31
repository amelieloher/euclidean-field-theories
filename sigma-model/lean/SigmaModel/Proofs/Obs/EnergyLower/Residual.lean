module

public import SigmaModel.Proofs.Obs.EnergyLower.Mean
public import SigmaModel.Proofs.Obs.EnergyLower.Shifts

/-! Residuals of the adjoint and isometry identities in EnergyLower (L1265, L1291–L1292). -/

@[expose] public section

namespace SigmaModel.ObsEnergyLower

open Classical EnergyLowerAt ObsEnergy
open scoped RealInnerProductSpace

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G'] [Fintype G] [Fintype G']
    {n : ℕ} {X : Data G G' n} {A : ℕ → ℝ} {c B D τ C : ℝ}

noncomputable def meanLongAt (X : Data G G' n) (r : RowOf G') : ℝ :=
  ∑ Y ∈ X.means, |X.cut.isoM (Sum.inr Y) r| * meanLong X Y

noncomputable def uRow (X : Data G G' n) (r : RowOf G') : Amb n :=
  (∑ ρ, X.cut.isoM (Sum.inl ρ) r • X.energy.X ρ) +
    (∑ Y, X.cut.isoM (Sum.inr Y) r • X.energy.obs Y) - X.energy.X' r

noncomputable def zRow (X : Data G G' n) (r : RowOf G') : Amb n :=
  X.energy.ζ r - (∑ ρ, X.cut.isoM ρ r • X.energy.zw ρ) -
    (∑ h, X.cut.isoN h r • X.energy.Nζ h)

theorem zRow_bound (h : Valid X A) (hb : Bounds X c B D τ)
    (hD : 1 ≤ D) (hτ : 0 ≤ τ) (r : RowOf G') : ‖zRow X r‖ ≤ 8 * D ^ 3 * τ := by
  have hz := cut_isometry_error hb.approxM hb.approxN (show 0 ≤ D by linarith) hτ
    (show 0 ≤ 2 * D by linarith) hb.exact.isometry X.energy.ζ (global_zeta h hb hD) r
  have he : zRow X r = X.energy.ζ r -
      act (kerT X.cut.isoM) (act X.cut.isoM X.energy.ζ) r -
      act (kerT X.cut.isoN) (act X.cut.isoN X.energy.ζ) r := by
    simp [zRow, act, kerT, tsum_fintype, EnergyData.zw, EnergyData.Nζ, Data.energy, energyData]
  rw [he]
  exact hz.trans (by ring_nf; rfl)

omit [Fintype G] in
theorem correction_bound (h : Valid X A) (hb : Bounds X c B D τ)
    (hc : 0 ≤ c) (_hC : 0 ≤ C)
    (hm : ∀ Y, ‖meanError X Y‖ ≤ 256 * (X.g.side : ℝ) ^ 2 * X.u ^ 2 +
      C / X.g.side * meanLong X Y)
    (r : RowOf G') (hr : X.Near (5 * X.M) (X.base (rowSite r))) :
    ‖act (fun r Y => X.cut.isoM (Sum.inr Y) r) (meanError X) r‖ ≤
      256 * B * (X.g.side : ℝ) ^ 2 * X.u ^ 2 + C / X.g.side * meanLongAt X r := by
  have hsupport (Y : G') (hY : X.cut.isoM (Sum.inr Y) r ≠ 0) : Y ∈ X.means := by
    simp only [Data.means, Finset.mem_filter, Finset.mem_univ, true_and]
    exact near_transfer hr (coarse_range h hb Y r hY) (by linarith [M_pos h])
  have hcol := rowAbs_of_col_weighted hb.M₂.kept hc (fun _ _ => dist_nonneg X.T' _ _)
  have hcol' : (∑ Y ∈ X.means, |X.cut.isoM (Sum.inr Y) r|) ≤ B := by
    simpa only [Real.norm_eq_abs, kerT] using
      ((hcol r).1.sum_le_tsum X.means (fun _ _ => norm_nonneg _)).trans (hcol r).2
  unfold act
  rw [tsum_fintype, ← Finset.sum_subset (Finset.subset_univ X.means)]
  swap
  · intro Y _ hY
    change X.cut.isoM (Sum.inr Y) r • meanError X Y = 0
    rw [show X.cut.isoM (Sum.inr Y) r = 0 from by
      by_contra! hz; exact hY (hsupport Y hz), zero_smul]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ Y ∈ X.means, |X.cut.isoM (Sum.inr Y) r| *
        (256 * (X.g.side : ℝ) ^ 2 * X.u ^ 2 + C / X.g.side * meanLong X Y) := by
      apply Finset.sum_le_sum
      intro Y _
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hm Y) (abs_nonneg _)
    _ = (∑ Y ∈ X.means, |X.cut.isoM (Sum.inr Y) r|) *
        (256 * (X.g.side : ℝ) ^ 2 * X.u ^ 2) + C / X.g.side * meanLongAt X r := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, meanLongAt,
        Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro Y _
      ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right hcol' (by positivity :
        0 ≤ 256 * (X.g.side : ℝ) ^ 2 * X.u ^ 2)
      linarith only [hh]

theorem uRow_bound (h : Valid X A) (hb : Bounds X c B D τ)
    (hc : 0 ≤ c) (hD : 1 ≤ D) (hτ : 0 ≤ τ) (hC : 0 ≤ C)
    (hm : ∀ Y, ‖meanError X Y‖ ≤ 256 * (X.g.side : ℝ) ^ 2 * X.u ^ 2 +
      C / X.g.side * meanLong X Y)
    (r : RowOf G') (hr : X.Near (5 * X.M) (X.base (rowSite r))) :
    ‖uRow X r‖ ≤
      8 * D ^ 2 * τ + 256 * B * (X.g.side : ℝ) ^ 2 * X.u ^ 2 +
        C / X.g.side * meanLongAt X r := by
  have he : act X.full.avg (fun x => (X.q x : Amb n)) =
      EnergyLowerAt.blockMean X.T X.T' X.g X.q := by
    rw [hb.avg_eq]
    exact funext (blockMean_act X.T X.T' h.grid.lawful h.coarse _)
  have ha := cut_adjoint_error X.T X.T' X.full X.cut X.c₀ X.q X.V X.mh
    hD hτ h.cle hb.exact hb.approxRoot hb.approxRoot' hb.approxM₁ hb.approxM₂ hb.avg
    (by rw [he]; exact mean_bound h) (fun Y => (direction_norm h Y).le) r
  rw [he] at ha
  let z := act (fun r Y => X.cut.isoM (.inr Y) r) (meanError X) r
  have hz := correction_bound h hb hc hC hm r hr
  have ha' : ‖uRow X r - z‖ ≤ 8 * D ^ 2 * τ := by
    convert ha using 2
    unfold uRow z meanError
    simp only [act, fullRows, tsum_fintype, Data.energy, energyData, EnergyData.X,
      EnergyData.X']
  calc
    ‖uRow X r‖ = ‖(uRow X r - z) + z‖ := by rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (by linarith only [ha', hz])

end SigmaModel.ObsEnergyLower
