module

public import SigmaModel.Proofs.Obs.EnergyLower.StepBounds
public import SigmaModel.Proofs.Obs.EnergyLower.Geometry
public import SigmaModel.Proofs.Obs.EnergyLower.FiniteBounds
public import SigmaModel.Proofs.Obs.EnergyLower.MaskGeometry

/-! Clipped and masked output fields and their shifts for EnergyLower (L1262–L1265). -/

public section

namespace SigmaModel.ObsEnergyLower

open Classical EnergyLowerAt ObsEnergy

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G'] [Fintype G] [Fintype G']
    {n : ℕ} {X : Data G G' n} {A : ℕ → ℝ}

omit [Fintype G] [Fintype G'] in
theorem output_mask_binary (f : EdgeOf G') : X.energy.mask' f = 0 ∨ X.energy.mask' f = 1 := by
  cases h : X.clip
  · simp [Data.energy, energyData, h]
  · simpa [Data.energy, energyData, h] using mask_binary X.T' X.V X.u' X.R f

omit [Fintype G] in
theorem zeta_zero_le (h : Valid X A) (f : EdgeOf G') {b : ℝ}
    (hb : ‖X.T'.diff X.V f‖ ≤ b) : ‖X.energy.ζ (0, f)‖ ≤ b := by
  have hc := Real.sqrt_le_one.mpr h.cle
  have hu : 0 < X.u' := h.upos.trans_le h.ule
  simp only [EnergyData.ζ, ite_true, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  change √X.c₀ * ‖if X.energy.Long f then
    (X.u' / ‖X.T'.diff X.V f‖) • X.T'.diff X.V f else X.T'.diff X.V f‖ ≤ b
  split_ifs with hl
  · have hlong : X.u' < ‖X.T'.diff X.V f‖ := hl.2
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ X.u' / _),
      div_mul_cancel₀ _ (ne_of_gt (hu.trans hlong))]
    exact (mul_le_of_le_one_left hu.le hc).trans (hlong.le.trans hb)
  · exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans hb

omit [Fintype G] in
theorem zeta_zero_clipped (h : Valid X A) (f : EdgeOf G') (hc : X.clip = true) :
    ‖X.energy.ζ (0, f)‖ ≤ X.u' := by
  by_cases hl : X.energy.Long f
  · have hu : 0 < X.u' := h.upos.trans_le h.ule
    have ht : X.u' < ‖X.T'.diff X.V f‖ := hl.2
    simp only [EnergyData.ζ, ite_true, hl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    change √X.c₀ * (|X.u' / ‖X.T'.diff X.V f‖| * ‖X.T'.diff X.V f‖) ≤ _
    rw [abs_of_nonneg (by positivity : 0 ≤ X.u' / _),
      div_mul_cancel₀ _ (ne_of_gt (hu.trans ht))]
    exact mul_le_of_le_one_left hu.le (Real.sqrt_le_one.mpr h.cle)
  · apply zeta_zero_le h
    exact le_of_not_gt fun ht => hl ⟨hc, ht⟩

omit [Fintype G] in
theorem zeta_one_eq (f : EdgeOf G') :
    X.energy.ζ (1, f) =
      X.energy.mask' f • ∑ j, X.cut.root' f j • X.T'.diff X.V j := by
  simp [EnergyData.ζ, EnergyData.X', Data.energy, energyData]

omit [Fintype G] in
theorem global_zeta (h : Valid X A) {c B D τ : ℝ} (hb : Bounds X c B D τ)
    (hD : 1 ≤ D) (r : RowOf G') : ‖X.energy.ζ r‖ ≤ 2 * D := by
  rcases r with ⟨i, f⟩
  fin_cases i
  · exact (zeta_zero_le h f (chord_le_two X.T' X.V f)).trans (by linarith)
  · change ‖X.energy.ζ (1, f)‖ ≤ _
    rw [zeta_one_eq]
    rcases output_mask_binary (X := X) f with hm | hm
    · simp [hm, show 0 ≤ D by linarith]
    · rw [hm, one_smul]
      exact (supported_action_bound hb.approxRoot'.cutRow (by norm_num) f
        (fun j _ => chord_le_two X.T' X.V j)).trans (by ring_nf; rfl)

omit [Fintype G] in
theorem local_zeta (h : Valid X A) {c B D τ : ℝ} (hb : Bounds X c B D τ)
    (hc : 0 ≤ c) (hrate : 2 / X.R ≤ c) (hB : 1 ≤ B)
    (r : RowOf G') (hn : X.Near (6 * X.M) (X.base (rowSite r))) :
    ‖X.energy.ζ r‖ ≤ (8 * B * Real.exp (2 / X.R)) * X.u := by
  have hu : 0 < X.u' := h.upos.trans_le h.ule
  have hR := h.Rpos
  have hu₀ := h.upos
  have hB₀ : 0 ≤ B := by linarith
  have he : 1 ≤ Real.exp (2 / X.R) := Real.one_le_exp (by positivity)
  have hsmall : 4 * B * X.u' ≤ (8 * B * Real.exp (2 / X.R)) * X.u := by
    calc
      _ ≤ 4 * B * (2 * X.u) := mul_le_mul_of_nonneg_left h.u'le (by positivity)
      _ = 8 * B * X.u := by ring
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right he (show 0 ≤ 8 * B * X.u by positivity)
        nlinarith only [hh]
  rcases r with ⟨i, f⟩
  have hnear : X.Near (6 * X.M) (X.base f.1) := hn
  fin_cases i
  · cases hclip : X.clip
    · have hd := h.marking.output f (near_mono (by linarith [M_pos h] : 6 * (X.M : ℝ) ≤
          14 * X.M) hnear)
      rw [hclip] at hd
      refine (zeta_zero_le h f hd).trans ?_
      have hh := mul_le_mul_of_nonneg_right hB (show 0 ≤ 4 * X.u' by positivity)
      nlinarith only [hh, hsmall]
    · exact (zeta_zero_clipped h f hclip).trans (by
        have hh := mul_le_mul_of_nonneg_right hB hu.le
        linarith [hsmall])
  · change ‖X.energy.ζ (1, f)‖ ≤ _
    rw [zeta_one_eq]
    cases hclip : X.clip
    · have hm : X.energy.mask' f = 1 := by simp [Data.energy, energyData, hclip]
      rw [hm, one_smul]
      have hrow := rowAbs_of_weighted hb.root'.kept hc
        (fun e j => dist_nonneg X.T' e.1 j.1)
      refine (supported_action_bound hrow (show 0 ≤ 4 * X.u' by positivity) f
        (fun j hj => ?_)).trans (by nlinarith only [hsmall])
      have hd : X.T.dist (X.base j.1) (X.base f.1) ≤ X.M := by
        refine (base_dist_le h j.1 f.1).trans ?_
        rw [dist_symm X.T' j.1 f.1]
        exact (mul_le_mul_of_nonneg_left (hb.root'.range f j hj)
          (side_pos h).le).trans (by
            rw [mul_div_cancel₀ _ (side_pos h).ne']
            exact cut_le X.M)
      have hn' := near_transfer hnear hd (show 6 * (X.M : ℝ) + X.M ≤ 14 * X.M by
        linarith [M_pos h])
      have hch := h.marking.output j hn'
      simpa [hclip] using hch
    · rcases output_mask_binary (X := X) f with hm | hm
      · rw [hm, zero_smul, norm_zero]
        positivity
      · rw [hm, one_smul]
        have hm' : X.T'.mask X.R X.u' X.V f = 1 := by
          simpa [Data.energy, energyData, hclip] using hm
        refine (weighted_action_bound hb.root'.kept
          (show 0 ≤ Real.exp (2 / X.R) * X.u' by positivity) f
          (fun j _ => mask_chord_growth X.T' X.V h.Rpos hu.le hrate f hm' j)).trans ?_
        have hh := mul_le_mul_of_nonneg_left h.u'le
          (show 0 ≤ B * Real.exp (2 / X.R) by positivity)
        nlinarith only [hh, show 0 ≤ B * Real.exp (2 / X.R) * X.u by positivity]

end SigmaModel.ObsEnergyLower


