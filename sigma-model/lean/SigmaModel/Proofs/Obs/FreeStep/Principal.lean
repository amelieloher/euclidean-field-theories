module

public import SigmaModel.Proofs.Obs.FreeStep.Grid
public import SigmaModel.Proofs.Obs.FreeStep.Taylor

/-! The scaled principal denominator in `FreeStep` (L839–L847, L6690–L6695). -/

public section

namespace SigmaModel.FreeStep

/-- The scaled fine precision at the indicated alias. -/
@[expose] noncomputable def denominator (g : StepGrid) (κ : Lattice → ℝ)
    (a : Lattice) (p : Fin 2 → ℂ) : ℂ :=
  (g.side : ℂ) ^ 2 * waveSymbol κ (Bg.aliasMomentum g.mat p a)

theorem principal_norm (g : StepGrid) (hg : g.IsLawful) (p : Fin 2 → ℂ) :
    ‖Bg.aliasMomentum g.mat p 0‖ ≤ 2 * ‖p‖ / (g.side : ℝ) := by
  have hs : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  have hc : ‖(g.side : ℂ) ^ 2‖ = (g.side : ℝ) ^ 2 := by simp
  have hr : ‖(g.re : ℂ)‖ ≤ g.side := by simpa using (ObsGrid.coeff_le hg).1
  have hi : ‖(g.im : ℂ)‖ ≤ g.side := by simpa using (ObsGrid.coeff_le hg).2
  have he : (2 * ‖p‖ / (g.side : ℝ)) * (g.side : ℝ) ^ 2 =
      2 * (g.side : ℝ) * ‖p‖ := by field_simp
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [alias_eq hg]
  fin_cases i
  · change ‖((g.re : ℂ) * (p 0 + (2 * Real.pi : ℝ) * ((0 : Lattice) 0 : ℂ)) -
      (g.im : ℂ) * (p 1 + (2 * Real.pi : ℝ) * ((0 : Lattice) 1 : ℂ))) /
        (g.side : ℂ) ^ 2‖ ≤ _
    simp only [Pi.zero_apply, Int.cast_zero, mul_zero, add_zero, norm_div, hc]
    rw [div_le_iff₀ (sq_pos_of_pos hs), he]
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul]
    linarith only [mul_le_mul hr (norm_le_pi_norm p 0) (norm_nonneg _) hs.le,
      mul_le_mul hi (norm_le_pi_norm p 1) (norm_nonneg _) hs.le]
  · change ‖((g.im : ℂ) * (p 0 + (2 * Real.pi : ℝ) * ((0 : Lattice) 0 : ℂ)) +
      (g.re : ℂ) * (p 1 + (2 * Real.pi : ℝ) * ((0 : Lattice) 1 : ℂ))) /
        (g.side : ℂ) ^ 2‖ ≤ _
    simp only [Pi.zero_apply, Int.cast_zero, mul_zero, add_zero, norm_div, hc]
    rw [div_le_iff₀ (sq_pos_of_pos hs), he]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul]
    linarith only [mul_le_mul hi (norm_le_pi_norm p 0) (norm_nonneg _) hs.le,
      mul_le_mul hr (norm_le_pi_norm p 1) (norm_nonneg _) hs.le]

theorem principal_square {g : StepGrid} (hg : g.IsLawful) (p : Fin 2 → ℂ) :
    (g.side : ℂ) ^ 2 * momentumSquare (Bg.aliasMomentum g.mat p 0) = momentumSquare p := by
  have hs : (g.side : ℂ) ≠ 0 := by exact_mod_cast hg.side_pos.ne'
  have he : (g.re : ℂ) ^ 2 + (g.im : ℂ) ^ 2 = (g.side : ℂ) ^ 2 := by
    exact_mod_cast hg.norm_sq
  simp [alias_eq hg, momentumSquare]
  field_simp [hs]
  linear_combination (p 0 ^ 2 + p 1 ^ 2) * he

theorem square_norm_bound (p : Fin 2 → ℂ) : ‖momentumSquare p‖ ≤ 2 * ‖p‖ ^ 2 := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_pow, Fin.sum_univ_two]
  have h (i : Fin 2) := pow_le_pow_left₀ (norm_nonneg (p i)) (norm_le_pi_norm p i) 2
  linarith only [h 0, h 1]

theorem principal_approximation (F : FormClass) :
    ∃ N : ℕ, ∀ (g : StepGrid), g.IsLawful → N ≤ g.side → ∀ κ, IsForm F κ →
      ∀ p, ‖p‖ ≤ 5 →
        ‖denominator g κ 0 p - momentumSquare p‖ ≤ ‖p‖ ^ 4 / 625 ∧
        ‖denominator g κ 0 p‖ ≤ 51 := by
  let B := 24 / (F.rate / 4) ^ 4 * max F.upper 0
  have hr := F.rate_pos
  have hB : 0 ≤ B := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (max (40 / F.rate) (10000 * B))
  refine ⟨N, ?_⟩
  intro g hg hℓ κ hκ p hp
  have hℓ' : (N : ℝ) ≤ g.side := by exact_mod_cast hℓ
  have hL := hN.le.trans hℓ'
  have hs : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  have hc : (1 : ℝ) ≤ g.side := by exact_mod_cast hg.side_pos
  have hU : 0 ≤ F.upper := by simpa using hκ.decay ∅
  have hD : 10000 * B ≤ (g.side : ℝ) ^ 2 := by
    refine ((le_max_right (40 / F.rate) _).trans hL).trans ?_
    nlinarith only [hc, sq_nonneg ((g.side : ℝ) - 1)]
  have hk := principal_norm g hg p
  have hk' : ‖Bg.aliasMomentum g.mat p 0‖ ≤ F.rate / 4 := by
    have h := (div_le_iff₀ hr).mp ((le_max_left (40 / F.rate) _).trans hL)
    refine hk.trans ((div_le_iff₀ hs).mpr ?_)
    linarith only [h, hp]
  have hR := waveSymbol_quartic hκ hk'
  have he : ‖denominator g κ 0 p - momentumSquare p‖ ≤ ‖p‖ ^ 4 / 625 := by
    unfold denominator
    rw [← principal_square hg p, ← mul_sub, norm_mul, norm_pow]
    have hc' : ‖(g.side : ℂ)‖ = (g.side : ℝ) := by simp
    rw [hc']
    calc
      _ ≤ (g.side : ℝ) ^ 2 * (B * (2 * ‖p‖ / (g.side : ℝ)) ^ 4) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        refine hR.trans ?_
        simpa only [B, max_eq_left hU] using
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hk 4) hB
      _ = (16 * B / (g.side : ℝ) ^ 2) * ‖p‖ ^ 4 := by field_simp; ring
      _ ≤ (1 / 625) * ‖p‖ ^ 4 := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg (norm_nonneg _) _)
        rw [div_le_iff₀ (sq_pos_of_pos hs)]
        linarith only [hD]
      _ = _ := by ring
  refine ⟨he, ?_⟩
  have ht : ‖denominator g κ 0 p‖ ≤ ‖p‖ ^ 4 / 625 + 2 * ‖p‖ ^ 2 := by
    have h := norm_add_le (denominator g κ 0 p - momentumSquare p) (momentumSquare p)
    rw [sub_add_cancel] at h
    exact h.trans (add_le_add he (square_norm_bound p))
  refine ht.trans ?_
  have h₄ := pow_le_pow_left₀ (norm_nonneg _) hp 4
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) hp 2
  linarith only [h₄, h₂]

end SigmaModel.FreeStep
