module

public import SigmaModel.Proofs.Count.TransferCover.RowInputs

/-! Differences of the component rows at common parameters (L7071). -/

public section

open scoped ENNReal

namespace SigmaModel.CountTransferCover

variable {n : ℕ} {R S : Restoration ℂ n} {σ : ℕ → ℕ → ℝ} {A t : ℝ}

theorem RowPairInputs.raw_slope (h : RowPairInputs R S σ t)
    (hR : RowInputs R σ A) (hS : RowInputs S σ A) (ht : 0 ≤ t)
    (μ : Fin 2) (Y : Lattice) :
    (Summable fun k : PlaneKey =>
      ‖R.testSlope μ Y (R.raw Y k.1 k.2) - S.testSlope μ Y (S.raw Y k.1 k.2)‖) ∧
    (∑' k : PlaneKey,
      ‖R.testSlope μ Y (R.raw Y k.1 k.2) - S.testSlope μ Y (S.raw Y k.1 k.2)‖) ≤
        A * t := by
  have hrot (P E) (D : Fin 1 → Lattice → Skew n) :
      ContDiffAt ℝ 2 (fun z => (R.raw - S.raw) Y P E
        (rotateSpins D z (fun _ => tilt R.frame 0))) 0 := by
    have h1 := (hR.rawLocal.smooth Y P E (fun _ => tilt R.frame 0) (by
      intro e he
      simpa [Periods.diff] using (show 0 < 4 * R.u from mul_pos (by norm_num) hR.scale)) 1 D).of_le
      (show (2 : WithTop ℕ∞) ≤ 8 by norm_num)
    have h2 := (hS.rawLocal.smooth Y P E (fun _ => tilt R.frame 0) (by
      intro e he
      simpa [Periods.diff] using (show 0 < 4 * S.u from mul_pos (by norm_num) hS.scale)) 1 D).of_le
      (show (2 : WithTop ℕ∞) ≤ 8 by norm_num)
    exact h1.sub h2
  obtain ⟨hs, hb⟩ := raw_affine_sum_le R.frame (R.raw - S.raw) Y μ
    (by norm_num) hR.scale (by norm_num) ht hrot h.raw
  have he (k : PlaneKey) :
      iteratedDeriv 2 (fun τ : ℝ => (R.raw - S.raw) Y k.1 k.2
        (fun x => tilt R.frame (τ * (x μ - Y μ : ℤ)))) 0 =
      R.testSlope μ Y (R.raw Y k.1 k.2) - S.testSlope μ Y (S.raw Y k.1 k.2) := by
    have h1 := affine_line_smooth R R.raw hR.rawLocal hR.scale μ Y k
    have h2 := affine_line_smooth S S.raw hS.rawLocal hS.scale μ Y k
    simp only [← h.frame_eq] at h2
    unfold Restoration.testSlope
    simp only [← h.frame_eq]
    exact iteratedDeriv_sub h1 h2
  simp only [he] at hs hb
  exact ⟨hs, hb.trans (by rw [div_eq_mul_inv, mul_comm]; exact
    mul_le_mul_of_nonneg_right hR.invScale ht)⟩

theorem RowPairInputs.poly_budget (h : RowPairInputs R S σ t)
    (hR : RowInputs R σ A) (hS : RowInputs S σ A) (hA : 1 ≤ A) (ht : 0 ≤ t)
    (Y : Lattice) (V : Config Lattice n) :
    (Summable fun k : PlaneKey =>
      ‖R.polyRaw R.strength Y k.1 k.2 V - S.polyRaw S.strength Y k.1 k.2 V‖) ∧
    (∑' k : PlaneKey,
      ‖R.polyRaw R.strength Y k.1 k.2 V - S.polyRaw S.strength Y k.1 k.2 V‖) ≤
        (10 * A ^ 3 + 10 * A) * t := by
  have hA0 : 0 < A := by linarith
  obtain ⟨hs, hb⟩ := polyRaw_sub_sum_le R S h.sym hR.coef hS.coef h.coef
    R.strength S.strength Y V
  have hpre (p : ℕ × ℕ) (hp : p ∈ polyOrders) :
      ‖R.strength ^ ((p.2 : ℤ) - p.1) - S.strength ^ ((p.2 : ℤ) - p.1)‖ ≤ A ^ 2 * t := by
    have hh := (polyOrders_strength_bound p hp R.strength S.strength A⁻¹ A
      (inv_pos.mpr hA0) hR.strengthLower hS.strengthLower hR.strength hS.strength).2.2
    rw [inv_pow, inv_inv, max_eq_right (one_le_pow₀ hA)] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left h.strength (by positivity))
  refine ⟨hs, hb.trans ?_⟩
  calc
    _ ≤ ∑ _ ∈ polyOrders, (A ^ 2 * t * (2 * A) + A * (2 * t)) :=
      Finset.sum_le_sum fun p hp => add_le_add
        (mul_le_mul_of_nonneg_right (hpre p hp) (by positivity))
        (mul_le_mul_of_nonneg_right (hS.prefactor hA p hp) (by positivity))
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, show polyOrders.card = 5 by decide]
      push_cast
      ring

theorem RowPairInputs.rows (h : RowPairInputs R S σ t)
    (hR : RowInputs R σ A) (hS : RowInputs S σ A) (hA : 1 ≤ A) (ht : 0 ≤ t) :
    RestorationRowDifferences R S (100 * A ^ 4 * t) := by
  have hA0 : 0 ≤ A := by linarith
  have hb : ∀ c : ℝ, c ≤ 100 * A ^ 4 → c * t ≤ 100 * A ^ 4 * t :=
    fun c hc => mul_le_mul_of_nonneg_right hc ht
  have h1 : 1 ≤ 100 * A ^ 4 := by nlinarith [one_le_pow₀ hA (n := 4)]
  have h2 : 32 * A ≤ 100 * A ^ 4 := by
    nlinarith [pow_le_pow_right₀ hA (show 1 ≤ 4 by decide)]
  have h3 : 10 * A ^ 3 + 10 * A ≤ 100 * A ^ 4 := by
    nlinarith [pow_le_pow_right₀ hA (show 1 ≤ 4 by decide),
      pow_le_pow_right₀ hA (show 3 ≤ 4 by decide)]
  have hf := fun e => (hR.root e).1
  have hfb := fun e => (hR.root e).2
  have hg := fun e => (hS.root e).1
  have hgb := fun e => (hS.root e).2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Y
    obtain ⟨hs, hsum⟩ := raw_aligned_sum_le R.frame (R.raw - S.raw) Y hR.scale
      (by norm_num) ht h.raw
    change (Summable fun k : PlaneKey => ‖R.testValue (R.raw Y k.1 k.2) -
      S.testValue (S.raw Y k.1 k.2)‖) ∧ _
    simp only [Restoration.testValue, ← h.frame_eq]
    exact ⟨hs, hsum.trans (by simpa only [one_mul] using hb 1 h1)⟩
  · intro μ Y
    obtain ⟨hs, hsum⟩ := h.raw_slope hR hS ht μ Y
    exact ⟨hs, hsum.trans (hb A (by linarith))⟩
  · intro Y V
    obtain ⟨hs, hsum⟩ := energyRaw_diff_sum_le R S h.sym h.c₀ Y V A t hA0 ht
      hf hfb hg hgb h.root
    exact ⟨hs, hsum.trans (hb _ (by linarith))⟩
  · intro μ Y
    have hF := affine_line_smooth R R.energyRaw hR.energyLocal hR.scale μ Y
    have hG := affine_line_smooth S S.energyRaw hS.energyLocal hS.scale μ Y
    simp only [← h.frame_eq] at hG
    obtain ⟨hs, hsum⟩ := energyRaw_affine_diff_sum_le R S h.sym h.c₀ Y μ R.frame
      A t hA0 ht hf hfb hg hgb h.root hF hG
    simp only [Restoration.testSlope, ← h.frame_eq]
    exact ⟨hs, hsum.trans (hb _ h2)⟩
  · intro Y V
    obtain ⟨hs, hsum⟩ := kineticMask_diff_sum_le R S h.sym h.scale h.size h.c₀
      h.dStar h.rStar Y V A t hA0 ht hf hfb hg hgb h.root
    exact ⟨hs, hsum.trans (hb _ (by linarith))⟩
  · intro Y V
    obtain ⟨hs, hsum⟩ := h.poly_budget hR hS hA ht Y V
    exact ⟨hs, hsum.trans (hb _ h3)⟩
  · have he : R.strength - S.strength = R.shift - S.shift := by
      unfold Restoration.strength
      rw [h.oldStrength]
      ring
    exact (he ▸ h.strength).trans (by simpa only [one_mul] using hb 1 h1)

end SigmaModel.CountTransferCover


