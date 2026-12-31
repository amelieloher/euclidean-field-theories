module

public import SigmaModel.Proofs.Mob.Radial.CalibrationAverage
public import SigmaModel.Proofs.Mob.Radial.Scales
public import SigmaModel.Proofs.Loc.PrefixExtension.Margin

/-! A single calibrating period and depth before all moments, L5263. -/

public section

namespace SigmaModel.MobRadialBounds

open MeasureTheory
open scoped ENNReal NNReal

open Classical in
noncomputable def remainingAt (n L : ℕ) (β : ℝ) (i : ℕ) : ℝ :=
  if h : ∃ x, IsRemaining n β ((L:ℝ)^i) x then Classical.choose h else 0

theorem remainingAt_eq {n L i : ℕ} {β B : ℝ} (hn : 3 ≤ n)
    (h : IsRemaining n β ((L:ℝ)^i) B) : remainingAt n L β i = B := by
  unfold remainingAt
  rw [dite_eq_left ⟨B,h⟩]
  exact isRemaining_unique hn (Classical.choose_spec (show ∃ x, IsRemaining n β ((L:ℝ)^i) x
    from ⟨B,h⟩)) h

/-- The first admissible logarithmic depth fits in the larger gap. -/
theorem calibrating_depth {G x : ℝ} (hG : 0 < G) (hx : 2 ≤ x)
    (i : ℕ) :
    let j := i+⌈G*Real.log x⌉₊
    G*Real.log x ≤ ((j-i:ℕ):ℝ) ∧
      ((j-i:ℕ):ℝ) ≤ (G+(Real.log 2)⁻¹)*Real.log x ∧
      ∀ k, i ≤ k → (G+(Real.log 2)⁻¹)*Real.log x ≤ ((k-i:ℕ):ℝ) → j ≤ k := by
  intro j
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlog₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hlog' := Real.log_le_log (by norm_num : (0:ℝ) < 2) hx
  have hceil := Nat.ceil_lt_add_one (mul_nonneg hG.le hlog)
  have h1 : 1 ≤ (Real.log 2)⁻¹*Real.log x := by
    rw [← div_eq_inv_mul,le_div_iff₀ hlog₂,one_mul]
    exact hlog'
  have hspan : ((j-i:ℕ):ℝ) ≤ (G+(Real.log 2)⁻¹)*Real.log x := by
    dsimp [j]
    rw [Nat.add_sub_cancel_left]
    linarith only [hceil,h1]
  refine ⟨by dsimp [j]; rw [Nat.add_sub_cancel_left]; exact Nat.le_ceil _,hspan,?_⟩
  intro k hik hg
  have hh : j-i ≤ k-i := by exact_mod_cast hspan.trans hg
  have hj : i ≤ j := by dsimp [j]; omega
  omega

/-- A full weak period belongs to the Mob window at any level with the required strength. -/
theorem full_mob_window (n L : ℕ) (hn : 3 ≤ n) (hL : 2 ≤ L)
    (H Pper : ℝ) (hH : 2 ≤ H) (hPper : 0 < Pper) :
    ∃ Bmin : ℝ, 1 < Bmin ∧ ∀ β ≥ H, ∀ i ≤ gridTop n L H β,
      ∀ B, IsRemaining n β ((L:ℝ)^i) B → Bmin ≤ B →
      MobRectWindow L (gridTop n L H β) i (3*L^gridTop n L H β) (3*L^gridTop n L H β)
        B Pper := by
  obtain ⟨Bmin,hBmin,Hfull⟩ := LocFullPeriodMargin.proof n L hn hL H hH 1 le_rfl Pper hPper
  refine ⟨Bmin,hBmin,?_⟩
  intro β hβ i hi B hB hlarge
  let N := gridTop n L H β
  have hN : 1 ≤ L^N := one_le_pow₀ (by omega)
  have h3 : 3 ≤ 3*L^N := by omega
  have hfull : IsFullWeakPeriod n L 1 H β (3*L^N) := by
    refine ⟨h3,le_rfl,?_⟩
    simpa only [one_mul] using (dvd_mul_left (L^N) 3)
  have hpow : L^i ≤ L^N := pow_le_pow_right' (by omega : 1 ≤ L) hi
  change L^i ≤ L^gridTop n L H β at hpow
  exact ⟨hi,h3,h3,by omega,by omega,
    ⟨N,Hfull β hβ i hi B hB hlarge _ _ hfull hfull⟩⟩

theorem mob_window_weaken {L N i t w : ℕ} {B P Q : ℝ}
    (hB : 1 ≤ B) (hPQ : P ≤ Q) (h : MobRectWindow L N i t w B Q) :
    MobRectWindow L N i t w B P := by
  obtain ⟨hi,ht,hw,ht',hw',j,hij,hj,hd₁,hd₂,hq⟩ := h
  exact ⟨hi,ht,hw,ht',hw',j,hij,hj,hd₁,hd₂,
    (Real.rpow_le_rpow_of_exponent_le hB hPQ).trans hq⟩

end SigmaModel.MobRadialBounds
