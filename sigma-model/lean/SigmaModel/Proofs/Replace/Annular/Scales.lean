module

public import SigmaModel.Proofs.Tools.Chain.Scales
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Scalar scale estimates for P2:L1425–1443. -/

public section

namespace SigmaModel.Replace

open Filter

/-- Exponential tails at radius at least eight inverse noise scales. -/
theorem exp_tail_threshold (η : ℝ) (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ ∀ u l : ℝ, 0 < u → u ≤ t → 8/u ≤ l →
      l^2 * Real.exp (-η*l) ≤ 1 := by
  have H := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 η hη).eventually
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
  obtain ⟨b, hb⟩ := eventually_atTop.mp H
  refine ⟨8/(max 1 b), by positivity, ?_⟩
  intro u l hu hut hl
  have hb' : 0 < max 1 b := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h : b ≤ l := by
    refine (le_max_right (1:ℝ) b).trans (le_trans ?_ hl)
    rw [le_div_iff₀ hu]
    have hh := (le_div_iff₀ hb').mp hut
    nlinarith
  simpa only [Real.rpow_two, neg_mul] using (hb l h).le

/-- Small powers absorb fixed polynomial powers of the logarithm at zero. -/
theorem log_poly_small (A : ℝ) (hA : 0 < A) (D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ s : ℝ, 0 < δ → δ ≤ δ₀ → 0 ≤ s →
      s ≤ A*(1+|Real.log δ|)^D → δ^(1/4:ℝ)*(1+s)^4 ≤ ε := by
  let C := ((1+A)*(2:ℝ)^D)^4
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨b, hb⟩ := eventually_atTop.mp
    (Tools.eventually_log_rpow_le (4*(D:ℝ)) (a := 1/4) (ε := ε/C)
      (by norm_num) (by positivity))
  let B := max (Real.exp 1) b
  have hB : 0 < B := (Real.exp_pos _).trans_le (le_max_left _ _)
  refine ⟨B⁻¹, inv_pos.mpr hB, ?_⟩
  intro δ s hδ hδ₀ hs hs'
  have hBδ : B ≤ δ⁻¹ := (le_inv_comm₀ hδ hB).mp hδ₀
  have hlog : 1 ≤ Real.log δ⁻¹ := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    exact (le_max_left _ _).trans hBδ
  have heq : |Real.log δ| = Real.log δ⁻¹ := by
    rw [Real.log_inv] at hlog ⊢
    exact abs_of_nonpos (by linarith)
  have hpow : 1 ≤ (1+|Real.log δ|)^D := one_le_pow₀ (by linarith [abs_nonneg (Real.log δ)])
  have hbound : 1+s ≤ (1+A)*((2:ℝ)*Real.log δ⁻¹)^D := calc
    _ ≤ (1+A)*(1+|Real.log δ|)^D := by nlinarith
    _ ≤ _ := by rw [heq]; gcongr; linarith
  have h4 : (1+s)^4 ≤ C*(Real.log δ⁻¹)^(4*D) := by
    calc
      _ ≤ ((1+A)*(2*Real.log δ⁻¹)^D)^4 := by gcongr
      _ = _ := by simp only [C, mul_pow, ← pow_mul]; ring
  have hh := hb δ⁻¹ ((le_max_right _ _).trans hBδ)
  rw [show (4*(D:ℝ)) = ((4*D:ℕ):ℝ) by push_cast; ring, Real.rpow_natCast,
    Real.inv_rpow hδ.le] at hh
  calc
    _ ≤ δ^(1/4:ℝ)*(C*(Real.log δ⁻¹)^(4*D)) := by gcongr
    _ ≤ δ^(1/4:ℝ)*(C*(ε/C*(δ^(1/4:ℝ))⁻¹)) := by gcongr
    _ = _ := by field_simp [ne_of_gt hC, Real.rpow_pos_of_pos hδ _ |>.ne']

end SigmaModel.Replace
