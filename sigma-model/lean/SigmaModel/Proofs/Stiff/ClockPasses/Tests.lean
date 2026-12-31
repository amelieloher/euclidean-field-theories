module

public import SigmaModel.Proofs.Stiff.ClockPasses.Thresholds
public import SigmaModel.Statements.Stiff.ClockParts

/-! The late numerical choices for `ClockPasses`, P2:L1156–1164, L1475. -/

public section

open SigmaModel.Compact

namespace SigmaModel.ClockPasses

/-- Margins after τ is fixed, in the order ν, T, ω and σ. -/
theorem margin_scales {L : ℕ} (hL : 10 ≤ L) {τ c₁ c₂ B₂ B₃ CR : ℝ}
    (hτ : 0 < τ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hB₂ : 0 < B₂) :
    ∃ ν₁ : ℝ, 0 < ν₁ ∧ ∀ ν : ℝ, 0 < ν → ν ≤ ν₁ →
    ∃ T₁ : ℝ, 0 < T₁ ∧ ∀ T : ℝ, 0 < T → T ≤ T₁ →
    ∃ ω₁ : ℝ, 0 < ω₁ ∧ ω₁ < 1 ∧ ∀ ω : ℝ, 0 < ω → ω ≤ ω₁ →
    ∃ σ₁ : ℝ, 0 < σ₁ ∧ ∀ σ : ℝ, 0 < σ → σ ≤ σ₁ →
      ω < min c₁ c₂ / 2 ∧
      B₃ * ω⁻¹^2 * σ^p < T/4 ∧
      B₂ * ((8*T)^(1/p) + σ) < ν/2 ∧
      4*ν + B₂*L*(8*T)^(1/p) < τ/4 ∧
      4*ν + CR*L*(8*T)^(1/p) < τ/4 ∧
      4*σ < τ/8 := by
  refine ⟨τ/64, by positivity, fun ν hν hντ => ?_⟩
  let D := max B₂ CR
  have hD : 0 < D := hB₂.trans_le (le_max_left _ _)
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hLpos : 0 < (L : ℝ) := by linarith
  obtain ⟨x₀, hx₀, hsmall⟩ := exists_mul_rpow_le (D * L)
    (show 0 < 1/p by norm_num [p]) (lt_min (show 0 < ν/8 by positivity)
      (show 0 < τ/16 by positivity))
  refine ⟨x₀/8, by positivity, fun T hT hTT => ?_⟩
  have hDT := hsmall (8*T) (by positivity) (by linarith)
  have hTpow : 0 ≤ (8*T)^(1/p) := Real.rpow_nonneg (by positivity) _
  have hBT : B₂ * (8*T)^(1/p) ≤ ν/8 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hTpow) (hDT.trans (min_le_left _ _))
    exact (le_max_left _ _).trans (le_mul_of_one_le_right hD.le hLR)
  have hBLT (X : ℝ) (hX : X ≤ D) : X * L * (8*T)^(1/p) ≤ τ/16 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hX hLpos.le) hTpow).trans
      (hDT.trans (min_le_right _ _))
  refine ⟨min (1/2) (min c₁ c₂ / 4), lt_min (by norm_num) (by positivity),
    (min_le_left _ _).trans_lt (by norm_num), fun ω hω hω₁ => ?_⟩
  have hrate : ω < min c₁ c₂ / 2 := by
    have hh := hω₁.trans (min_le_right _ _)
    linarith [lt_min hc₁ hc₂]
  obtain ⟨s₀, hs₀, hs⟩ := exists_mul_rpow_le (B₃ * ω⁻¹^2)
    (show 0 < p by norm_num [p]) (show 0 < T/8 by positivity)
  refine ⟨min (τ/64) (min (ν/(8*B₂)) s₀), by positivity, fun σ hσ hσ₁ => ?_⟩
  have hsτ := hσ₁.trans (min_le_left _ _)
  have hsν := (le_div_iff₀ (by positivity : 0 < 8*B₂)).mp
    (hσ₁.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hsT := hs σ hσ.le (hσ₁.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨hrate, by linarith, ?_, ?_, ?_, by linarith⟩
  · rw [mul_add]
    nlinarith only [hBT, hsν, hν]
  · linarith [hBLT B₂ (le_max_left _ _)]
  · linarith [hBLT CR (le_max_right _ _)]

/-- The linear error at the trigger scale fits below all four local margins
and all three penalty thresholds. -/
theorem failure_scale {C τ u ν σ k h : ℝ}
    (hC : 0 < C) (hτ : 0 < τ) (hu : 0 < u) (hν : 0 < ν) (hσ : 0 < σ)
    (hk : 0 < k) (hh : 0 < h) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ →
      C*δ < min τ (min u (min ν σ)) ∧
      C*δ < min (Real.sqrt (2*δ)) (min (Real.sqrt (2*k*δ)) (Real.sqrt (2*h*δ))) := by
  let U := min τ (min u (min ν σ))
  have hU : 0 < U := lt_min hτ (lt_min hu (lt_min hν hσ))
  refine ⟨min (U/(2*C)) (min (1/C^2) (min (k/C^2) (h/C^2))), by positivity,
    fun δ hδ hδ₁ => ?_⟩
  have hδU := (le_div_iff₀ (by positivity : 0 < 2*C)).mp
    (hδ₁.trans (min_le_left _ _))
  have hδK := hδ₁.trans (min_le_right _ _)
  have hscale (s : ℝ) (hs : 0 < s) (hsmall : δ ≤ s/C^2) : C*δ < Real.sqrt (2*s*δ) := by
    apply mul_lt_sqrt_scale hs hδ
    rw [mul_comm]
    exact (le_div_iff₀ (sq_pos_of_pos hC)).mp hsmall
  refine ⟨show C*δ < U by nlinarith only [hδU, hU], lt_min ?_ (lt_min ?_ ?_)⟩
  · simpa only [mul_one] using hscale 1 one_pos (hδK.trans (min_le_left _ _))
  · exact hscale k hk (hδK.trans ((min_le_right _ _).trans (min_le_left _ _)))
  · exact hscale h hh (hδK.trans ((min_le_right _ _).trans (min_le_right _ _)))

end SigmaModel.ClockPasses
