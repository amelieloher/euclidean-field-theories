module

public import Phi44Eps.Statements.S17.GoodRates
public import Phi44Eps.Statements.S17.LowerJunction
public import Phi44Eps.Statements.S16.Cost
public import Phi44Eps.Proofs.S17.Good.Constants
import Phi44Eps.Proofs.S16.Cost.Growth
import Phi44Eps.Proofs.S16.Cost.InvMobility
import Phi44Eps.Proofs.S16.Slopes.Bijection
import Phi44Eps.Proofs.S16.Slopes.Length

/-!
# Bounds at a good rate

Paper `paper/phi44eps.tex`, lines 7090–7097. If `κ` or `κ/2` is good for `T`, then `ℓ = ℓ_T(κ)` is at least half the length of the good rate, by `ℓ_T(κ/2)^α ≤ 2 ℓ_T(κ)^α` (`good_facts`). The target is
`goodRateBounds_of`. The constant of (e.junc.hyp) comes from `ā_T(s) ≤ C N_{Cs}` (Lemma 16.9) and the growth of the cost between `s` and `Cs ≤ T` (Proposition 16.8). The hypothesis of the target is not used.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Matrix Topology

namespace Phi44Eps.Proofs

namespace GoodRate

variable {M : ObsModel} {J : JunctionConstants} {T κ : ℝ}

/-! ### Lengths -/

section Lengths

variable (hM : M.IsAdmissible) (hT : 4 * M.s₀ ≤ T) (hκ : 0 < κ)

include hM hT hκ

private theorem length_mem : ∃ L : ℝ, M.length (.ofReal T) κ < L ∧ ∀ s, 0 < s → s < L →
    1 ≤ M.invMobAt (.ofReal T) s ∧ ∀ s', 0 < s' → s' ≤ s → M.invMobAt (.ofReal T) s' ≤ M.invMobAt (.ofReal T) s := by
  obtain ⟨h1, -, -, -, h5, h6, -⟩ := lengthBijection M hM (.ofReal T) (ENNReal.ofReal_le_ofReal hT)
  exact ⟨_, (h1.mapsTo hκ).2, fun s hs hsL => ⟨h6 s ⟨hs, hsL⟩, fun s' hs' hss => h5 ⟨hs', hss.trans_lt hsL⟩ ⟨hs, hsL⟩ hss⟩⟩

theorem invMobAt_length : M.invMobAt (.ofReal T) (M.length (.ofReal T) κ) = M.invMob (.ofReal T) κ := by
  obtain ⟨-, -, h3, -⟩ := lengthBijection M hM (.ofReal T) (ENNReal.ofReal_le_ofReal hT)
  rw [ObsModel.invMobAt, h3 κ hκ]

theorem one_le_invMobAt {s : ℝ} (hs : 0 < s) (hsℓ : s ≤ M.length (.ofReal T) κ) : 1 ≤ M.invMobAt (.ofReal T) s := by
  obtain ⟨L, hL, H⟩ := length_mem hM hT hκ
  exact (H s hs (hsℓ.trans_lt hL)).1

theorem invMobAt_mono {s s' : ℝ} (hs' : 0 < s') (hss : s' ≤ s) (hsℓ : s ≤ M.length (.ofReal T) κ) : M.invMobAt (.ofReal T) s' ≤ M.invMobAt (.ofReal T) s := by
  obtain ⟨L, hL, H⟩ := length_mem hM hT hκ
  exact (H s (hs'.trans_le hss) (hsℓ.trans_lt hL)).2 s' hs' hss

/-- `ℓ_T(κ) ≤ ℓ_T(κ/2) ≤ 2 ℓ_T(κ)`. -/
theorem length_half : M.length (.ofReal T) κ ≤ M.length (.ofReal T) (κ / 2) ∧ M.length (.ofReal T) (κ / 2) ≤ 2 * M.length (.ofReal T) κ := by
  have hT' := ENNReal.ofReal_le_ofReal hT
  have hκ2 : 0 < κ / 2 := half_pos hκ
  obtain ⟨h1, -, -, -, -, -, -, -, -, h2, -⟩ := lengthSlopes M hM (.ofReal T) hT' κ hκ
  have h3 := (lengthSlopes M hM (.ofReal T) hT' _ hκ2).1
  refine ⟨((lengthBijection M hM (.ofReal T) hT').2.1 hκ2 hκ (half_lt_self hκ)).le, ?_⟩
  have hα := (alpha_mem hM).1
  refine (Real.rpow_le_rpow_iff h3.le (by positivity) (by linarith : 0 < M.α)).1 (h2.trans ?_)
  rw [Real.mul_rpow zero_le_two h1.le]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg h1.le _)
  calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
    _ ≤ 2 ^ M.α := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

/-- `a_T(κ) κ ℓ^α = 1`. -/
theorem invMob_mul : 0 < M.length (.ofReal T) κ ∧ 1 ≤ M.invMob (.ofReal T) κ ∧ M.invMob (.ofReal T) κ * κ * M.length (.ofReal T) κ ^ M.α = 1 := by
  obtain ⟨h1, -, -, h4, h5, -⟩ := lengthSlopes M hM (.ofReal T) (ENNReal.ofReal_le_ofReal hT) κ hκ
  have h7 : 0 < M.length (.ofReal T) κ ^ M.α := Real.rpow_pos_of_pos h1 _
  refine ⟨h1, h4, ?_⟩
  rw [h5, mul_assoc]
  exact inv_mul_cancel₀ (by positivity)

end Lengths

/-! ### The envelope -/

section Envelope

variable (hM : M.IsAdmissible) (hT : 4 * M.s₀ ≤ T) (hκ : 0 < κ) {δ : ℝ}

include hM hT hκ

private theorem env_bddBelow {s : ℝ} (hsℓ : s ≤ M.length (.ofReal T) κ) : BddBelow (Set.range fun s' : Set.Icc (4 * M.s₀) s => (s / s') ^ δ * M.invMobAt (.ofReal T) s') := by
  refine ⟨0, ?_⟩
  rintro _ ⟨s', rfl⟩
  have h1 : (0 : ℝ) < s' := by linarith [s'.2.1, hM.s₀_pos]
  have h2 := one_le_invMobAt hM hT hκ h1 (s'.2.2.trans hsℓ)
  have h3 : 0 ≤ s / (s' : ℝ) := div_nonneg (h1.le.trans s'.2.2) h1.le
  positivity

theorem one_le_env (hδ : 0 ≤ δ) {s : ℝ} (hs : 4 * M.s₀ ≤ s) (hsℓ : s ≤ M.length (.ofReal T) κ) : 1 ≤ M.slopeEnv δ T s := by
  have hne : Nonempty (Set.Icc (4 * M.s₀) s) := ⟨⟨s, hs, le_rfl⟩⟩
  refine le_ciInf fun s' => ?_
  have h1 : (0 : ℝ) < s' := by linarith [s'.2.1, hM.s₀_pos]
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow ((one_le_div h1).2 s'.2.2) hδ) (one_le_invMobAt hM hT hκ h1 (s'.2.2.trans hsℓ))

/-- (e.junc.env): the slope of the envelope. -/
theorem env_step {s s' : ℝ} (hs' : 4 * M.s₀ ≤ s') (hss : s' ≤ s) (hsℓ : s ≤ M.length (.ofReal T) κ) : M.slopeEnv δ T s ≤ (s / s') ^ δ * M.slopeEnv δ T s' := by
  have h0 := hM.s₀_pos
  have h1 : 0 < s' := by linarith
  have hs0 : 0 < s := by linarith
  have h2 : 0 < (s / s') ^ δ := Real.rpow_pos_of_pos (div_pos (by linarith) h1) _
  have hne : Nonempty (Set.Icc (4 * M.s₀) s') := ⟨⟨s', hs', le_rfl⟩⟩
  rw [← div_le_iff₀' h2]
  refine le_ciInf fun r => ?_
  have h3 : (0 : ℝ) < r := by linarith [r.2.1]
  rw [div_le_iff₀' h2]
  refine (ciInf_le (env_bddBelow hM hT hκ hsℓ) ⟨r, r.2.1, r.2.2.trans hss⟩).trans_eq ?_
  rw [← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity), div_mul_div_cancel₀ h1.ne']

end Envelope

/-! ### Good rates -/

/-- What is used of a rate `κ` such that `κ` or `κ/2` is good for `T`. -/
structure Facts (J : JunctionConstants) (M : ObsModel) (T κ : ℝ) : Prop where
  rate_pos : 0 < κ
  length_ge : 4 * (Real.exp (2 * J.Λ) * M.s₀) ≤ M.length (.ofReal T) κ
  le_length : 4 * M.s₀ ≤ M.length (.ofReal T) κ
  length_le : M.length (.ofReal T) κ ≤ J.slope * T
  length_le_T : M.length (.ofReal T) κ ≤ T
  le_T : 4 * M.s₀ ≤ T
  cost_le : ∀ s ∈ Set.Icc (4 * M.s₀) (M.length (.ofReal T) κ), M.cost s ≤ .ofReal (Real.exp J.Λ * M.invMobAt (.ofReal T) s)
  growth : ∀ s ∈ Set.Icc (4 * M.s₀) (M.length (.ofReal T) κ), M.invMob (.ofReal T) κ ≤ 8 * ((M.length (.ofReal T) κ / s) ^ J.slope * M.invMobAt (.ofReal T) s)

theorem good_facts {A : ℝ} (B : Basics A J M) (hg : M.IsGoodRate J T κ ∨ M.IsGoodRate J T (κ / 2)) : Facts J M T κ := by
  have hM := B.adm
  have h0 := hM.s₀_pos
  have hexp : 1 ≤ Real.exp (2 * J.Λ) := Real.one_le_exp (by linarith [B.one_le])
  have hes : M.s₀ ≤ Real.exp (2 * J.Λ) * M.s₀ := le_mul_of_one_le_left h0.le hexp
  -- the cutoff is long
  have hT (κ' : ℝ) (h : M.IsGoodRate J T κ') : 4 * M.s₀ ≤ T := by
    have h1 := h.length_ge
    have h2 := h.length_le
    change _ ≤ J.slope * T at h2
    have h3 : 0 < J.slope * T := by linarith
    have h4 : 0 < T := (mul_pos_iff_of_pos_left B.slope_pos).1 h3
    nlinarith [B.slope_le_one]
  rcases hg with h | h
  · have hT' := hT _ h
    have h1 := h.length_ge
    have h2 := h.length_le
    change _ ≤ J.slope * T at h2
    refine ⟨h.rate_pos, by linarith, by linarith, h2, h2.trans (mul_le_of_le_one_left (by linarith) B.slope_le_one), hT', h.cost_le, fun s hs => ?_⟩
    have h3 : (0 : ℝ) < s := by linarith [hs.1]
    have h4 := one_le_invMobAt hM hT' h.rate_pos h3 hs.2
    have h5 : 0 ≤ (M.length (.ofReal T) κ / s) ^ J.slope * M.invMobAt (.ofReal T) s := mul_nonneg (Real.rpow_nonneg (div_nonneg (h3.le.trans hs.2) h3.le) _) (by linarith)
    linarith [h.growth s hs]
  · have hT' := hT _ h
    have hκ2 := h.rate_pos
    have hκ : 0 < κ := by linarith
    obtain ⟨a1, a2⟩ := length_half hM hT' hκ
    have h1 := h.length_ge
    have h2 := h.length_le
    change _ ≤ J.slope * T at h2
    have hℓ : 4 * (Real.exp (2 * J.Λ) * M.s₀) ≤ M.length (.ofReal T) κ := by linarith
    refine ⟨hκ, hℓ, by linarith, a1.trans h2, a1.trans (h2.trans (mul_le_of_le_one_left (by linarith) B.slope_le_one)), hT', fun s hs => h.cost_le s ⟨hs.1, hs.2.trans a1⟩, fun s hs => ?_⟩
    have h3 : (0 : ℝ) < s := by linarith [hs.1]
    have h4 := one_le_invMobAt hM hT' hκ h3 hs.2
    have hℓ0 : 0 < M.length (.ofReal T) κ := h3.trans_le hs.2
    have h5 : M.invMob (.ofReal T) κ ≤ M.invMob (.ofReal T) (κ / 2) := by
      rw [← invMobAt_length hM hT' hκ, ← invMobAt_length hM hT' hκ2]
      exact invMobAt_mono hM hT' hκ2 hℓ0 a1 le_rfl
    refine h5.trans ((h.growth s ⟨hs.1, hs.2.trans a1⟩).trans ?_)
    have h6 : (M.length (.ofReal T) (κ / 2) / s) ^ J.slope ≤ 2 * (M.length (.ofReal T) κ / s) ^ J.slope := by
      calc _ ≤ (2 * (M.length (.ofReal T) κ / s)) ^ J.slope := by
            refine Real.rpow_le_rpow (div_nonneg (hℓ0.le.trans a1) h3.le) ?_ B.slope_pos.le
            rw [← mul_div_assoc]
            exact div_le_div_of_nonneg_right a2 h3.le
        _ = 2 ^ J.slope * (M.length (.ofReal T) κ / s) ^ J.slope := Real.mul_rpow zero_le_two (by positivity)
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            calc (2 : ℝ) ^ J.slope ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two B.slope_le_one
              _ = 2 := Real.rpow_one 2
    calc _ ≤ 4 * (2 * (M.length (.ofReal T) κ / s) ^ J.slope) * M.invMobAt (.ofReal T) s := by gcongr
      _ = _ := by ring

/-- **(e.junc.flat)**, line 7095. -/
theorem Facts.flat (F : Facts J M T κ) : M.invMob (.ofReal T) κ ≤ 8 * M.slopeEnv J.slope T (M.length (.ofReal T) κ) := by
  have hne : Nonempty (Set.Icc (4 * M.s₀) (M.length (.ofReal T) κ)) := ⟨⟨_, F.le_length, le_rfl⟩⟩
  rw [ObsModel.slopeEnv, ← div_le_iff₀' (by norm_num : (0 : ℝ) < 8)]
  refine le_ciInf fun s => ?_
  rw [div_le_iff₀' (by norm_num : (0 : ℝ) < 8)]
  exact F.growth s s.2

end GoodRate

open GoodRate

/-- **Bounds at a good rate** (`Phi44Eps.GoodRateBounds.Stmt`, lines 7090–7097). -/
theorem goodRateBounds_of (_h : Phi44Eps.LowerJunction.Stmt) : Phi44Eps.GoodRateBounds.Stmt := by
  intro K
  obtain ⟨c₁, ⟨C₁, hC₁, g₁, hg₁, H₁⟩, ⟨C₂, hC₂, g₂, hg₂, H₂⟩⟩ := ((costGrowth K).and (invMobilityLeCost K)).exists
  -- `D ≥ 1` is the ratio of the lengths, `C₀` the constant of (e.junc.hyp)
  set D := max 1 C₂ with hD
  have hD1 : 1 ≤ D := le_max_left _ _
  have hD0 : 0 < D := by linarith
  set C₀ := max 1 (C₂ * (C₁ * D ^ C₁)) with hC₀
  refine ⟨C₀, by positivity, ((basics K D).and ((toJunction hg₁ H₁).and (toJunction hg₂ H₂))).mono ?_⟩
  rintro J M Rmax ⟨B, G, I⟩ T κ hTm hg
  have F := good_facts B hg
  have hM := B.adm
  have h0 := hM.s₀_pos
  set ℓ := M.length (.ofReal T) κ with hℓ
  have hes : 0 < Real.exp (2 * J.Λ) * M.s₀ := by positivity
  refine ⟨by linarith [F.length_ge], F.length_le, fun R hR => ⟨F.rate_pos, F.le_length, ?_, fun s hs => ?_, fun s hs => F.cost_le s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩⟩, F.flat⟩
  · exact hR.1.trans (le_mul_of_one_le_left (by linarith [hR.1, F.le_length]) (le_max_left _ _))
  · rw [min_eq_left (hs.2.trans hR.1)]
    have hs0 : 0 < s := by linarith [hs.1]
    have h1 : s ≤ D * s := le_mul_of_one_le_left hs0.le hD1
    have h2 : D * s ≤ T := by
      calc D * s ≤ D * (J.slope * T) := mul_le_mul_of_nonneg_left (hs.2.trans F.length_le) hD0.le
        _ = D * J.slope * T := (mul_assoc _ _ _).symm
        _ ≤ T := mul_le_of_le_one_left (by linarith [F.le_T]) B.slope_le
    have h3 := (I (D * s) T s (hs.1.trans h1) h2 hTm hs0 (mul_le_mul_of_nonneg_right (le_max_right _ _) hs0.le)).2.2
    have h4 := (G s (D * s) hs.1 h1 (h2.trans hTm)).2.1
    rw [mul_div_cancel_right₀ _ hs0.ne'] at h4
    have hg1 : J.gbar ≤ 1 := by nlinarith [B.gbar_le, B.gbar_pos]
    have h5 : D ^ (C₁ * J.gbar) ≤ D ^ C₁ := Real.rpow_le_rpow_of_exponent_le hD1 (mul_le_of_le_one_right hC₁.le hg1)
    calc _ ≤ ENNReal.ofReal C₂ * (.ofReal (C₁ * D ^ (C₁ * J.gbar)) * M.cost s) := h3.trans (mul_le_mul_right h4 _)
      _ = .ofReal (C₂ * (C₁ * D ^ (C₁ * J.gbar))) * M.cost s := by rw [← mul_assoc, ← ENNReal.ofReal_mul hC₂.le]
      _ ≤ _ := by
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_trans ?_ (le_max_right _ _))) _
          gcongr

end Phi44Eps.Proofs
