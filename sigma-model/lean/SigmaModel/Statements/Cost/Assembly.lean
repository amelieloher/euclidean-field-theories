module

public import SigmaModel.Statements.Cost.Trace
public import SigmaModel.Statements.Mob.Residual

/-!
# t.cost.trace/ii and assembly of Theorem C

L388–L404, L5142 and L5355–L5406. The trace uses two passes at moments p and 2p.
The matrix bound and torus estimate are supplied by the named conclusions of Section 13.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel

/-- The second pass through the already established induction, L5142. -/
theorem costTraceRateOfMoments (hlow : CostTraceLowMoment.Stmt)
    (htwo : CostTraceFactorTwo.Stmt) : CostTraceRate.Stmt := by
  intro n hn
  obtain ⟨L₁, hL₁, hl⟩ := hlow n hn
  obtain ⟨L₂, _, ht⟩ := htwo n hn
  refine ⟨max L₁ L₂, hL₁.trans (le_max_left ..), ?_⟩
  intro L hL hdy
  obtain ⟨H₁, hH₁, hl⟩ := hl L ((le_max_left ..).trans hL) hdy
  obtain ⟨H₂, _, ht⟩ := ht L ((le_max_right ..).trans hL) hdy
  refine ⟨max H₁ H₂, hH₁.trans (le_max_left ..), ?_⟩
  intro H hH p p₀ hp hp₀
  obtain ⟨C, B₁, hC, hB₁, hl⟩ :=
    hl H ((le_max_left ..).trans hH) (2 * p) p₀ p (by linarith) hp₀
      (by linarith) (by linarith)
  obtain ⟨B₂, _, ht⟩ := ht H ((le_max_right ..).trans hH) (2 * p) p₀ (by linarith) hp₀
  refine ⟨C, max B₁ B₂, hC, hB₁.trans (le_max_left ..), ?_⟩
  intro β hβ j hj B hB hcut
  have hL' : (1 : ℝ) ≤ L := by
    exact_mod_cast (show 1 ≤ L from (by decide : 1 ≤ 2).trans
      (hL₁.trans ((le_max_left ..).trans hL)))
  have hpowers (k : ℕ) : k ≤ j →
      ∃ v, IsRemaining n β ((L : ℝ) ^ k) v := by
    intro hk
    have hr : (1 : ℝ) ≤ (L : ℝ) ^ k := one_le_pow₀ hL'
    have hpow : (L : ℝ) ^ k ≤ (L : ℝ) ^ j := pow_le_pow_right₀ hL' hk
    have hlog := Real.log_le_log (lt_of_lt_of_le zero_lt_one hr) hpow
    have hbranch : logLength n (2 * Real.pi)⁻¹ ≤ logLength n B :=
      (logLength_strictMonoOn hn).monotoneOn (Set.mem_Ici.mpr le_rfl) hB.2.2.1 hB.2.2.1
    exact exists_isRemaining hn hr hB.2.1 (by rw [hB.2.2.2] at hbranch; linarith)
  have hexists : ∀ k : ℕ, ∃ b, k ≤ j → IsRemaining n β ((L : ℝ) ^ k) b := by
    intro k
    by_cases hk : k ≤ j
    · obtain ⟨v, hv⟩ := hpowers k hk
      exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun h => (hk h).elim⟩
  choose b hb using hexists
  have hjb : b j = B := isRemaining_unique hn (hb j le_rfl) hB
  have hpast := ht β hβ j hj b hb (by rw [hjb]; exact (le_max_right ..).trans hcut)
  have hresult :=
    hl β hβ j hj b hb (by rw [hjb]; exact (le_max_left ..).trans hcut)
      (fun k hk => hpast k (by omega))
  rw [hjb] at hresult
  exact hresult

/-- Combine the trace with the full weak-period estimates of L5355–L5406.
`MobCostWeakPeriod.Stmt` supplies the matrix majorant and the torus Hodge estimate. -/
theorem costAssembly (htrace : CostTraceRate.Stmt)
    (hweak : MobCostWeakPeriod.Stmt) : TheoremC.Stmt := by
  intro n hn
  obtain ⟨Lt, _, htrace⟩ := htrace n hn
  obtain ⟨Lw, hweak⟩ := hweak n hn
  refine ⟨max Lt Lw, ?_⟩
  intro L hL hdy
  obtain ⟨Ht, _, htrace⟩ := htrace L ((le_max_left ..).trans hL) hdy
  obtain ⟨Hw, hweak⟩ := hweak L ((le_max_right ..).trans hL) hdy
  refine ⟨max Ht Hw, ?_⟩
  intro H hH
  obtain ⟨m₀, hm₀, hw⟩ := hweak H ((le_max_right ..).trans hH)
  refine ⟨m₀, hm₀, ?_⟩
  intro mStar hStar m p₀ hm hp₀
  obtain ⟨Cw, Bw, _, hBw, hw⟩ := hw mStar hStar m p₀ hm hp₀
  obtain ⟨Ct, Bt, _, _, ht⟩ := htrace H ((le_max_left ..).trans hH) m p₀ hm hp₀
  refine ⟨max Ct Cw, max Bt Bw, hBw.trans (le_max_right ..), ?_⟩
  intro β hβ j hj B hB hcut
  have hB0 : 0 ≤ B := zero_le_one.trans (hBw.trans ((le_max_right ..).trans hcut))
  have hpow := Real.rpow_nonneg hB0 (-(1 / 3 : ℝ))
  constructor
  · intro R _ hR hdiv a
    obtain ⟨G, hG, hGn, hGa⟩ :=
      ht β hβ j hj B hB ((le_max_left ..).trans hcut) R hR hdiv a
    exact ⟨G, hG, hGn.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left ..) hpow)), hGa⟩
  · intro R _ hR
    obtain ⟨hmatrix, htorus⟩ := hw β hβ j hj B hB ((le_max_right ..).trans hcut) R hR
    constructor
    · intro a
      obtain ⟨G, hG, hGn, hGa⟩ := hmatrix a
      exact ⟨G, hG, hGn.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_right ..) hpow)), hGa⟩
    · intro r h₁ h₂
      refine (htorus r h₁ h₂).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) hpow)
        (div_nonneg hB0
          (le_trans (by positivity : 0 ≤ (2 * Real.pi)⁻¹) hB.2.1))

end SigmaModel
