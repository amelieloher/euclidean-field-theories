module

public import Phi44.Proofs.P1.OU.UniformMomentumLimit

/-!
# Response coefficient increment between the two lengths

For paper line 4965, apply the mobility bound at both radii, then
transfer it to the torus using Lemma 13.7 uniformly in momentum.
The critical-flow envelopes bound the larger-scale coupling by a fixed
multiple of the smaller-scale one.
-/

open Filter Topology

namespace Phi44.Proofs

/-- At fixed radii the coefficient increment on the torus is bounded
by the smaller-scale critical coupling for all sufficiently large
volumes, uniformly on the momentum set. -/
public theorem ou_mobility_increment_transfer {D : TunedSetup} {g : ℝ} (hg : 0 < g)
    (T : TunedFlow D g) {n m : ℕ} (hnm : n ≤ m)
    {C c U : ℝ} (hC : 0 < C) (hc : 0 < c) (hU : 0 < U)
    (hCoupling : ∀ k : ℕ, c / (g⁻¹ + k) ≤ T.critG k ∧ T.critG k ≤ U / (g⁻¹ + k))
    {K : Set (Fin 4 → ℝ)} (hK : IsCompact K) (hKB : K ⊆ brillouinZone)
    (hSize : Tendsto (fun M => (D.side M : ℝ)) atTop atTop)
    (u v : ∀ M, TorusSite (D.side M) → ℝ) (α β : (Fin 4 → ℝ) → ℝ) (ζ : ℝ)
    (hα : ContinuousOn α K) (hβ : ContinuousOn β K)
    (hαLim : ∀ p ∈ K, ∀ j : ∀ M, TorusSite (D.side M),
      Tendsto (fun M => torusMomentumBZ (j M)) atTop (𝓝 p) →
      Tendsto (fun M => u M (j M)) atTop (𝓝 (α p)))
    (hβLim : ∀ p ∈ K, ∀ j : ∀ M, TorusSite (D.side M),
      Tendsto (fun M => torusMomentumBZ (j M)) atTop (𝓝 p) →
      Tendsto (fun M => v M (j M)) atTop (𝓝 (β p)))
    (hMobM : ∀ p ∈ K, |ζ - α p| ≤ C * T.critG m)
    (hMobN : ∀ p ∈ K, |ζ - β p| ≤ C * T.critG n) :
    ∀ᶠ M in atTop, ∀ j : TorusSite (D.side M), torusMomentumBZ j ∈ K →
      u M j - v M j ≤ C * (3 + U / c) * T.critG n := by
  have hn : 0 < T.critG n := (div_pos hc (by positivity)).trans_le (hCoupling n).1
  have hCompare : T.critG m ≤ (U / c) * T.critG n := by
    have hDen : g⁻¹ + (n : ℝ) ≤ g⁻¹ + (m : ℝ) := add_le_add_right (Nat.cast_le.mpr hnm) _
    calc
      _ ≤ U / (g⁻¹ + m) := (hCoupling m).2
      _ ≤ U / (g⁻¹ + n) := div_le_div_of_nonneg_left hU.le (by positivity) hDen
      _ = (U / c) * (c / (g⁻¹ + n)) := by field_simp [hc.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (hCoupling n).1 (by positivity)
  have he : 0 < C * T.critG n := mul_pos hC hn
  have h₁ := ou_uniform_momentum_limit D.side hSize hK hKB u α hα hαLim he
  have h₂ := ou_uniform_momentum_limit D.side hSize hK hKB v β hβ hβLim he
  filter_upwards [h₁, h₂] with M hu hv j hj
  let p := torusMomentumBZ j
  have hu' := (le_abs_self (u M j - α p)).trans (hu j hj).le
  have hv' := (neg_le_abs (v M j - β p)).trans (hv j hj).le
  have hα' := (neg_le_abs (ζ - α p)).trans (hMobM p hj)
  have hβ' := (le_abs_self (ζ - β p)).trans (hMobN p hj)
  have hc' := mul_le_mul_of_nonneg_left hCompare hC.le
  calc
    u M j - v M j ≤ C * T.critG m + 3 * (C * T.critG n) := by
      linarith only [hu', hv', hα', hβ']
    _ ≤ C * ((U / c) * T.critG n) + 3 * (C * T.critG n) := add_le_add_left hc' _
    _ = _ := by ring

end Phi44.Proofs
