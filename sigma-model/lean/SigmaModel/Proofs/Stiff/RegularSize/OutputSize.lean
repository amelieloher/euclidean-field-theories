module

public import SigmaModel.Proofs.Stiff.RegularSize.SchurSubtraction
public import SigmaModel.Proofs.Stiff.RegularSize.WallPassage

/-! # From the wall response bounds to the output remainder in RegularSizeEstimate
(P2:L2664–2668, L2695). -/

public section

namespace SigmaModel.RegularSizeEstimate

open Compact Stiff SigmaModel.Pred Filter
open scoped Topology Matrix

private theorem remainder_jet_at {R n m : ℕ} [NeZero R] {r : ℝ}
    {U : Config (Site R R) n → ℝ}
    (hU : ContDiffOn ℝ (↑(⊤ : ENat)) (normalizedExtension U) (ambientChart (chart r)))
    {q : Config (Site R R) n} (hq : q ∈ chart r) (K : Matrix (Site R R) (Site R R) ℝ)
    (I : Fin m → Site R R) (v : Fin m → Amb n) :
    jet (remainder K U) q I v = jet U q I v - jet (spinQuadratic K) q I v := by
  unfold jet
  rw [CompactQuartic.remainder_extension, iteratedFDeriv_sub_apply
    ((CompactQuartic.smooth_at_config hU hq).of_le (by simp))
    ((CompactQuartic.smooth_at_config (CompactQuartic.quadratic_smooth K) hq).of_le (by simp))]
  rfl

/-- The final bound follows from the uniform estimates of the modified
log-integrals at any fixed order, with the matrix correction absorbed by
the radius term. The constant in this absorption is volume independent. -/
theorem output_size_from_wall (d m : ℕ) (hm : 1 ≤ m) {rate : ℝ} (hr : 0 < rate) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (g : Grid) (D : ConditionalData g d) {θ A Cschur : ℝ}
        {V : Config g.Y (d+1)} {E : Frame d g.X} (K : Matrix g.Y g.Y ℝ),
        1/2 ≤ θ → 0 ≤ A → 0 ≤ Cschur →
        0 < D.tests.τ → D.tests.τ ≤ 1 → (D.tests.τ^2)⁻¹ ≤ D.b →
        V ∈ chart (2*D.tests.τ) → D.outputRegular θ →
        (∀ x y, |(θ • K - GridSchur g D.φ D.incoming.K) x y| ≤
          Cschur / D.b * Real.exp (-rate * siteDist x y)) →
        ∀ (I : Fin m → g.Y) (v : Fin m → Amb (d+1)), (∀ i, ‖v i‖ ≤ 1) →
          Tendsto (fun n => jet (D.logIntegral V E (some n)) V I v) atTop
            (𝓝 (jet (fun V' => θ * D.output θ V') V I v)) →
          (∃ N₀, ∀ n ≥ N₀,
            |jet (D.logIntegral V E (some n)) V I v -
              jet (spinQuadratic (GridSchur g D.φ D.incoming.K)) V I v| ≤
              A * Real.exp (-rate * diameter I)) →
          |jet (remainder K (D.output θ)) V I v| ≤
            2 * (A + C*Cschur*D.tests.τ) * Real.exp (-rate * diameter I) := by
  obtain ⟨C, hC, hfin⟩ := outgoing_remainder_size (d+1) m hm hr
  refine ⟨C, hC, ?_⟩
  intro g D θ A Cschur V E K hθ hA hCs hτ hτ₁ hb hV hreg hKS I v hv hlim hB
  let S := GridSchur g D.φ D.incoming.K
  have hb' : 0 < D.b := (inv_pos.mpr (sq_pos_of_pos hτ)).trans_le hb
  have hτb : D.b⁻¹ ≤ D.tests.τ := by
    refine (inv_le_of_inv_le₀ (sq_pos_of_pos hτ) hb).trans ?_
    have h := mul_le_mul_of_nonneg_left hτ₁ hτ.le
    nlinarith
  have hKS' (x y : g.Y) : |(θ • K - S) x y| ≤
      (Cschur*D.tests.τ) * Real.exp (-rate * siteDist x y) := by
    have h := mul_le_mul_of_nonneg_left hτb hCs
    exact (hKS x y).trans (mul_le_mul_of_nonneg_right
      (by simpa only [div_eq_mul_inv] using h) (Real.exp_nonneg _))
  have hscaled : ContDiffOn ℝ (↑(⊤ : ENat))
      (normalizedExtension (fun V' => θ * D.output θ V')) (ambientChart (chart (2*D.tests.τ))) := by
    have he : normalizedExtension (fun V' => θ * D.output θ V') =
        fun w => θ * normalizedExtension (D.output θ) w := by
      funext w
      unfold normalizedExtension
      by_cases h : ∀ x, w x ≠ 0
      · rw [dite_eq_left h, dite_eq_left h]
      · rw [dite_eq_right h, dite_eq_right h, mul_zero]
    rw [he]
    exact contDiffOn_const.mul hreg.2
  have hB' := abs_jet_le_of_wall_limit D I v hlim hB
  have he := hfin g.coarse K S (D.output θ) (2*D.tests.τ) θ A (Cschur*D.tests.τ)
    hθ (mul_nonneg hCs hτ.le) hA hreg.2 hKS' V hV I v hv
  rw [remainder_jet_at hscaled hV] at he
  exact (he hB').trans_eq (by ring)

end SigmaModel.RegularSizeEstimate
