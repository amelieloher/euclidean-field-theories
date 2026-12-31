module

public import SigmaModel.Defs.Pred.Matrix
public import SigmaModel.Proofs.Compact.Quartic.Taylor

/-! # Low-order incoming remainder jets for RegularSizeEstimate (P2:L2643–2649). -/

public section

namespace SigmaModel.RegularSizeEstimate

open Compact SigmaModel.Pred

private theorem step_regular_remainder {R n : ℕ} [NeZero R] {τ rate b M' p : ℝ}
    {M : ℕ → ℝ} {U : Config (Site R R) n → ℝ} {K : Matrix (Site R R) (Site R R) ℝ}
    (h : StepRegular τ rate b M M' p U K) :
    IsRegularEnergy τ (max (M 4) M') rate (remainder K U) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [CompactQuartic.remainder_extension]
    exact h.1.sub (CompactQuartic.quadratic_smooth K)
  · intro a q hq
    rw [remainder, h.2.1 a q hq, CompactQuartic.quadratic_invariant]
    rfl
  · intro q hq m h₁ h₄ I v hv
    have hj := (h.2.2.2 m h₁ (by omega) I v hv q hq).1
    rw [max_eq_left h₄] at hj
    exact hj.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
  · intro q hq q' hq' m h₁ h₃ I v hv j s hs
    have hj := (h.2.2.2 m h₁ (by omega) I v hv q hq).2 q' hq' j s hs
    rw [ite_eq_left (by omega : m < 8)] at hj
    rw [mul_comm] at hj
    exact hj.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))

private theorem sub_negative_quadratic {R n : ℕ} [NeZero R] (U : Config (Site R R) n → ℝ)
    (K : Matrix (Site R R) (Site R R) ℝ) :
    remainder (-K) (remainder K U) = U := by
  funext q
  simp only [remainder, spinQuadratic, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]
  ring

/-- The first three derivatives of the incoming remainder have their quartic
Taylor gain with an explicit spatial rate. -/
theorem incoming_remainder_low_jets (n : ℕ) (hn : 3 ≤ n) {rate M₄ M' B : ℝ}
    (hr : 0 < rate) (hM : 0 < M₄) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℕ) [NeZero R] (τ b p : ℝ), 0 < τ →
      ∀ (U : Config (Site R R) n → ℝ) (K : Matrix (Site R R) (Site R R) ℝ)
      (M : ℕ → ℝ), M 4 = M₄ → StepRegular τ rate b M M' p U K →
      (∀ x y, |K x y| ≤ B * Real.exp (-2 * rate * siteDist x y)) →
      ∀ q ∈ chart τ, ∀ u : ℝ, 0 ≤ u → u ≤ 1 → (∀ e, chord q e ≤ u) →
      ∀ m : ℕ, 1 ≤ m → m ≤ 3 → ∀ (I : Fin m → Site R R) (v : Fin m → Amb n),
        (∀ i, ‖v i‖ ≤ 1) →
        |jet (remainder K U) q I v| ≤ C * u^(4-m) * Real.exp (-(rate/8) * diameter I) := by
  have hB' : 0 < max M₄ M' := hM.trans_le (le_max_left _ _)
  obtain ⟨C, hC, hc⟩ := CompactQuartic.quartic_global n hn hB' hr
  obtain ⟨D, r, _, _, hreg⟩ := CompactQuartic.remainder_regular n hB' hr hB hr
  refine ⟨C, hC, ?_⟩
  intro R _ τ b p hτ U K M hM' h hK
  have hF := step_regular_remainder h
  rw [hM'] at hF
  have hU := hreg R τ (remainder K U) (-K) hF
    (fun x y => by simpa only [Matrix.neg_apply, abs_neg] using hK x y)
  rw [sub_negative_quadratic] at hU
  exact hc R τ (remainder K U) hF
    (fun e m hm hm' => CompactQuartic.remainder_aligned_flat hU h.2.2.1 hτ e m hm hm')

/-- A single array records the fine jet coefficients, with the quartic gain
in the first three positions and the prescribed size at the higher orders. -/
theorem remainder_fine_order_bounds (n : ℕ) (hn : 3 ≤ n) {csp M₄ M' B : ℝ}
    (hcsp : 0 < csp) (hM₄ : 0 < M₄) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℕ) [NeZero R] {τ b p : ℝ}, 0 < τ → τ ≤ 1 →
      ∀ (U : Config (Site R R) n → ℝ) (A : Matrix (Site R R) (Site R R) ℝ)
        (M : ℕ → ℝ), M 4 = M₄ → Pred.StepRegular τ csp b M M' p U A →
      (∀ x y, |A x y| ≤ B * Real.exp (-2 * csp * siteDist x y)) →
      let F := remainder A U
      ContDiffOn ℝ (↑(⊤ : ENat)) (normalizedExtension F) (ambientChart (chart τ)) ∧
      (∀ a q, q ∈ chart τ → F (rotConfig a q) = F q) ∧
      ∀ q ∈ chart (τ/2), ∀ k, 1 ≤ k → k ≤ 8 →
        ∀ (I : Fin k → Site R R) (v : Fin k → Amb n), (∀ i, ‖v i‖ ≤ 1) →
        |jet F q I v| ≤ (if k < 4 then C*τ else M k) *
          Real.exp (-(if k < 4 then csp/8 else csp) * diameter I) := by
  obtain ⟨C, hC, hl⟩ := incoming_remainder_low_jets n hn hcsp hM₄ hB (M' := M')
  refine ⟨C, hC, ?_⟩
  intro R _ τ b p hτ hτ₁ U A M hM hstep hA F
  refine ⟨(step_regular_remainder hstep).1, (step_regular_remainder hstep).2.1, ?_⟩
  intro q hq k hk hk₈ I v hv
  have hq' : q ∈ chart τ := fun e => (hq e).trans (by linarith)
  by_cases h : k < 4
  · rw [ite_eq_left h, ite_eq_left h]
    have hlow := hl R τ b p hτ U A M hM hstep hA q hq' τ hτ.le hτ₁
      (fun e => (hq' e).le) k hk (by omega) I v hv
    refine hlow.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC.le)
      (Real.exp_nonneg _))
    have hpw : 4-k = ((4-k)-1)+1 := by omega
    rw [hpw, pow_succ]
    exact mul_le_of_le_one_left hτ.le (pow_le_one₀ hτ.le hτ₁)
  · rw [ite_eq_right h, ite_eq_right h]
    exact ((hstep.2.2.2 k hk hk₈ I v hv q hq').1).trans_eq (by rw [max_eq_right (by omega)])

end SigmaModel.RegularSizeEstimate
