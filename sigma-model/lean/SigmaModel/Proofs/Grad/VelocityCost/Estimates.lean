module

public import SigmaModel.Statements.Grad.Velocity
public import SigmaModel.Proofs.Grad.VelocityCost.Chart

/-!
# Estimates for `GradVelocityCost.Stmt` on one grid
P2:L3413–3463: the path estimates at power three, the local error, the pair term multiplying
`1 - λ`, the positivity of the coarse metric and the final absorption.
-/

public section

open SigmaModel.Grad SigmaModel.Compact SigmaModel.Stiff

namespace SigmaModel.GradVelocityCost

/-- `GradPathEstimates` at power three, in the form used for the cost (P2:L3458). -/
theorem path_cube (pe : GradPathEstimates.Stmt) {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Grid) (d : ℕ) (τ g₀ : ℝ), g.Legal → 0 < τ → τ ≤ 1 → 8*τ < α →
      0 ≤ g₀ → ∀ V : Config g.Y (d+1), V ∈ Compact.chart τ →
      ∀ w : g.Y → Amb (d+1), Tangent V w →
      (∀ x, g₀ + edgeAverage α (Bg.ambientConfig V) (g.index x) ≤ 1) →
      (∑ x, gradB α V w x ^ 2) ≤ C * (g.L : ℝ) ^ 2 * edgeForm V w ∧
      (∑ x, edgeAverage α (Bg.ambientConfig V) (g.index x) ^ 3 * ‖w (g.index x)‖ ^ 2) ≤
        C * (g.L : ℝ) ^ 2 * (Real.sqrt τ * (edgeForm V w + chordForm V w)) := by
  obtain ⟨C, hC, h⟩ := pe α (9 * α) 3 hα (by linarith) (by norm_num)
  refine ⟨C, hC, fun g d τ g₀ hg hτ hτ1 hτα hg₀ V hV w hw hl => ?_⟩
  obtain ⟨_, hB, ht⟩ := h g d τ g₀ hg hτ hτα hg₀ V hV w hw hl
  refine ⟨hB, ?_⟩
  have hedge : 0 ≤ edgeForm V w := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by
    split_ifs <;> positivity
  have hrpow (y : ℝ) : y ^ (3 : ℝ) = y ^ 3 := by
    rw [← Real.rpow_natCast]
    norm_num
  have hτs : τ ^ ((3 : ℝ) - 5 / 2) = Real.sqrt τ := by
    rw [Real.sqrt_eq_rpow]
    norm_num
  have hτ3 : τ ^ (3 : ℝ) ≤ Real.sqrt τ := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hτ hτ1 (by norm_num)
  simp only [hrpow (edgeAverage _ _ _)] at ht
  refine ht.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC.le (sq_nonneg _)))
  rw [hτs, mul_add, add_comm (Real.sqrt τ * edgeForm V w)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hτ3 hedge)

/-- The local errors summed over the fine sites, with `b^(-3/2) ≤ b^(-5/4)`. -/
theorem sum_gradError_le {g : Grid} {d : ℕ} (D : ConditionalData g d) (hb : 1 ≤ D.b) (α : ℝ)
    (V : Config g.Y (d+1)) (w : g.Y → Amb (d+1)) :
    ∑ x, gradError D α V w x ≤
      (∑ x, gradB α V w x ^ 2) + 4 * (D.b ^ (-(5/4 : ℝ)) * ∑ x, ‖w (g.index x)‖ ^ 2) +
      4 * ∑ x, edgeAverage α (Bg.ambientConfig V) (g.index x) ^ 3 * ‖w (g.index x)‖ ^ 2 := by
  have hb0 : 0 < D.b := by linarith
  have hb32 : (D.b ^ (-(1 / 2 : ℝ))) ^ 3 ≤ D.b ^ (-(5/4 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
    exact Real.rpow_le_rpow_of_exponent_le hb (by norm_num)
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have hroot : 0 ≤ D.b ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hb0.le _
  have ht := edgeAverage_nonneg α (Bg.ambientConfig V) (g.index x)
  have h2 : localScale D α V x ^ 3 ≤
      4 * (D.b ^ (-(5/4 : ℝ)) + edgeAverage α (Bg.ambientConfig V) (g.index x) ^ 3) := by
    have h1 : localScale D α V x ^ 3 ≤ 4 * ((D.b ^ (-(1 / 2 : ℝ))) ^ 3 +
        edgeAverage α (Bg.ambientConfig V) (g.index x) ^ 3) := by
      unfold localScale
      nlinarith [mul_nonneg (add_nonneg hroot ht) (sq_nonneg (D.b ^ (-(1 / 2 : ℝ)) -
        edgeAverage α (Bg.ambientConfig V) (g.index x)))]
    linarith
  refine le_of_eq_of_le (show gradError D α V w x =
    gradB α V w x ^ 2 + localScale D α V x ^ 3 * ‖w (g.index x)‖ ^ 2 from rfl) ?_
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right h2
    (sq_nonneg ‖w (g.index x)‖))).trans_eq ?_
  ring

/-- The pair form divided by the strength, against third powers of the edge averages. -/
theorem inv_mul_abs_pairForm_le (g : Grid) (hg : g.Legal) {n : ℕ} {α a B b : ℝ}
    (hα : 0 ≤ α) (hαa : 2 * α ≤ a) (hB : 0 ≤ B) (hb : 1 ≤ b)
    (W' : Matrix g.Y g.Y ℝ)
    (hW' : ∀ Y, ∑ Z, Real.exp (a * siteDist Y Z) * |W' Y Z| ≤ B)
    (V : Config g.Y n) (w : g.Y → Amb n) :
    b⁻¹ * |pairForm W' V w| ≤ B / 2 *
      ((∑ x, edgeAverage α (Bg.ambientConfig V) (g.index x) ^ 3 * ‖w (g.index x)‖ ^ 2) +
        b ^ (-(5/4 : ℝ)) * ∑ x, ‖w (g.index x)‖ ^ 2) := by
  have hb0 : 0 < b := by linarith
  have hbi : 0 ≤ b⁻¹ := inv_nonneg.mpr hb0.le
  have hb3 : (b⁻¹) ^ 3 ≤ b ^ (-(5/4 : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
    exact Real.rpow_le_rpow_of_exponent_le hb (by norm_num)
  have hfine : ∑ Y, ‖w Y‖ ^ 2 * edgeAverage α (Bg.ambientConfig V) Y ^ 2 ≤
      ∑ x, ‖w (g.index x)‖ ^ 2 * edgeAverage α (Bg.ambientConfig V) (g.index x) ^ 2 :=
    sum_le_sum_index g hg _ fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hP := (abs_pairForm_le hα hαa W' hW' V w).trans
    (mul_le_mul_of_nonneg_left hfine (div_nonneg hB zero_le_two))
  refine (mul_le_mul_of_nonneg_left hP hbi).trans ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hB zero_le_two)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have ht := edgeAverage_nonneg α (Bg.ambientConfig V) (g.index x)
  -- Young: `b⁻¹ t² ≤ t³ + b⁻³`
  have hy : b⁻¹ * edgeAverage α (Bg.ambientConfig V) (g.index x) ^ 2 ≤
      edgeAverage α (Bg.ambientConfig V) (g.index x) ^ 3 + b ^ (-(5/4 : ℝ)) := by
    generalize edgeAverage α (Bg.ambientConfig V) (g.index x) = t at ht ⊢
    refine le_trans ?_ (add_le_add le_rfl hb3)
    rcases le_total b⁻¹ t with h | h
    · have := mul_le_mul_of_nonneg_right h (sq_nonneg t)
      linear_combination this + pow_nonneg hbi 3
    · have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht h 2) hbi
      linear_combination this + pow_nonneg ht 3
  refine le_of_eq_of_le (show _ = (b⁻¹ * edgeAverage α (Bg.ambientConfig V) (g.index x) ^ 2) *
    ‖w (g.index x)‖ ^ 2 by ring) ?_
  refine (mul_le_mul_of_nonneg_right hy (sq_nonneg _)).trans_eq ?_
  ring

/-- The coarse metric dominates half the squared counting norm once the edge averages are
small (P2:L3453). -/
theorem half_countSq_le_metric {R n : ℕ} [NeZero R] {α a B Kvel : ℝ} (hα : 0 ≤ α)
    (hαa : 2 * α ≤ a) (hB : 0 ≤ B) (hK : 0 ≤ Kvel)
    (W' : Matrix (Site R R) (Site R R) ℝ)
    (hW' : ∀ Y, ∑ Z, Real.exp (a * siteDist Y Z) * |W' Y Z| ≤ B)
    (hrow : ∀ Y, 3 / 4 ≤ rowMass W' Y)
    (V : Config (Site R R) n) (w : Site R R → Amb n)
    (ht : ∀ Y, edgeAverage α (Bg.ambientConfig V) Y ≤ 1 / (1 + 2 * B)) :
    countSq w / 2 ≤ Grad.metric Kvel W' V w := by
  have h0 : (0 : ℝ) < 1 + 2 * B := by linarith
  have hcount : 0 ≤ countSq w := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : 3 / 4 * countSq w ≤ ∑ Y, rowMass W' Y * ‖w Y‖ ^ 2 := by
    rw [countSq, Finset.mul_sum]
    exact Finset.sum_le_sum fun Y _ => mul_le_mul_of_nonneg_right (hrow Y) (sq_nonneg _)
  have h2 : |pairForm W' V w| ≤ 1 / 4 * countSq w := by
    have hsmall : B / 2 * (1 / (1 + 2 * B)) ^ 2 ≤ 1 / 4 := by
      rw [div_pow, one_pow, mul_one_div, div_le_iff₀ (pow_pos h0 2)]
      nlinarith
    have hsum : ∑ Y, ‖w Y‖ ^ 2 * edgeAverage α (Bg.ambientConfig V) Y ^ 2 ≤
        (1 / (1 + 2 * B)) ^ 2 * countSq w := by
      rw [countSq, Finset.mul_sum]
      refine Finset.sum_le_sum fun Y _ => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (edgeAverage_nonneg _ _ _) (ht Y) 2) (sq_nonneg _)
    refine ((abs_pairForm_le hα hαa W' hW' V w).trans
      (mul_le_mul_of_nonneg_left hsum (div_nonneg hB zero_le_two))).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsmall hcount
  have h3 := (abs_le.mp h2).1
  have h4 : 0 ≤ edgeForm V w := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by
    split_ifs <;> positivity
  have h5 : 0 ≤ chordForm V w := Finset.sum_nonneg fun x _ =>
    mul_nonneg (Real.rpow_nonneg (edgeVariation_nonneg _ _) _) (sq_nonneg _)
  have h6 := mul_nonneg hK h4
  unfold Grad.metric
  linarith

/-- The final absorption (P2:L3457–3463). Here `ℓ = L²`, `s = √τ`, `bb = b^(-5/4)`, `N` is the
fine squared norm of `w` and `Ω` its coarse one. -/
theorem absorb {ℓ Cs Cs' C₁ C₂ CA CB B Δ K lam E s bb edge chord Ω N Ns mass pair err Bs T T'
      I₁ I₂ : ℝ}
    (hℓ : 0 ≤ ℓ) (hC₁ : 0 ≤ C₁) (hB : 0 ≤ B) (hΔ : 0 ≤ Δ) (hK : 1 ≤ K)
    (hbb : 0 ≤ bb) (hE0 : 0 ≤ E) (hlam : 1 / 2 ≤ lam)
    (hedge : 0 ≤ edge) (hchord : 0 ≤ chord) (hΩ : 0 ≤ Ω)
    (hCs : Cs ≤ ℓ / 8) (hCs' : Cs' ≤ ℓ / 8)
    (hAe : C₁ * (CA * ℓ) ≤ ℓ * K / 8)
    (hs : (4 * C₁ * (CA * ℓ) + ℓ * Δ * (B / 2) * (CB * ℓ) + C₂ * K) * s ≤ ℓ / 8)
    (hE : (4 * C₁ + ℓ * Δ * (B / 2)) * Ns + C₂ * K ≤ ℓ * E / 2)
    (hI₁ : I₁ ≤ ℓ * (lam * mass + pair) + C₁ * err)
    (hI₂ : I₂ ≤ Cs * K * edge + Cs' * chord + C₂ * K * (s * (edge + chord) + bb * Ω))
    (herr : err ≤ Bs + 4 * (bb * N) + 4 * T)
    (hBs : Bs ≤ CA * ℓ * edge)
    (hT : T ≤ CA * ℓ * (s * (edge + chord)))
    (hT' : T' ≤ CB * ℓ * (s * (edge + chord)))
    (hN : N ≤ Ns * Ω)
    (hpair : (1 - lam) * pair ≤ Δ * (B / 2) * (T' + bb * N))
    (hmet : Ω / 2 ≤ mass + pair + K * edge + chord) :
    I₁ + I₂ ≤ ℓ * (lam + E * bb) * (mass + pair + K * edge + chord) := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hbN : bb * N ≤ bb * (Ns * Ω) := mul_le_mul_of_nonneg_left hN hbb
  have herr' : err ≤ CA * ℓ * edge + 4 * (bb * (Ns * Ω)) +
      4 * (CA * ℓ * (s * (edge + chord))) := by
    linarith
  have hpair' : (1 - lam) * pair ≤
      Δ * (B / 2) * (CB * ℓ * (s * (edge + chord)) + bb * (Ns * Ω)) :=
    hpair.trans (mul_le_mul_of_nonneg_left (add_le_add hT' hbN)
      (mul_nonneg hΔ (div_nonneg hB zero_le_two)))
  have htot : ℓ * ((1 - lam) * pair) + C₁ * err ≤
      C₁ * (CA * ℓ) * edge +
      (4 * C₁ * (CA * ℓ) + ℓ * Δ * (B / 2) * (CB * ℓ)) * s * (edge + chord) +
      (4 * C₁ + ℓ * Δ * (B / 2)) * Ns * bb * Ω := by
    refine (add_le_add (mul_le_mul_of_nonneg_left hpair' hℓ)
      (mul_le_mul_of_nonneg_left herr' hC₁)).trans_eq ?_
    ring
  have h1 : ((4 * C₁ + ℓ * Δ * (B / 2)) * Ns + C₂ * K) * (bb * Ω) ≤
      ℓ * E * bb * (mass + pair + K * edge + chord) := by
    refine (mul_le_mul_of_nonneg_right hE (mul_nonneg hbb hΩ)).trans ?_
    refine le_of_eq_of_le (by ring : _ = ℓ * E * bb * (Ω / 2)) ?_
    exact mul_le_mul_of_nonneg_left hmet (mul_nonneg (mul_nonneg hℓ hE0) hbb)
  have h2 : ℓ * (K * edge) / 2 ≤ ℓ * lam * (K * edge) := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlam hℓ)
      (mul_nonneg hK0 hedge)
    linarith
  have h3 : ℓ * chord / 2 ≤ ℓ * lam * chord := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlam hℓ) hchord
    linarith
  have h4 := mul_le_mul_of_nonneg_right hs (add_nonneg hedge hchord)
  have h5 := mul_le_mul_of_nonneg_right hAe hedge
  have h6 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCs hK0) hedge
  have h7 := mul_le_mul_of_nonneg_right hCs' hchord
  have h8 : ℓ * edge ≤ ℓ * K * edge :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hℓ hK) hedge
  have h9 : 0 ≤ ℓ * chord := mul_nonneg hℓ hchord
  have h10 : 0 ≤ ℓ * K * edge := mul_nonneg (mul_nonneg hℓ hK0) hedge
  linear_combination hI₁ + hI₂ + h1 + h2 + h3 + h4 + h5 + h6 + h7 + htot + (1 / 8) * h8 +
    (1 / 8) * h10 + (1 / 4) * h9

end SigmaModel.GradVelocityCost
