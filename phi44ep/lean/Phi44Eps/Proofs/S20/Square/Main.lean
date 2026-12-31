module

public import Phi44Eps.Statements.S20.GainStatements
import Phi44Eps.Proofs.S20.Identity.Decomp
import Phi44Eps.Proofs.S20.Identity.Psi
import Phi44Eps.Proofs.S20.Square.Block
import Phi44Eps.Proofs.S20.Square.Inputs
import Phi44Eps.Proofs.S20.Square.SlowMean
import Phi44Eps.Proofs.S20.Weights.Covariance
import Phi44Eps.Proofs.S20.Weights.Setting
import Phi44Eps.Proofs.S20.Weights.Truncated

/-!
# Lemma 20.10, The square

Paper `paper/phi44eps.tex`, `l.lower.square` (line 8993) and its proof (lines 9004–9024). The exponents are chosen first: `T` for the bounds `Bounds B (Ξ^T)`, `C₂` for the weighted square of `w̄` and `K` for its gradient. Then
`c_Ξ` and `ε_*` are chosen, and `square_le` is applied with `M = (Ξ^{C₂} + K) 𝒩`.
-/

public section

open MeasureTheory Finset

namespace Phi44Eps.Proofs

namespace LowerSquare

/-- The bounds for `w̄` along the chain. -/
private theorem coeffBounds {S : StaticConstants} {G : GoodTorusConstants} {c C R K W : ℝ} {B : LowerBlock} (hF : MovingWeights.Facts S G c C B R) {F : B.Fld → ℝ} (hT : IsTrialFunction F) {𝒩 : ℝ}
    (hN : 0 ≤ 𝒩) (hK : 0 ≤ K) (hW : 0 ≤ W) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld} (hch : B.IsChain φ H P)
    (hw : ∀ τ : Fin 1 → ℝ, (∀ j, τ j ∈ Set.Icc 0 B.last) → Integrable (fun ω => ∑ x, B.wbar F (B.path H ω 0) x ^ 2 * ∏ j, B.ρ (τ j) (B.path H ω (τ j)) x ^ 36) P ∧
      ∫ ω, ∑ x, B.wbar F (B.path H ω 0) x ^ 2 * ∏ j, B.ρ (τ j) (B.path H ω (τ j)) x ^ 36 ∂P ≤ W * 𝒩)
    (hg : Integrable (fun k => B.sqGrad (B.wbar F k)) (B.obsLaw 0) ∧ B.r₀ ^ 2 * ∫ k, B.sqGrad (B.wbar F k) ∂B.obsLaw 0 ≤ K * 𝒩) :
    CoeffBounds B (B.wbar F) ((W + K) * 𝒩) H P := by
  have hm (x : TorusSite B.N) := MovingWeights.measurable_wbar (B := B) hT x
  have hH : Measurable (H (B.len 0)) := hch.measurable_obs _ (mem_chainLengths_top.2 (B.len_pos hF.r_pos 0))
  have hmap := LowerIdentity.map_obs hF.ε_pos hF.ε_le hF.param hF.r_pos hch 0
  have hG : Measurable fun k => B.sqGrad (B.wbar F k) :=
    Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun x _ => ((hm (x + Pi.single i 1)).sub (hm x)).pow_const 2
  refine ⟨hm, fun τ hτ => ?_, ?_⟩
  · have h1 := hw (fun _ => τ) fun _ => hτ
    simp only [Fin.prod_univ_one] at h1
    exact ⟨h1.1, h1.2.trans (mul_le_mul_of_nonneg_right (by linarith) hN)⟩
  · rw [← hmap, integrable_map_measure hG.aestronglyMeasurable hH.aemeasurable, integral_map hH.aemeasurable hG.aestronglyMeasurable] at hg
    exact ⟨hg.1, hg.2.trans (mul_le_mul_of_nonneg_right (by linarith) hN)⟩

/-- The mean of `|w̄|²` over the law of `h_0`. -/
private theorem mean_wbar {S : StaticConstants} {G : GoodTorusConstants} {c C R M : ℝ} {B : LowerBlock} (hF : MovingWeights.Facts S G c C B R) (hl : 0 ≤ B.last) {F : B.Fld → ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld} (hch : B.IsChain φ H P) (hv : CoeffBounds B (B.wbar F) M H P) :
    Integrable (fun k => sqNorm (B.wbar F k)) (B.obsLaw 0) ∧ ∫ ω, sqNorm (B.wbar F (B.path H ω 0)) ∂P = ∫ k, sqNorm (B.wbar F k) ∂B.obsLaw 0 := by
  have hH : Measurable (H (B.len 0)) := hch.measurable_obs _ (mem_chainLengths_top.2 (B.len_pos hF.r_pos 0))
  have hmap := LowerIdentity.map_obs hF.ε_pos hF.ε_le hF.param hF.r_pos hch 0
  have hS : Measurable fun k => sqNorm (B.wbar F k) := Finset.measurable_fun_sum _ fun x _ => (hv.meas x).pow_const 2
  rw [← hmap, integrable_map_measure hS.aestronglyMeasurable hH.aemeasurable, integral_map hH.aemeasurable hS.aestronglyMeasurable]
  refine ⟨((hv.weight 0 ⟨le_rfl, hl⟩).1).mono' (hS.comp hH).aestronglyMeasurable (.of_forall fun ω => ?_), rfl⟩
  change ‖sqNorm (B.wbar F (H (B.len 0) ω))‖ ≤ _
  rw [Real.norm_of_nonneg (show 0 ≤ sqNorm (B.wbar F (H (B.len 0) ω)) from sum_nonneg fun _ _ => sq_nonneg _)]
  exact sum_le_sum fun x _ => le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (MovingWeights.one_le_rho hF.r_pos 0 _ x))

private theorem collect {Ξ T C₂ K : ℝ} (hΞ : 2 ≤ Ξ) (hC₂ : 0 ≤ C₂) (hK : 0 ≤ K) :
    333760 * (Ξ ^ T) ^ 7 * (Ξ ^ C₂ + K) ≤ Ξ ^ (2 * (333760 * (1 + K)) + 7 * T + C₂) := by
  have h0 : 0 < Ξ := two_pos.trans_le hΞ
  have h1 : 1 ≤ Ξ ^ C₂ := Real.one_le_rpow (one_le_two.trans hΞ) hC₂
  have h2 := MovingWeights.le_rpow_self hΞ (a := 333760 * (1 + K)) (by positivity)
  have h3 : (Ξ ^ T) ^ 7 = Ξ ^ (7 * T) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le, mul_comm]
    norm_num
  rw [h3, Real.rpow_add h0, Real.rpow_add h0]
  calc _ ≤ 333760 * Ξ ^ (7 * T) * ((1 + K) * Ξ ^ C₂) := mul_le_mul_of_nonneg_left (by nlinarith only [h1, hK]) (by positivity)
    _ = 333760 * (1 + K) * Ξ ^ (7 * T) * Ξ ^ C₂ := by ring
    _ ≤ _ := by gcongr

end LowerSquare

open _root_.Phi44Eps.Proofs.LowerSquare

/-- **Lemma 20.10, The square** (`l.lower.square`, line 8993), from the size of the square (e.lower.usize). -/
theorem lowerSquare_of (h : Phi44Eps.LowerSquareSize.Stmt) : Phi44Eps.LowerSquare.Stmt := by
  obtain ⟨K, hK, hslow⟩ := slow_mean
  filter_upwards [MovingWeights.eventually_facts, eventually_bounds h, lowerWeightsTruncated] with Cw h1 h2 h3 G
  refine ((h1 G).and ((h2 G).and (h3 G))).mono fun S _ h => ?_
  obtain ⟨⟨-, c, C, ε₁, hc, -, hε₁, h1⟩, ⟨T, hT, h2⟩, h3⟩ := h
  intro C₁
  obtain ⟨C₂, hC₂, h3⟩ := h3 C₁ 1 36
  refine ⟨2 * (333760 * (1 + K)) + 7 * T + C₂, by positivity, fun cΞ hcΞ => ?_⟩
  obtain ⟨e₂, he₂, h2⟩ := h2 cΞ hcΞ
  obtain ⟨e₃, he₃, h3⟩ := h3 cΞ hcΞ
  refine ⟨min ε₁ (min e₂ e₃), by positivity, fun B R hBc hB F 𝒩 hIn Ω _ P φ H hch => ?_⟩
  have hF := h1 B R (hB.mono (min_le_left _ _))
  obtain ⟨hb, hΞ⟩ := h2 B R hBc (hB.mono ((min_le_right _ _).trans (min_le_left _ _)))
  have hw := h3 B R hBc (hB.mono ((min_le_right _ _).trans (min_le_right _ _))) F 𝒩 hIn Ω P φ H hch
  have hΞ0 : 0 < B.Ξ := two_pos.trans_le hΞ
  have hg := hslow S G c C hc B R hF hΞ0 F C₁ 𝒩 hIn Ω P φ H hch
  obtain ⟨C₃, -, hA⟩ := hIn
  have hv := coeffBounds hF hA.trial hA.pos.le hK.le (Real.rpow_nonneg hΞ0.le C₂) hch hw hg
  have hl : 0 ≤ B.last := LowerIdentity.last_nonneg hF.ε_pos
  obtain ⟨m1, m2⟩ := mean_wbar hF hl hch hv
  obtain ⟨s1, s2⟩ := square_le hb hch hv (mul_nonneg (add_nonneg (Real.rpow_nonneg hΞ0.le C₂) hK.le) hA.pos.le)
  refine ⟨s1, m1, ?_⟩
  rw [← m2]
  refine s2.trans ?_
  calc _ = 333760 * (B.Ξ ^ T) ^ 7 * (B.Ξ ^ C₂ + K) * (B.ε ^ 2 * 𝒩) := by ring
    _ ≤ B.Ξ ^ (2 * (333760 * (1 + K)) + 7 * T + C₂) * (B.ε ^ 2 * 𝒩) := mul_le_mul_of_nonneg_right (collect hΞ hC₂.le hK.le) (mul_nonneg (sq_nonneg _) hA.pos.le)
    _ = _ := by ring

end Phi44Eps.Proofs
