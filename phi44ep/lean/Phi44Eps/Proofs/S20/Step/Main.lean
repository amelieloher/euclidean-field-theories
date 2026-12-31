module

public import Phi44Eps.Statements.S20.BlockStatement
import Phi44Eps.Proofs.S20.Identity.Main
import Phi44Eps.Proofs.S20.Step.Added
import Phi44Eps.Proofs.S20.Step.Data
import Phi44Eps.Proofs.S20.Step.Energy
import Phi44Eps.Proofs.S20.Step.Input
import Phi44Eps.Proofs.S20.Step.Slow
import Phi44Eps.Proofs.S20.Step.Spread
import Phi44Eps.Proofs.S20.Step.Weight
import Phi44Eps.Proofs.S9.ChainExists.Existence

/-!
# Proposition 20.4, one block of the lower bound

Paper `paper/phi44eps.tex`, `p.lower.block` (line 8754, proof lines 9271–9335). The five bounds are proved in `Energy`, `Weight`, `Slow`, `Spread`, `Added`. Here they are put together: `C₁ ≥ 2C`, `C₂ ≥ 2C' + 1`, then `c_Ξ` is small, `c` is the number of the
energy bound, and `ε` is so small that `𝒩⁺ ≥ ½ 𝒩`.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace LowerStep

open LowerIdentity MovingWeights

variable {B : LowerBlock} {S : StaticConstants} {G : GoodTorusConstants} {c C R C₁ C₂ C₀ C' 𝒩 : ℝ} {F : B.Fld → ℝ}

/-- `𝒩⁺ ≥ ½ 𝒩` for small `ε`. -/
private theorem half_le_nextBound (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hs : B.ε ≤ (4 * (|gammaTwo| + 1))⁻¹) (hN : 0 < 𝒩) (c : ℝ) : 1 / 2 * 𝒩 ≤ B.nextBound c 𝒩 := by
  have hK : (0 : ℝ) ≤ B.K := Nat.cast_nonneg _
  have h1 : B.ε * (B.K : ℝ) ≤ 2 := by
    calc _ ≤ B.ε * (2 * B.ε ^ (-(1 / 2) : ℝ)) := mul_le_mul_of_nonneg_left (K_le hε hε1) hε.le
      _ = 2 * B.ε ^ (1 / 2 : ℝ) := by
        rw [mul_left_comm, ← Real.rpow_one_add' hε.le (by norm_num)]
        norm_num
      _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left (Real.rpow_le_one hε.le (by linarith) (by norm_num)) two_pos.le
      _ = 2 := mul_one 2
  have hg : 0 < |gammaTwo| + 1 := by positivity
  have h2 : gammaTwo * B.ε ^ 2 * B.K ≤ 1 / 2 := by
    calc _ ≤ (|gammaTwo| + 1) * B.ε ^ 2 * B.K := by
          gcongr
          linarith [le_abs_self gammaTwo]
      _ = (|gammaTwo| + 1) * B.ε * (B.ε * B.K) := by ring
      _ ≤ (|gammaTwo| + 1) * (4 * (|gammaTwo| + 1))⁻¹ * 2 := by gcongr
      _ = _ := by
        field_simp
        norm_num
  have h3 : 0 ≤ B.ε ^ (2 + c) * (B.K : ℝ) := mul_nonneg (Real.rpow_nonneg hε.le _) hK
  exact mul_le_mul_of_nonneg_right (by linarith) hN.le

/-- The five bounds give the four bounds of Definition 20.3 for `F⁺`. -/
private theorem next_admissible (hF : Facts S G c C B R) (hΞ : 2 ≤ B.Ξ) (hs : B.ε ≤ (4 * (|gammaTwo| + 1))⁻¹) (h₁ : 2 * C₀ ≤ C₁) (h₁0 : 0 ≤ C₁) (h₂ : 2 * C' + 1 ≤ C₂) (hadm : B.IsAdmissible C₁ C₂ (-1) F 𝒩) {c' : ℝ}
    (energy : ∫ k, sqNorm (B.tilde B.last (B.next F) k) ∂B.obsLaw B.last ≤ B.nextBound c' 𝒩)
    (weight : ∫ k, ∑ x, B.ρ B.last k x * B.tilde B.last (B.next F) k x ^ 2 ∂B.obsLaw B.last ≤ C₀ * 𝒩)
    (slow : B.len B.K ^ 2 * ∫ k, B.sqGrad (B.tilde B.last (B.next F) k) ∂B.obsLaw B.last ≤ B.Ξ ^ (2 * C') * B.ε ^ 2 * 𝒩)
    (spread : ∫ k, ∑ x, ∑ y, (1 + torusNorm (x - y) / B.len B.last) * B.grad B.last (fun k' => B.tilde B.last (B.next F) k' x) k y ^ 2 ∂B.obsLaw B.last ≤ 1 / 2 * B.d B.last * 𝒩) :
    B.IsAdmissible C₁ C₂ B.last (B.next F) (B.nextBound c' 𝒩) := by
  have hε := hF.ε_pos
  have hε1 := hF.ε_le
  have hN := hadm.pos
  have hh := half_le_nextBound hε hε1 hs hN c'
  have hd := hF.d_pos B.last
  have hΞ0 : 0 < B.Ξ := two_pos.trans_le hΞ
  obtain ⟨Ω, _, P, φ, H, hch⟩ := observationChainExists.1 B.N B.ε B.g B.lam ⊤ 0 hε.le hε1 hF.param (isChainBase_top B.N)
  refine ⟨(blockIdentity B hε hε1 hF.param hF.r_pos F hadm.trial Ω P φ H hch).2.2.2.2.1, by linarith, energy, weight.trans ?_, ?_, spread.trans ?_⟩
  · calc C₀ * 𝒩 ≤ C₁ * (1 / 2 * 𝒩) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hh h₁0
  · have e : B.last + 1 = B.K := sub_add_cancel _ _
    rw [e]
    refine slow.trans ?_
    have h3 : 2 * B.Ξ ^ (2 * C') ≤ B.Ξ ^ C₂ := by
      calc _ ≤ B.Ξ * B.Ξ ^ (2 * C') := mul_le_mul_of_nonneg_right hΞ (Real.rpow_nonneg hΞ0.le _)
        _ = B.Ξ ^ (2 * C' + 1) := by rw [Real.rpow_add_one hΞ0.ne', mul_comm]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) h₂
    calc _ = 2 * B.Ξ ^ (2 * C') * B.ε ^ 2 * (1 / 2 * 𝒩) := by ring
      _ ≤ _ := by
        have := (Real.rpow_nonneg hΞ0.le C₂)
        gcongr
  · calc _ = B.d B.last * (1 / 2 * 𝒩) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh hd.le

end LowerStep

open LowerStep MovingWeights in
/-- **Proposition 20.4, One block** (`p.lower.block`, line 8754), from Lemmas 20.7 to 20.13. -/
theorem lowerBlockStep_of (h1 : Phi44Eps.LowerFluctuation.Stmt) (h2 : Phi44Eps.LowerResponse.Stmt) (h3 : Phi44Eps.LowerGain.Stmt) (h4 : Phi44Eps.LowerDerivatives.partCubic.Stmt)
    (h5 : Phi44Eps.LowerDerivatives.partCoefficient.Stmt) (h6 : Phi44Eps.LowerTermNorms.Stmt) : Phi44Eps.LowerBlockStep.Stmt := by
  filter_upwards [eventually_data h1 h2 h4 h5 h6, lowerBlockStepEnergy_of h1 h2 h3 h4 h5 h6, lowerBlockStepWeight_of h1 h2 h3 h4 h5 h6, lowerBlockStepSlow_of h1 h2 h3 h4 h5 h6,
    lowerBlockStepSpread_of h1 h2 h3 h4 h5 h6, lowerBlockStepAdded_of h1 h2 h3 h4 h5 h6] with Cw a0 a1 a2 a3 a4 a5 G
  refine ((((((a0 G).and (a1 G)).and (a2 G)).and (a3 G)).and (a4 G)).and (a5 G)).mono fun S _ h => ?_
  obtain ⟨⟨⟨⟨⟨⟨c, C, -, -, b0⟩, b1⟩, C₀, hC₀, b2⟩, b3⟩, b4⟩, b5⟩ := h
  filter_upwards [eventually_ge_atTop (2 * C₀)] with C₁ hC₁
  obtain ⟨A, -, b0⟩ := b0 C₁
  obtain ⟨C', -, b3⟩ := b3 C₁
  filter_upwards [eventually_ge_atTop (2 * C' + 1)] with C₂ hC₂
  filter_upwards [Ioo_mem_nhdsGT one_pos, eventually_input C₂, b1 C₁ C₂, b2 C₁ C₂, b4 C₁ C₂, b5 C₁ C₂] with cΞ hc ⟨e₁, he₁, s₁⟩ ⟨c', hc', d1⟩ d2 d4 d5
  refine ⟨c', hc', ?_⟩
  have d0 : ForBlocksWith S G cΞ fun B => (∃ R, Facts S G c C B R) ∧ 2 ≤ B.Ξ := by
    obtain ⟨e, he, h⟩ := b0 cΞ hc
    refine ⟨e, he, fun ε g R => ?_⟩
    obtain ⟨n₀, h⟩ := h ε g R
    exact ⟨n₀, fun B hBε hBg hBc hBn hB => ⟨⟨R, (h B hBε hBg hBc hBn hB).1⟩, (h B hBε hBg hBc hBn hB).2.1.two_le⟩⟩
  have d6 : ForBlocksWith S G cΞ fun B => B.ε < e₁ ∧ B.ε ≤ (4 * (|gammaTwo| + 1))⁻¹ ∧ B.cΞ = cΞ :=
    ⟨min e₁ (4 * (|gammaTwo| + 1))⁻¹, by positivity, fun ε g R => ⟨0, fun B _ _ hBc _ hB => ⟨hB.ε_lt.trans_le (min_le_left _ _), (hB.ε_lt.trans_le (min_le_right _ _)).le, hBc⟩⟩⟩
  obtain ⟨e, he, h⟩ := ((((((d0.and d1).and d2).and (b3 cΞ hc)).and d4).and d5).and d6)
  refine ⟨e, he, fun ε g R => ?_⟩
  obtain ⟨n₀, h⟩ := h ε g R
  refine ⟨n₀, fun B hBε hBg hBc hBn hB F 𝒩 hadm => ?_⟩
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨R', hF⟩, hΞ⟩, f1⟩, f2⟩, f3⟩, f4⟩, f5⟩, l1, l2, l3⟩ := h B hBε hBg hBc hBn hB
  exact ⟨next_admissible hF hΞ l2 hC₁ (by linarith) hC₂ hadm (f1 F 𝒩 hadm) (f2 F 𝒩 hadm) (f3 F 𝒩 ⟨C₂, s₁ B l3 hF.ε_pos l1, hadm⟩) (f4 F 𝒩 hadm), f5 F 𝒩 hadm⟩

end Phi44Eps.Proofs
