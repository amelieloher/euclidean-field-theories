module

public import SigmaModel.Proofs.Spin.SameAncestor.ConditionalL2

/-! L3729–L3738: the common-centre companion variance controls the
cross term with the L² remainder. -/

public section

namespace SigmaModel.SpinSameAncestor

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The complete common-centre error follows from the companion covariance
estimate, its leading variance bound and the prediction remainder norm. -/
theorem assemble_signed_variance {S T E : Type}
    [MeasurableSpace S] [MeasurableSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μ : Measure S) [IsProbabilityMeasure μ] (κ : Kernel S T) [IsMarkovKernel κ]
    (G N : S × T → E) (hG : MemLp G 2 (μ ⊗ₘ κ)) (hN : MemLp N 2 (μ ⊗ₘ κ))
    (g δ K lead : ℝ) (hg : 0 ≤ g) (hg₁ : g ≤ 1) (hδ : 0 ≤ δ)
    (hK : 1 ≤ K) (hδK : δ ≤ K)
    (hLead : lead ≤ K*g^2*δ^2)
    (hComp : |(∫ s, spinContractedCovariance (κ s) (fun t => G (s,t))
      (fun t => G (s,t)) ∂μ)-lead| ≤ K*(g^4*δ^2+g^5))
    (hRem : eLpNorm N 2 (μ ⊗ₘ κ) ≤ ENNReal.ofReal (K*g^3)) :
    |(∫ s, spinContractedCovariance (κ s) (fun t => G (s,t)+N (s,t))
      (fun t => G (s,t)+N (s,t)) ∂μ)-lead| ≤
        (25*K^2)*(g^4*δ+g^5) := by
  let b := 2*K*(g*δ+g^2)
  let a := K*g^3
  have hV : (∫ s, spinContractedCovariance (κ s) (fun t => G (s,t))
      (fun t => G (s,t)) ∂μ) ≤ b^2 := by
    have h₄ : g^4 ≤ g^2 := pow_le_pow_of_le_one hg hg₁ (by decide)
    have h₅ : g^5 ≤ g^4 := pow_le_pow_of_le_one hg hg₁ (by decide)
    have h₆ := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ K*δ^2 by positivity)
    have h₇ := mul_le_mul_of_nonneg_left h₅ (show 0 ≤ K by positivity)
    have h₈ : K ≤ K^2 := le_self_pow₀ hK (by decide)
    have h₉ := mul_le_mul_of_nonneg_right h₈ (show 0 ≤ g^2*δ^2 by positivity)
    have h₁₀ := mul_le_mul_of_nonneg_right h₈ (show 0 ≤ g^4 by positivity)
    have hc := (le_abs_self _).trans hComp
    dsimp [b]
    nlinarith only [hLead,hc,h₆,h₇,h₉,h₁₀,
      show 0 ≤ K^2*g^2*δ^2 by positivity,show 0 ≤ K^2*g^4 by positivity,
      show 0 ≤ K^2*g^3*δ by positivity]
  have h := conditional_variance_perturbation_centered μ κ hG hN (a := a) (b := b)
    (by dsimp [a]; positivity) (by dsimp [b]; positivity) hRem hV
  let v := ∫ s, spinContractedCovariance (κ s) (fun t => G (s,t))
    (fun t => G (s,t)) ∂μ
  let w := ∫ s, spinContractedCovariance (κ s) (fun t => G (s,t)+N (s,t))
    (fun t => G (s,t)+N (s,t)) ∂μ
  change |w-lead| ≤ _
  rw [show w-lead = (w-v)+(v-lead) by ring]
  refine (abs_add_le _ _).trans ((add_le_add h hComp).trans ?_)
  have hδ₂ := mul_le_mul_of_nonneg_left hδK hδ
  have hδ₃ := mul_le_mul_of_nonneg_left hδ₂ (show 0 ≤ K*g^4 by positivity)
  have h₆ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hg hg₁ (by decide : 5 ≤ 6))
    (show 0 ≤ K^2 by positivity)
  have hK₂ := mul_le_mul_of_nonneg_right (le_self_pow₀ hK (by decide : 2 ≠ 0))
    (show 0 ≤ g^5 by positivity)
  dsimp [a,b]
  nlinarith only [hδ₃,h₆,hK₂,show 0 ≤ K^2*g^4*δ by positivity,
    show 0 ≤ K^2*g^5 by positivity]

end SigmaModel.SpinSameAncestor
