module

public import SigmaModel.Proofs.Step.WindowRetained.RegionalNoiseInput

/-! Full and exceptional moments of the regional scale, LowWindowRetainedBound, L2028–L2034. -/

public section

namespace SigmaModel.WindowRetained

open Classical MeasureTheory

theorem regional_full_moment (q : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {n : ℕ} (X₀ : StepData) (Y : Lattice) (K U : ℝ),
      1 ≤ K → 1 ≤ U → X₀.IsNormal → RegionalNoiseInput (n := n) X₀ Y K →
      let XR := X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
      let BR := paddedRegion XR Y
      Integrable (fun z => regionalScale (n := n) X₀ Y U K z^q) (XR.noise n BR ∅) ∧
      (∫ z, regionalScale (n := n) X₀ Y U K z^q ∂XR.noise n BR ∅) ≤
        (U^q*C*(noiseVolumeConstant n K)^q*(1+Real.sqrt K)^q)*
          X₀.big^(64*q+4*q)*X₀.b^q := by
  obtain ⟨C,hC,h⟩ := full_polynomial_envelope q (64*q) q
  refine ⟨C,hC,?_⟩
  intro n X₀ Y K U hK hU hX G XR BR
  have H := h XR BR K (noiseVolumeConstant n K) (U^q) (zero_le_one.trans hK)
    (noise_volume_one n K) (pow_nonneg (zero_le_one.trans hU) q)
    hX.big hX.strength G.psd G.diag G.card
  simpa only [regional_scale_power,show XR.big = X₀.big from rfl,
    show XR.b = X₀.b from rfl] using H

theorem regional_exceptional_moment (q : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {n : ℕ} (X₀ : StepData) (Y : Lattice) (K U J₀ : ℝ) (s : ℕ),
      0 < n → 1 ≤ K → 1 ≤ U → 1 ≤ J₀ → 8*(n:ℝ)*K*calmConstant n K ≤ J₀ →
      (calmConstant n K)^2 ≤ J₀ →
      U^q*C*(noiseVolumeConstant n K)^(q+1)*(1+Real.sqrt K)^q ≤ J₀ →
      64*q+4*(q+1) ≤ s → q ≤ s → 3 ≤ s → X₀.IsLarge s J₀ →
      RegionalNoiseInput (n := n) X₀ Y K →
      let XR := X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
      let BR := paddedRegion XR Y
      ExceptionalJetBudget XR BR (calmConstant n K)
        (fun z => regionalScale (n := n) X₀ Y U K z^q) := by
  obtain ⟨C,hC,h⟩ := exceptional_polynomial q (64*q) q
  refine ⟨C,hC,?_⟩
  intro n X₀ Y K U J₀ s hn hK hU hJ hJ₁ hJ₂ hJ₃ hs hs' hs'' hX G XR BR
  let I := XR.free BR ∅ × Fin n
  let cov : Matrix I I ℝ := Matrix.kronecker (XR.matC BR ∅) 1
  have hcalm : 1 ≤ calmConstant n K := by
    unfold calmConstant
    exact one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) hK
  have hcalm' : 8*(n:ℝ)*K ≤ calmConstant n K := by
    unfold calmConstant
    exact mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans hK)
  have he := h XR BR (calmConstant n K) K J₀ (U^q) (noiseVolumeConstant n K) s hn hcalm
    (zero_lt_one.trans_le hK) hcalm' hJ₁ hJ₂ hJ (pow_nonneg (zero_le_one.trans hU) _)
    (noise_volume_one n K) hJ₃ hs hs' hs'' hX G.psd G.diag G.card
  refine ⟨fun z => by unfold regionalScale; positivity [hX.normal.big,hX.normal.strength],?_,?_⟩
  · simp only [regional_scale_power]
    exact (Bg.Homotopy.gaussian_power_integrable (0 : I → ℝ) cov q).const_mul _
  · simpa only [regional_scale_power,show XR.big = X₀.big from rfl,
      show XR.b = X₀.b from rfl] using he

end SigmaModel.WindowRetained

