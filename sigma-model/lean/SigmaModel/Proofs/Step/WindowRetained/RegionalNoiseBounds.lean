module

public import SigmaModel.Proofs.Step.WindowRetained.RegionalNoiseMoments

/-! Joint uniform Gaussian budgets for the retained window,
LowWindowRetainedBound, L2028–L2060. -/

public section

namespace SigmaModel.WindowRetained

open Classical MeasureTheory

theorem regional_noise_bounds (n : ℕ) (hn : 0 < n) (U : ℝ → ℝ)
    (hU : ∀ K ≥ 1, 1 ≤ U K) :
    ∃ M N J : ℝ → ℝ,
      (∀ K ≥ 1, 0 ≤ M K ∧ 0 ≤ N K ∧ 100 ≤ J K) ∧
      ∀ (X₀ : StepData) (K J₀ : ℝ) (s : ℕ), 1 ≤ K → J K ≤ J₀ →
        81600684 ≤ s → X₀.IsLarge s J₀ →
        RetainedBasic n X₀ K → PlaneGaussianInputs n X₀ K →
        ∀ Y, RegionalNoiseBounds (n := n) X₀ Y (U K) K (M K) (N K) := by
  obtain ⟨C₁,hC₁,h₁⟩ := regional_full_moment 600000
  obtain ⟨C₂,hC₂,h₂⟩ := regional_full_moment 1200000
  obtain ⟨C₃,_hC₃,h₃⟩ := regional_exceptional_moment 1200010
  let D := noiseVolumeConstant n
  let M (K : ℝ) := (U K)^600000*C₁*(D K)^600000*(1+Real.sqrt K)^600000
  let N (K : ℝ) := (U K)^1200000*C₂*(D K)^1200000*(1+Real.sqrt K)^1200000
  let Jc (K : ℝ) := max (max 100 (8*(n:ℝ)*K*calmConstant n K))
    (max ((calmConstant n K)^2) ((U K)^1200010*C₃*(D K)^1200011*(1+Real.sqrt K)^1200010))
  have hJ (K : ℝ) : 100 ≤ Jc K := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨M,N,Jc,fun K hK => ⟨by dsimp only [M]; positivity [hU K hK,noise_volume_one n K],
    by dsimp only [N]; positivity [hU K hK,noise_volume_one n K],hJ K⟩,?_⟩
  intro X₀ K J₀ s hK hJK hs hX hb hG Y
  have hJ₀ := (hJ K).trans hJK
  have G := regional_noise_input X₀ Y hK ((by norm_num : (1:ℝ) ≤ 100).trans hJ₀) hX hb hG
  have H₁ := h₁ X₀ Y K (U K) hK (hU K hK) hX.normal G
  have H₂ := h₂ X₀ Y K (U K) hK (hU K hK) hX.normal G
  let XR := X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
  let BR := paddedRegion XR Y
  have hsq : (fun z : XR.free BR ∅ × Fin n → ℝ => (regionalScale X₀ Y (U K) K z^600000)^2) =
      fun z => regionalScale X₀ Y (U K) K z^1200000 := by
    funext z
    exact (pow_mul _ 600000 2).symm
  have he := h₃ X₀ Y K (U K) J₀ s hn hK (hU K hK)
    ((by norm_num : (1:ℝ) ≤ 100).trans hJ₀)
    ((le_max_right _ _).trans ((le_max_left _ _).trans hJK))
    ((le_max_left _ _).trans ((le_max_right _ _).trans hJK))
    ((le_max_right _ _).trans ((le_max_right _ _).trans hJK))
    (by omega) (by omega) (by omega) hX G
  refine ⟨H₁.1,?_,H₁.2,?_,he⟩
  · rw [hsq]
    exact H₂.1
  · change (∫ z, (fun z => (regionalScale X₀ Y (U K) K z^600000)^2) z ∂_) ≤ _
    rw [hsq]
    exact H₂.2

end SigmaModel.WindowRetained

