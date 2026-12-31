module

public import KPZ.Proofs.Sec08.RemovalRatio.State
import KPZ.Proofs.Sec08.RemovalChange.Weights
import KPZ.Proofs.Foundations.Measurability.Mass
import KPZ.Proofs.Foundations.Measurability.Bridge

/-!
# Updating the revealed path kernel

The new normalizer is the ratio of the two masses. The new path law is obtained
by applying the fresh weights to the old one (Steps 2 and 4 of the proof of Lemma 8.5).
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Removal

private theorem reweight_twice {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f g h : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (he : h =ᵐ[μ] fun x => f x * g x) {N M : ℝ≥0∞}
    (hN : N = ∫⁻ x, f x ∂μ) (hM : M = ∫⁻ x, h x ∂μ)
    (hN0 : N ≠ 0) (hNt : N ≠ ⊤) (hM0 : M ≠ 0) (hMt : M ≠ ⊤) :
    (∫⁻ x, g x ∂reweightedLaw μ f) = M / N ∧
      reweightedLaw (reweightedLaw μ f) g = reweightedLaw μ h := by
  let Q := M / N
  have hQ0 : Q ≠ 0 := (ENNReal.div_pos hM0 hNt).ne'
  have hQt : Q ≠ ⊤ := ENNReal.div_ne_top hMt hN0
  have hMq : ∫⁻ x, g x ∂reweightedLaw μ f = Q := by
    rw [reweightedLaw_lintegral μ hf N hN hN0 hNt hg]
    change _ = M / N
    rw [hM, lintegral_congr_ae he]
  refine ⟨hMq, ?_⟩
  have hf' : reweightedLaw μ f = N⁻¹ • μ.withDensity f := by
    dsimp only [reweightedLaw]
    rw [← hN, ite_eq_right (not_or_intro hN0 hNt)]
  have hh' : reweightedLaw μ h = M⁻¹ • μ.withDensity h := by
    dsimp only [reweightedLaw]
    rw [← hM, ite_eq_right (not_or_intro hM0 hMt)]
  have hnew : reweightedLaw (reweightedLaw μ f) g =
      Q⁻¹ • (reweightedLaw μ f).withDensity g := by
    let A := reweightedLaw μ f
    change (ite ((∫⁻ x, g x ∂A) = 0 ∨ (∫⁻ x, g x ∂A) = ⊤) A
      ((∫⁻ x, g x ∂A)⁻¹ • A.withDensity g)) = Q⁻¹ • A.withDensity g
    change (∫⁻ x, g x ∂A) = Q at hMq
    rw [hMq, ite_eq_right (not_or_intro hQ0 hQt)]
  rw [hnew, hf', hh', withDensity_smul_measure, ← withDensity_mul μ hf hg, ← smul_assoc, smul_eq_mul]
  have hW : μ.withDensity (f * g) = μ.withDensity h := (withDensity_congr_ae he).symm
  rw [hW]
  congr 1
  apply inv_injective
  rw [ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.2 hQt)) (Or.inl (ENNReal.inv_ne_top.2 hQ0)),
    inv_inv, inv_inv]
  simpa only [inv_inv, Q] using (ENNReal.div_mul_cancel (b := M) hN0 hNt)

/-- Apply the regional version of the fresh weight to go from one retained law
to the next. The empty inner interval gives the final mass ratio as well. -/
public theorem ratio_transition {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) (η : Mollifier) {d v : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    {s t : ℝ} (hst : s < t) {I R S : Set ℝ}
    (hI : MeasurableSet I) (hR : MeasurableSet R) (hS : MeasurableSet S) (hSR : S ⊆ R)
    (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν]
    {G : Path → ℝ≥0∞} (hG : Measurable G)
    {W : Path × Ω → ℝ≥0∞} (hW : Measurable W)
    (hWae : ∀ᵐ ω ∂P, ∀ᵐ X ∂(bridgeKernel s t ∘ₖ ν) ω,
      W (X, ω) = ENNReal.ofReal (weight η d v ξ ((I ∩ (R \ S)) ∩ Set.Icc s t) X ω))
    (hN : ∀ᵐ ω ∂P, pathMass η d v ξ (I \ R) s t ν G ω ≠ 0 ∧
      pathMass η d v ξ (I \ R) s t ν G ω ≠ ⊤)
    (hM : ∀ᵐ ω ∂P, pathMass η d v ξ (I \ S) s t ν G ω ≠ 0 ∧
      pathMass η d v ξ (I \ S) s t ν G ω ≠ ⊤) :
    ∀ᵐ ω ∂P,
      let μ := (bridgeKernel s t ∘ₖ ν) ω
      let f (X : Path) := G X * ENNReal.ofReal (weight η d v ξ ((I \ R) ∩ Set.Icc s t) X ω)
      let h (X : Path) := G X * ENNReal.ofReal (weight η d v ξ ((I \ S) ∩ Set.Icc s t) X ω)
      (∫⁻ X, W (X, ω) ∂reweightedLaw μ f) =
        pathMass η d v ξ (I \ S) s t ν G ω / pathMass η d v ξ (I \ R) s t ν G ω ∧
      reweightedLaw (reweightedLaw μ f) (fun X => W (X, ω)) = reweightedLaw μ h := by
  have h₁ : (I \ S) \ R = I \ R := by
    ext x
    simp only [Set.mem_sdiff]
    tauto
  have h₂ : (I \ S) ∩ R = I ∩ (R \ S) := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hs := weight_split hξ η hd hv hl hst (hI.diff hS) hR ν
  rw [h₁, h₂] at hs
  filter_upwards [hWae, hN, hM, hs] with ω hω hNω hMω hsplit
  let f (X : Path) := G X * ENNReal.ofReal (weight η d v ξ ((I \ R) ∩ Set.Icc s t) X ω)
  let h (X : Path) := G X * ENNReal.ofReal (weight η d v ξ ((I \ S) ∩ Set.Icc s t) X ω)
  have he : h =ᵐ[(bridgeKernel s t ∘ₖ ν) ω] fun X => f X * W (X, ω) := by
    filter_upwards [hω, hsplit] with X hw hs
    dsimp only [h, f]
    rw [hw, hs, mul_assoc]
  have hf : Measurable f := (Foundations.Measurability.measurable_factor η hd hv hl
    hξ.measurable_uncurry (hI.diff hR) s t hG).comp measurable_prodMk_right
  have hg : Measurable (fun X => W (X, ω)) := hW.comp measurable_prodMk_right
  exact reweight_twice _ hf hg he
    (ratio_pathMass_eq hξ.measurable_uncurry η hd hv hl (hI.diff hR) ν hG ω)
    (ratio_pathMass_eq hξ.measurable_uncurry η hd hv hl (hI.diff hS) ν hG ω)
    hNω.1 hNω.2 hMω.1 hMω.2

end KPZ.Removal
