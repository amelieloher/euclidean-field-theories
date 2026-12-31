module

import KPZ.Proofs.Common.BridgeSampling
public import KPZ.Statements.Sec08.Removal
import KPZ.Proofs.Sec08.RemovalChange.Freezing
import KPZ.Proofs.Sec08.RemovalChange.Finiteness
import KPZ.Proofs.Sec08.RemovalChange.Weights
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Measurability.Mass
import KPZ.Proofs.Foundations.Measurability.Mean

/-!
# Finiteness of the masses throughout the reveal

The finiteness argument for one removal applies to each intermediate
subinterval with the independence supplied by the reveal. This is the finiteness
step in Step 1 of the proof of Lemma 8.5.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Removal

open Foundations.Measurability Foundations.Regional

/-- Exterior reweighting on a deterministic region retains a positive finite mass. -/
public theorem ratio_mass_retained {Ω : Type} [mΩ : MeasurableSpace Ω]
    {l : ℝ≥0∞} {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) (η : Mollifier) {d v : ℝ}
    (hd : 0 < d) (hv : 0 < v) (hdl : ENNReal.ofReal d ≤ l)
    {s t : ℝ} (hst : s < t) {I R : Set ℝ} (hI : MeasurableSet I) (hR : MeasurableSet R)
    (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν]
    {H : MeasurableSpace Ω} (hH : H ≤ mΩ) (hνH : Measurable[H] (fun ω => ν ω))
    (hExt : noiseSigma ξ (Rᶜ ×ˢ Set.univ) ≤ H)
    (hind' : Indep H (noiseSigma ξ (R ×ˢ Set.univ)) P)
    {G : Path → ℝ≥0∞} (hG : Measurable G)
    (hfin : ∀ᵐ ω ∂P, @pathMass η d v l Ω mΩ ξ I s t ν G ω ≠ 0 ∧ @pathMass η d v l Ω mΩ ξ I s t ν G ω ≠ ⊤) :
    ∀ᵐ ω ∂P, @pathMass η d v l Ω mΩ ξ (I \ R) s t ν G ω ≠ 0 ∧
      @pathMass η d v l Ω mΩ ξ (I \ R) s t ν G ω ≠ ⊤ := by
  let C := noiseSigma ξ (R ×ˢ Set.univ)
  let _ : MeasurableSpace Ω := mΩ
  let K := bridgeKernel s t ∘ₖ ν
  have hIR : MeasurableSet (I \ R) := hI.diff hR
  have hC : C ≤ mΩ := noiseSigma_le hξ.toIsWhiteNoise
  have hK : Measurable[H] (fun ω => K ω) := KPZ.measurable_bridgeKernel_comp ν s t hνH
  obtain ⟨w₁, hw₁, -, he₁⟩ := slab_version hξ η hd hv.le hdl hst hIR
    (R := Rᶜ) (fun _ hx => hx.1.2) ν
  obtain ⟨w₂, hw₂, hp₂, he₂⟩ := slab_version hξ η hd hv.le hdl hst (hI.inter hR)
    (R := R) (fun _ hx => hx.1.2) ν
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  let f : Ω × Path → ℝ≥0∞ := fun p => G p.2 * w₁ (p.2, p.1)
  have hf : Measurable[H.prod inferInstance] f :=
    (hG.comp measurable_snd).mul
      (hw₁.comp (measurable_snd.prodMk (measurable_fst.mono le_rfl hExt)))
  let F : Ω × Ω → ℝ≥0∞ := fun p => ∫⁻ X, f (p.1, X) * w₂ (X, p.2) ∂K p.1
  have hF : Measurable[H.prod C] F :=
    measurable_split_integral (@kernelOn Ω Path mΩ _ H K hK) hf hw₂
  have hmass (J : Set ℝ) (hJ : MeasurableSet J) (ω : Ω) :
      pathMass η d v ξ J s t ν G ω = ∫⁻ X, G X *
        ENNReal.ofReal (weight η d v ξ (J ∩ Set.Icc s t) X ω) ∂K ω :=
    pathMass_eq_lintegral_comp η ξ J s t ν (G := G)
      (KPZ.measurable_weight_section hξ.measurable_uncurry η hd hv.le hl hJ s t hG) ω
  have hdiag : ∀ᵐ ω ∂P, F (ω, ω) ≠ ⊤ := by
    filter_upwards [hfin, he₁, he₂, weight_split hξ η hd hv.le hl hst hI hR ν]
      with ω hω h₁ h₂ hs
    have he : F (ω, ω) = pathMass η d v ξ I s t ν G ω := by
      rw [hmass I hI ω]
      apply lintegral_congr_ae
      filter_upwards [h₁, h₂, hs] with X hx₁ hx₂ hx
      dsimp only [f]
      rw [hx₁, hx₂, hx, mul_assoc]
    exact he.trans_ne hω.2
  have hsep : ∀ᵐ ω ∂P, ∀ᵐ ω' ∂P, F (ω, ω') ≠ ⊤ :=
    ae_split_of_ae_diagonal hH hC hind' (measurableSet_eq_fun hF measurable_const).compl hdiag
  let J := (I ∩ R) ∩ Set.Icc s t
  have hJ : MeasurableSet J := (hI.inter hR).inter measurableSet_Icc
  have hJf : volume J < ⊤ :=
    ((Metric.isBounded_Icc s t).subset Set.inter_subset_right).measure_lt_top
  have hmean (X : Path) : (∫⁻ ω, w₂ (X, ω) ∂P) = 1 :=
    (lintegral_congr_ae (hp₂ X)).trans
      (lintegral_weight η hd hv.le hdl hξ.toIsWhiteNoise hJ hJf X)
  let B := ENNReal.ofReal (Real.exp (∫ _ in J, periodize l (pairPotential η d v) 0))
  have hB (X : Path) : (∫⁻ ω, w₂ (X, ω) ^ 2 ∂P) ≤ B := by
    rw [lintegral_congr_ae ((hp₂ X).mono fun _ he => congrArg (· ^ (2 : ℕ)) he)]
    exact (lintegral_weight_sq hξ.toIsWhiteNoise η hd hv.le hdl hJ hJf X).le
  filter_upwards [hfin, hsep, he₁] with ω hω hsepω h₁
  refine ⟨fun hz => hω.1 ((KPZ.pathMass_eq_zero_iff hξ.measurable_uncurry η hd hv.le hl hI s t ν hG
    ω).2
    ((KPZ.pathMass_eq_zero_iff hξ.measurable_uncurry η hd hv.le hl hIR s t ν hG ω).1 hz)), ?_⟩
  have hN : pathMass η d v ξ (I \ R) s t ν G ω = ∫⁻ X, f (ω, X) ∂K ω := by
    rw [hmass _ hIR ω]
    exact lintegral_congr_ae (h₁.mono fun X hx => by dsimp only [f]; rw [hx])
  rw [hN]
  exact finite_mass_of_reweight (K ω) ((hf.mono (KPZ.prod_mono_left hH) le_rfl).comp
    measurable_prodMk_left) (hw₂.mono (KPZ.prod_mono_right hC) le_rfl) hmean
    ENNReal.ofReal_ne_top hB hsepω

end KPZ.Removal
