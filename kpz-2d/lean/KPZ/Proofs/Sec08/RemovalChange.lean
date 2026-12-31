module

import KPZ.Proofs.Common.BridgeSampling
public import KPZ.Statements.Sec08.Removal
import KPZ.Proofs.Sec08.RemovalChange.Independence
import KPZ.Proofs.Sec08.RemovalChange.Weights
import KPZ.Proofs.Sec08.RemovalChange.Freezing
import KPZ.Proofs.Sec08.RemovalChange.Finiteness
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Measurability.Mass
import KPZ.Proofs.Foundations.Measurability.Mean
import KPZ.Proofs.Foundations.Measurability.Sampled

/-!
# Change of the mass under one removal

See Lemma 8.5.
The ratio of masses changes the normalizing factor. Independence gives mean one for the
removed weight with the retained noise and path frozen. Finiteness after removal follows
from the uniform second moment of the removed weight.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

open Foundations.Measurability Foundations.Regional Removal

private theorem middleHalf_subset {a b : ℝ} (hab : a ≤ b) :
    middleHalf a b ⊆ Set.Icc a b :=
  Set.Icc_subset_Icc (by linarith) (by linarith)

/-- Change of sampled law for one removal. -/
public theorem removal_partChange : Removal.partChange.Stmt := by
  intro η d v l hd hv hdl Ω mΩ P _ ξ hξ I s t hst hI _ ν hν a b _ hab _ _ hind G hG
    hMfin _ A A' hA' hAA'
  let R := middleHalf a b
  let H := MeasurableSpace.comap (fun ω => ν ω) inferInstance ⊔ noiseSigma ξ (Rᶜ ×ˢ Set.univ)
  let C := noiseSigma ξ (R ×ˢ Set.univ)
  let _ : MeasurableSpace Ω := mΩ
  let K := bridgeKernel s t ∘ₖ ν
  let M := pathMass η d v ξ I s t ν G
  let N := pathMass η d v ξ (I \ R) s t ν G
  have hR : MeasurableSet R := measurableSet_Icc
  have hIR : MeasurableSet (I \ R) := hI.diff hR
  have hνH : Measurable[H] (fun ω => ν ω) := Measurable.of_comap_le le_sup_left
  have hH : H ≤ mΩ := sup_le ν.measurable.comap_le (noiseSigma_le hξ.toIsWhiteNoise)
  have hC : C ≤ mΩ := noiseSigma_le hξ.toIsWhiteNoise
  have hK : Measurable[H] (fun ω => K ω) := KPZ.measurable_bridgeKernel_comp ν s t hνH
  have hind' : Indep H C P :=
    indep_retained hξ.toIsWhiteNoise ν measurableSet_Icc hR (middleHalf_subset hab.le) hind
  obtain ⟨w₁, hw₁, -, he₁⟩ := slab_version hξ η hd hv.le hdl hst hIR
    (R := Rᶜ) (fun _ hx => hx.1.2) ν
  obtain ⟨w₂, hw₂, hp₂, he₂⟩ := slab_version hξ η hd hv.le hdl hst (hI.inter hR)
    (R := R) (fun _ hx => hx.1.2) ν
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hM : Measurable M := measurable_pathMass η hd hv.le hl hξ.measurable_uncurry hI s t ν hG
  have hN : Measurable N := measurable_pathMass η hd hv.le hl hξ.measurable_uncurry hIR s t ν hG
  let f₁ : Ω × Path → ℝ≥0∞ := fun p => G p.2 * w₁ (p.2, p.1)
  have hf₁ : Measurable[H.prod inferInstance] f₁ :=
    (hG.comp measurable_snd).mul
      (hw₁.comp (measurable_snd.prodMk (measurable_fst.mono le_rfl le_sup_right)))
  let N' : Ω → ℝ≥0∞ := fun ω => ∫⁻ X, f₁ (ω, X) ∂K ω
  have hN' : Measurable[H] N' :=
    Measurable.lintegral_kernel_prod_right' (κ := @kernelOn Ω Path mΩ _ H K hK) hf₁
  have heN : N =ᵐ[P] N' := by
    filter_upwards [he₁] with ω hω
    change pathMass η d v ξ (I \ R) s t ν G ω = N' ω
    rw [pathMass_eq_lintegral_comp η ξ (I \ R) s t ν (G := G)
      (KPZ.measurable_weight_section hξ.measurable_uncurry η hd hv.le hl hIR s t hG) ω]
    exact lintegral_congr_ae (hω.mono fun X hx => by dsimp [N', f₁]; rw [hx])
  let f : Ω × Path → ℝ≥0∞ := fun p => (N' p.1)⁻¹ * f₁ p
  have hf : Measurable[H.prod inferInstance] f := (hN'.comp measurable_fst).inv.mul hf₁
  have hAamb : MeasurableSet A' := KPZ.prod_mono_left hH _ hA'
  have hmean (X : Path) : (∫⁻ ω, w₂ (X, ω) ∂P) = 1 :=
    (lintegral_congr_ae (hp₂ X)).trans (lintegral_weight η hd hv.le hdl hξ.toIsWhiteNoise
      ((hI.inter hR).inter measurableSet_Icc)
      ((Metric.isBounded_Icc s t).subset Set.inter_subset_right).measure_lt_top X)
  have hfreeze :
      (∫⁻ p in A', f p * w₂ (p.2, p.1) ∂(P ⊗ₘ K)) =
        ∫⁻ p in A', f p ∂(P ⊗ₘ K) := by
    have he : A'.indicator (fun p => f p * w₂ (p.2, p.1)) =
        fun p => A'.indicator f p * w₂ (p.2, p.1) := by
      funext p
      by_cases hp : p ∈ A' <;> simp [hp]
    rw [← lintegral_indicator hAamb, ← lintegral_indicator hAamb f, he]
    exact KPZ.lintegral_compProd_mul_of_indep hH hC hind' K hK (hf.indicator hA') hw₂ hmean
  have hcut : (fun p : Ω × Path => (N p.1)⁻¹ *
        (G p.2 * ENNReal.ofReal (weight η d v ξ ((I \ R) ∩ Set.Icc s t) p.2 p.1))) =ᵐ[P ⊗ₘ K] f := by
    apply KPZ.ae_eq_compProd K (measurable_density η hd hv.le hl hξ.measurable_uncurry hIR s t ν hG)
      (hf.mono (KPZ.prod_mono_left hH) le_rfl)
    filter_upwards [heN, he₁] with ω hω hwω
    exact hwω.mono fun X hx => by dsimp only [f, f₁]; rw [← hω, hx]
  have hfull : (fun p : Ω × Path => (N p.1)⁻¹ *
        (G p.2 * ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) p.2 p.1))) =ᵐ[P ⊗ₘ K]
        fun p => f p * w₂ (p.2, p.1) := by
    apply KPZ.ae_eq_compProd K
      (((hN.comp measurable_fst).inv).mul
        ((measurable_factor η hd hv.le hl hξ.measurable_uncurry hI s t hG).comp measurable_swap))
      ((hf.mono (KPZ.prod_mono_left hH) le_rfl).mul
        ((hw₂.mono (KPZ.prod_mono_right hC) le_rfl).comp measurable_swap))
    filter_upwards [heN, he₁, he₂, weight_split hξ η hd hv.le hl hst hI hR ν]
      with ω hω h₁ h₂ hs
    filter_upwards [h₁, h₂, hs] with X hx₁ hx₂ hx
    change (N ω)⁻¹ * (G X * ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) X ω)) =
      (N' ω)⁻¹ * (G X * w₁ (X, ω)) * w₂ (X, ω)
    rw [← hω, hx₁, hx₂, hx]
    ring
  unfold pathSampledLaw
  rw [measure_congr ((withDensity_absolutelyContinuous _ _).ae_eq hAA'),
    Measure.restrict_congr_set ((withDensity_absolutelyContinuous _ _).ae_eq hAA'),
    withDensity_apply _ hAamb]
  have hwfull : Measurable (fun p : Ω × Path =>
      G p.2 * ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) p.2 p.1)) :=
    (measurable_factor η hd hv.le hl hξ.measurable_uncurry hI s t hG).comp measurable_swap
  rw [KPZ.setLIntegral_mass_ratio (K := K) hM hN hMfin hwfull hAamb]
  exact (lintegral_congr_ae (ae_restrict_of_ae hcut)).trans
    (hfreeze.symm.trans (lintegral_congr_ae (ae_restrict_of_ae hfull)).symm)

/-- Positivity and finiteness of the retained mass. -/
public theorem removal_massAfter : Removal.massAfter.Stmt := by
  intro η d v l hd hv hdl Ω mΩ P _ ξ hξ I s t hst hI _ ν hν a b _ hab _ hind G hG hfin
  let R := middleHalf a b
  let H := MeasurableSpace.comap (fun ω => ν ω) inferInstance ⊔ noiseSigma ξ (Rᶜ ×ˢ Set.univ)
  let C := noiseSigma ξ (R ×ˢ Set.univ)
  let _ : MeasurableSpace Ω := mΩ
  let K := bridgeKernel s t ∘ₖ ν
  have hR : MeasurableSet R := measurableSet_Icc
  have hIR : MeasurableSet (I \ R) := hI.diff hR
  have hνH : Measurable[H] (fun ω => ν ω) := Measurable.of_comap_le le_sup_left
  have hH : H ≤ mΩ := sup_le ν.measurable.comap_le (noiseSigma_le hξ.toIsWhiteNoise)
  have hC : C ≤ mΩ := noiseSigma_le hξ.toIsWhiteNoise
  have hK : Measurable[H] (fun ω => K ω) := KPZ.measurable_bridgeKernel_comp ν s t hνH
  have hind' : Indep H C P :=
    indep_retained hξ.toIsWhiteNoise ν measurableSet_Icc hR (middleHalf_subset hab.le) hind
  obtain ⟨w₁, hw₁, -, he₁⟩ := slab_version hξ η hd hv.le hdl hst hIR
    (R := Rᶜ) (fun _ hx => hx.1.2) ν
  obtain ⟨w₂, hw₂, hp₂, he₂⟩ := slab_version hξ η hd hv.le hdl hst (hI.inter hR)
    (R := R) (fun _ hx => hx.1.2) ν
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  let f : Ω × Path → ℝ≥0∞ := fun p => G p.2 * w₁ (p.2, p.1)
  have hf : Measurable[H.prod inferInstance] f :=
    (hG.comp measurable_snd).mul
      (hw₁.comp (measurable_snd.prodMk (measurable_fst.mono le_rfl le_sup_right)))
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

end KPZ
