module

public import KPZ.Statements.Foundations.FlowLaw
public import KPZ.Statements.Foundations.Kernel
import KPZ.Proofs.Foundations.Flow.Future.Freeze
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.Probability.Freezing
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Conditional variance at the initial height

Freeze the first and second moments of the adapted flow. The nonnegative
freezing identity for the square also gives square integrability on almost
every section, so the frozen variance is given by the difference of moments.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace KPZ.Foundations

private theorem condExp_frozen {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : MeasurableSpace Ω} (hM : M ≤ mΩ)
    {H : Ω → Height} (hH : Measurable[mΩ] H) (hi : Indep (MeasurableSpace.comap H inferInstance) M P)
    {F : Height × Ω → ℝ} (hF : Measurable[(inferInstance : MeasurableSpace Height).prod M] F)
    {X : Ω → ℝ} (hX : Integrable X P) (he : X =ᵐ[P] fun ω => F (H ω, ω)) :
    condExp (MeasurableSpace.comap H inferInstance) P X =ᵐ[P]
      fun ω => ∫ z, F (H ω, z) ∂P := by
  let : MeasurableSpace Ω := mΩ
  let A := MeasurableSpace.comap H (inferInstance : MeasurableSpace Height)
  have hid : @Measurable Ω Ω mΩ M id := measurable_id'' hM
  have hh : Measurable[A] H := Measurable.of_comap_le le_rfl
  have hf : Measurable[A.prod M] (fun p : Ω × Ω => F (H p.1, p.2)) := by
    let : MeasurableSpace Ω := M
    exact hF.comp ((hh.comp (@measurable_fst Ω Ω A M)).prodMk measurable_snd)
  have hfreeze := (@freezing Ω Ω mΩ M P _ id hid (@Measure.map Ω Ω mΩ M id P) rfl
    A (@Measurable.comap_le Ω Height mΩ inferInstance H hH) (by simpa only [MeasurableSpace.comap_id] using hi)).2 _ hf (hX.congr he)
  refine (condExp_congr_ae he).trans (hfreeze.trans (Eventually.of_forall fun ω => ?_))
  let : MeasurableSpace Ω := M
  exact @integral_map_of_stronglyMeasurable Ω ℝ _ _ mΩ P Ω M id hid (fun z => F (H ω, z))
    (hF.comp (measurable_prodMk_left (x := H ω))).stronglyMeasurable

public theorem condVarianceLaw_of (h : FlowBasic.Stmt) : CondVarianceLaw.Stmt := by
  intro η d v l hd hv hdl hl Ω mΩ P _ ξ hξ H hH hper hi t ht Φ hΦ hLp
  let M := noiseSigma ξ (Set.Ici 0 ×ˢ Set.univ)
  let : MeasurableSpace Ω := mΩ
  have hM : M ≤ mΩ := Regional.noiseSigma_le hξ.toIsWhiteNoise
  have hb := h η d v l hd hv hdl hl Ω P ξ hξ 0 t ht
  obtain ⟨ψ, hψ, he⟩ := hb.2.1
  let F : Height × Ω → ℝ := fun p => Φ (ψ ((t, p.1), p.2))
  have hF : Measurable[(inferInstance : MeasurableSpace Height).prod M] F := by
    let : MeasurableSpace Ω := M
    have hle : noiseSigma ξ (Set.Icc 0 t ×ˢ Set.univ) ≤ M :=
      Regional.noiseSigma_mono (Set.prod_mono Set.Icc_subset_Ici_self Set.Subset.rfl)
    exact hΦ.comp (hψ.comp ((measurable_const.prodMk measurable_fst).prodMk
      (measurable_snd.mono le_rfl hle)))
  let Y : Height × Ω → ℝ := fun p => Φ (flow η d v ξ 0 t p.1 p.2)
  have hY : Measurable Y := hΦ.comp hb.1
  have hdiag : (fun ω => Y (H ω, ω)) =ᵐ[P] fun ω => F (H ω, ω) := by
    filter_upwards [he t ⟨ht, le_rfl⟩, hper] with ω hω hp
    exact congrArg Φ (hω _ hp)
  have hce := @condExp_frozen Ω mΩ P _ M hM H hH hi _ hF _ (hLp.integrable one_le_two) hdiag
  have hce₂ := @condExp_frozen Ω mΩ P _ M hM H hH hi _ (hF.pow_const 2) _ hLp.integrable_sq
    (hdiag.mono fun ω hw => congrArg (· ^ (2 : ℕ)) hw)
  have hfinite : ∫⁻ h₀, ∫⁻ z, ENNReal.ofReal (Y (h₀, z) ^ 2) ∂P ∂(P.map H) < ⊤ := by
    let ξ₁ : Fin 1 → NoiseSpace l → Ω → ℝ := fun _ => ξ
    have hi₁ : Indep (MeasurableSpace.comap H inferInstance)
        (⨆ i, noiseSigma (ξ₁ i) (Set.Ici 0 ×ˢ Set.univ)) P := by
      simpa only [ξ₁, iSup_const] using hi
    have hΦ₁ : Measurable (fun p : Height × (Fin 1 → Fin 1 → Height) =>
        ENNReal.ofReal (Φ (p.2 0 0) ^ 2)) :=
      ENNReal.measurable_ofReal.comp ((hΦ.comp ((measurable_pi_apply 0).comp
        ((measurable_pi_apply 0).comp measurable_snd))).pow_const 2)
    rw [← futureLaw_of h η d v l hd hv hdl hl Ω P 1 ξ₁ (fun _ => hξ) 0 H hH hper hi₁
      1 (fun _ _ => t) (fun _ _ => ht) _ hΦ₁]
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω =>
      sq_nonneg (Y (H ω, ω)))).1 hLp.integrable_sq.hasFiniteIntegral
  have hfib : ∀ᵐ ω ∂P, ∫⁻ z, ENNReal.ofReal (Y (H ω, z) ^ 2) ∂P < ⊤ := by
    have hm : Measurable (fun h₀ => ∫⁻ z, ENNReal.ofReal (Y (h₀, z) ^ 2) ∂P) :=
      (ENNReal.measurable_ofReal.comp (hY.pow_const 2)).lintegral_prod_right'
    exact ae_of_ae_map hH.aemeasurable (ae_lt_top hm hfinite.ne)
  filter_upwards [condVar_ae_eq_condExp_sq_sub_sq_condExp (@Measurable.comap_le Ω Height mΩ inferInstance H hH) hLp, hce, hce₂,
    hfib, hper] with ω hvar h₁ h₂ hfin hp
  have hsection : (fun z => Y (H ω, z)) =ᵐ[P] fun z => F (H ω, z) :=
    (he t ⟨ht, le_rfl⟩).mono fun z hz => congrArg Φ (hz _ hp)
  have hm := hY.comp (measurable_prodMk_left (x := H ω))
  have hL : MemLp (fun z => Y (H ω, z)) 2 P := by
    apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
    exact ⟨(hm.pow_const 2).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun z => sq_nonneg (Y (H ω, z)))).2 hfin⟩
  calc
    _ = (∫ z, Y (H ω, z) ^ 2 ∂P) - (∫ z, Y (H ω, z) ∂P) ^ 2 := variance_eq_sub hL
    _ = (∫ z, F (H ω, z) ^ 2 ∂P) - (∫ z, F (H ω, z) ∂P) ^ 2 := by
      rw [integral_congr_ae hsection, integral_congr_ae (hsection.mono fun z hz =>
        congrArg (· ^ (2 : ℕ)) hz)]
    _ = _ := by rw [hvar]; exact congrArg₂ (fun a b : ℝ => a - b ^ 2) h₂.symm h₁.symm

end KPZ.Foundations
