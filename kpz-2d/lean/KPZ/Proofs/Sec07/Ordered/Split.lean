module

public import KPZ.Proofs.Sec07.Ordered.FlowLaws
public import KPZ.Proofs.Sec07.Ordered.Freeze
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.Flow.Pullback.Heights

/-! Conditional independence of the second interval with the past data retained. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.OrderedProof

open Foundations Foundations.StationaryProof

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
variable {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height}

private theorem adapted_past [IsProbabilityMeasure P] (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ) {s : ℝ} (hs : 0 ≤ s) :
    ∃ D : Height × Ω → Height × Height, Measurable D ∧
      D =ᵐ[μ.prod P] (fun z => (z.1, rightHeight η d v ξ s z)) ∧
      Indep (MeasurableSpace.comap D inferInstance)
        (noiseSigma (fun f (q : Height × Ω) => ξ f q.2) (Ici s ×ˢ univ)) (μ.prod P) := by
  let : IsProbabilityMeasure μ := hμ.1
  obtain ⟨ψ, hp, he⟩ := (flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 s hs).2.1
  let D : Height × Ω → Height × Height := fun z => (z.1, ψ ((s, z.1), z.2))
  refine ⟨D, ?_, ?_, ?_⟩
  · exact measurable_fst.prodMk (hp.comp ((measurable_const.prodMk measurable_fst).prodMk
      (measurable_snd.mono le_rfl (Regional.noiseSigma_le hξ.toIsWhiteNoise))))
  · filter_upwards [ordered_periodic_start (P := P) hμ,
      measurePreserving_snd.quasiMeasurePreserving.ae (he s ⟨hs, le_rfl⟩)] with z hz hω
    exact congrArg (Prod.mk z.1) (hω z.1 hz.1).symm
  · apply indep_of_indep_of_le_left (ordered_indep_past_future hξ s)
    apply Measurable.comap_le
    let N := noiseSigma ξ (Iic s ×ˢ univ)
    let L := (MeasurableSpace.comap (Prod.fst : Height × Ω → Height) inferInstance) ⊔
      noiseSigma (fun f (z : Height × Ω) => ξ f z.2) (Iic s ×ˢ univ)
    have hfst : Measurable[L] (Prod.fst : Height × Ω → Height) :=
      measurable_iff_comap_le.2 le_sup_left
    have hsnd : Measurable[L, N] (Prod.snd : Height × Ω → Ω) :=
      measurable_iff_comap_le.2 (ordered_noiseSigma_snd.trans_le le_sup_right)
    have hN := Regional.noiseSigma_mono (ξ := ξ)
      (Set.prod_mono (show Icc 0 s ⊆ Iic s from fun _ h => h.2) (Subset.rfl (s := (univ : Set Plane))))
    exact hfst.prodMk (hp.comp ((measurable_const.prodMk hfst).prodMk (hsnd.mono le_rfl hN)))

theorem ordered_split_joint_law [IsProbabilityMeasure P] (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (μ.prod P).map (fun z : Height × Ω => (rightState η d v ξ s z,
      flow η d v ξ s (s+t) (rightState η d v ξ s z) z.2)) =
        (μ.prod P).map (fun z : Height × Ω => (z.1, rightHeight η d v ξ t z)) := by
  let : IsProbabilityMeasure μ := hμ.1
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  obtain ⟨D, hD, hDe, hind⟩ := adapted_past hd hv hdl hlt hξ hμ hs
  let C : Height × Height → Height := center l ∘ Prod.snd
  have hC : Measurable C := (measurable_center hl hlt).comp measurable_snd
  have hX := rightState_preserving hd hv hdl hlt hξ hμ hs
  have he : C ∘ D =ᵐ[μ.prod P] rightState η d v ξ s :=
    hDe.mono fun z hz => congrArg C hz
  have hX' : MeasurePreserving (C ∘ D) (μ.prod P) μ :=
    ⟨hC.comp hD, (Measure.map_congr he).trans hX.map_eq⟩
  have hind' : Indep (MeasurableSpace.comap (C ∘ D) inferInstance)
      (noiseSigma (fun f (q : Height × Ω) => ξ f q.2) (Ici s ×ˢ univ)) (μ.prod P) := by
    refine indep_of_indep_of_le_left hind ?_
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hC.comap_le
  refine (Measure.map_congr ?_).trans (ordered_restart_law hd hv hdl hlt hξ hμ ht hX' hind')
  filter_upwards [he] with z hz
  exact congrArg (fun x => (x, flow η d v ξ s (s+t) x z.2)) hz.symm

theorem ordered_split_weighted [IsProbabilityMeasure P] (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    {W V : Height × Height → ℝ} (hW : Measurable W) (hV : Measurable V)
    (hi : Integrable (fun z : Height × Ω => W (z.1, rightHeight η d v ξ s z) *
        V (rightState η d v ξ s z, flow η d v ξ s (s+t) (rightState η d v ξ s z) z.2))
      (μ.prod P)) :
    (∫ z : Height × Ω, W (z.1, rightHeight η d v ξ s z) *
        V (rightState η d v ξ s z, flow η d v ξ s (s+t) (rightState η d v ξ s z) z.2)
      ∂μ.prod P) =
    ∫ z : Height × Ω, W (z.1, rightHeight η d v ξ s z) *
      (∫ ω, V (rightState η d v ξ s z, flow η d v ξ s (s+t) (rightState η d v ξ s z) ω) ∂P)
      ∂μ.prod P := by
  let : IsProbabilityMeasure μ := hμ.1
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  obtain ⟨D, hD, hDe, hind⟩ := adapted_past hd hv hdl hlt hξ hμ hs
  have hst : s ≤ s+t := le_add_of_nonneg_right ht
  obtain ⟨ψ, hp, he⟩ := (flowBasic η d v l hd hv hdl hlt Ω P ξ hξ s (s+t) hst).2.1
  let ambient : MeasurableSpace (Height × Ω) := inferInstance
  let N := noiseSigma ξ (Ici s ×ˢ univ)
  let : MeasurableSpace Ω := mΩ
  have hN : N ≤ mΩ := Regional.noiseSigma_le hξ.toIsWhiteNoise
  let M := N.comap (Prod.snd : Height × Ω → Ω)
  let : MeasurableSpace (Height × Ω) := ambient
  have hM : M ≤ (inferInstance : MeasurableSpace (Height × Ω)) :=
    (MeasurableSpace.comap_mono hN).trans measurable_snd.comap_le
  have hind' : Indep (MeasurableSpace.comap D inferInstance) M (μ.prod P) := by
    simpa only [M, N, ordered_noiseSigma_snd] using hind
  let R : (Height × Height) × (Height × Ω) → ℝ := fun q =>
    W q.1 * V (center l q.1.2, ψ ((s+t, center l q.1.2), q.2.2))
  have hR : Measurable[(inferInstance : MeasurableSpace (Height × Height)).prod M] R := by
    have hN' := Regional.noiseSigma_mono (ξ := ξ)
      (Set.prod_mono (show Icc s (s+t) ⊆ Ici s from Icc_subset_Ici_self) (Subset.rfl (s := (univ : Set Plane))))
    let : MeasurableSpace (Height × Ω) := M
    have hC : Measurable (fun q : (Height × Height) × (Height × Ω) => center l q.1.2) :=
      (measurable_center hl hlt).comp measurable_fst.snd
    have hS : Measurable[M, N] (Prod.snd : Height × Ω → Ω) :=
      measurable_iff_comap_le.2 le_rfl
    exact (hW.comp measurable_fst).mul (hV.comp (hC.prodMk
      (hp.comp ((measurable_const.prodMk hC).prodMk
        ((hS.mono le_rfl hN').comp measurable_snd)))))
  have hper := rightHeight_periodic hd hv hdl hlt hξ hμ hs
  have hψ := he (s+t) ⟨hst, le_rfl⟩
  have hEq : (fun z : Height × Ω => W (z.1, rightHeight η d v ξ s z) *
        V (rightState η d v ξ s z, flow η d v ξ s (s+t) (rightState η d v ξ s z) z.2))
      =ᵐ[μ.prod P] (fun z => R (D z, z)) := by
    filter_upwards [hDe, hper, measurePreserving_snd.quasiMeasurePreserving.ae hψ] with z hz hpz hω
    simp only [R, hz, rightState, hω _ (Pullback.periodic_center hpz)]
  have hw := ordered_weighted_freeze_sigma hD hM hind' hR (hi.congr hEq)
  refine (integral_congr_ae hEq).trans (hw.trans (integral_congr_ae ?_))
  filter_upwards [hDe, hper] with z hz hpz
  simp only [R, hz, integral_const_mul, rightState]
  congr 1
  have hm : Measurable (fun ω => V (center l (rightHeight η d v ξ s z),
      ψ ((s+t, center l (rightHeight η d v ξ s z)), ω))) :=
    hV.comp (measurable_const.prodMk
      (hp.comp (measurable_const.prodMk
        (measurable_id'' (Regional.noiseSigma_le hξ.toIsWhiteNoise)))))
  exact (ordered_integral_preserving measurePreserving_snd hm).trans
    (integral_congr_ae (hψ.mono fun ω hω => by simp only [← hω _ (Pullback.periodic_center hpz)]))

end KPZ.OrderedProof
