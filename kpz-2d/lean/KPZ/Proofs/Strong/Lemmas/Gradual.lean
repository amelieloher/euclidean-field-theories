module

public import KPZ.Statements.Strong.Lemmas.Gradual
import KPZ.Proofs.Sec09b.Grouping.Height
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Foundations.Maps.MapNoise
import KPZ.Proofs.Foundations.Maps.SpaceTimeMaps

/-! # Paper 2, Lemma 6.4, from `KPZ.Grouping.gradual_height_bound`

The private lemma `translate_regular` is copied from `Proofs/Sec09b/Grouping/Height.lean`.
-/

open MeasureTheory

namespace KPZ.Strong

private theorem translate_regular {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsRegularWhiteNoise ⊤ ξ P) {g : ℝ → Plane}
    (hg : Measurable g) : IsRegularWhiteNoise ⊤ (translateNoise g ξ) P := by
  obtain ⟨hm, he⟩ := (spaceTimeMaps ⊤ (by simp)).1 0 g hg
  exact (mapNoise_isWhiteNoise ⊤ ⊤ _ 1 hm (by norm_num) (by simpa using he)
    Ω P ξ hξ.toIsWhiteNoise).2.1 hξ

/-- The three displacements at the ends of the ramps are at most the largest displacement on
`[u, w]`. -/
private theorem endpointDisp_le_sup {u a b w : ℝ} (hua : u < a) (hab : a ≤ b) (hbw : b < w)
    (Y : Path) : Grouping.endpointDisp u a b w Y ≤ ⨆ r : Set.Icc u w, ‖Y r - Y u‖ := by
  have hbdd : BddAbove (Set.range fun r : Set.Icc u w => ‖Y r - Y u‖) := by
    have hc : BddAbove ((fun r => ‖Y r - Y u‖) '' Set.Icc u w) :=
      isCompact_Icc.bddAbove_image (Continuous.continuousOn (by fun_prop))
    refine BddAbove.mono ?_ hc
    rintro _ ⟨r, rfl⟩
    exact Set.mem_image_of_mem (fun r => ‖Y r - Y u‖) r.2
  have hle (r : ℝ) (hr : r ∈ Set.Icc u w) :
      ‖Y r - Y u‖ ≤ ⨆ r : Set.Icc u w, ‖Y r - Y u‖ :=
    le_ciSup (f := fun r : Set.Icc u w => ‖Y r - Y u‖) hbdd ⟨r, hr⟩
  exact max_le (hle a ⟨hua.le, hab.trans hbw.le⟩)
    (max_le (hle b ⟨hua.le.trans hab, hbw.le⟩) (hle w ⟨(hua.trans_le hab).le.trans hbw.le, le_rfl⟩))

/-- **Lemma 6.4 of paper 2** (The price of a gradual translation). -/
public theorem gradualTranslation : GradualTranslation.Stmt := by
  intro η d v hd hv Ω _ P _ ξ hξ t u a b w ht hu hua hab hbw hwt x h G Gφ D hD
  have hh : 0 < h := lt_min (sub_pos.2 hua) (sub_pos.2 hbw)
  have hE (Y : Path) : 0 ≤ Grouping.endpointDisp u a b w Y :=
    (norm_nonneg _).trans (le_max_left _ _)
  have hsq (Y : Path) : Grouping.endpointDisp u a b w Y ^ 2 ≤ D Y ^ 2 :=
    pow_le_pow_left₀ (hE Y) (endpointDisp_le_sup hua hab hbw Y) 2
  have hR : Integrable (fun p => Grouping.endpointDisp u a b w p.2 ^ 2)
      (heightSampledLaw η d v P ξ t) := by
    refine hD.mono' (((Grouping.measurable_endpointDisp u a b w).comp
      measurable_snd).pow_const 2).aestronglyMeasurable (.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hsq p.2
  have hbound := Grouping.gradual_height_bound (L := h) hd hv ht hu hh (min_le_left _ _) hab
    (min_le_right _ _) hwt hξ x hR
  have hG : MemLp G 2 P := Foundations.twoEndedIntegrable η d v ⊤ hd hv le_top Ω P ξ
    hξ.toIsWhiteNoise 0 t (by linarith) 0 0 2 ENNReal.ofNat_ne_top
  have hGφ : MemLp Gφ 2 P := Foundations.twoEndedIntegrable η d v ⊤ hd hv le_top Ω P _
    (translate_regular hξ (gradualRamp u a b w x).continuous.measurable).toIsWhiteNoise 0 t
    (by linarith) 0 0 2 ENNReal.ofNat_ne_top
  refine ⟨(hG.sub hGφ).integrable_sq, hbound.trans ?_⟩
  have hint : ∫ p, Grouping.endpointDisp u a b w p.2 ^ 2 ∂heightSampledLaw η d v P ξ t ≤
      ∫ p, D p.2 ^ 2 ∂heightSampledLaw η d v P ξ t :=
    integral_mono hR hD fun p => hsq p.2
  have h4 : 4 * (‖x‖ ^ 2 / h) ^ 2 = 4 * ‖x‖ ^ 4 / h ^ 2 := by rw [div_pow]; ring
  have h36 : 36 * (‖x‖ / h) ^ 2 = 36 * ‖x‖ ^ 2 / h ^ 2 := by rw [div_pow]; ring
  rw [h4, h36]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hint (by positivity))

end KPZ.Strong
