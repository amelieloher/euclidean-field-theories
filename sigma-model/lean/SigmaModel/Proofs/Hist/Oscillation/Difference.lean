module

public import SigmaModel.Proofs.Hist.Oscillation.Integration

/-!
# HistoryInverseOscillation: generator difference
The retained generator and the rate variation in P2:L2061–2070, with the exit term
placed on the left for the inverse estimate.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryInverseOscillation

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [Fintype J] [LinearOrder J]
  {R n : ℕ}
  {d : StepData X Y (Site R R) J n} {E : Set d.Word} {r : State X Y n}
  {F G : d.Collection → ℂ} {γ : d.Collection} {g : d.Word}

private abbrev deaths (G : d.Collection → ℂ) (γ : d.Collection) : ℂ :=
  ∑ j ∈ members γ, (G (Collection.erase γ j) - G γ)

private theorem deaths_difference (hg : insertionAllowed d E r γ g) :
    deaths G (Collection.insert γ g) - deaths G γ =
      (∑ j ∈ members γ, d.delta E r G (Collection.erase γ j) g) -
        ((members γ).card + 1 : ℂ) * d.delta E r G γ g := by
  classical
  unfold deaths
  rw [insert_members hg, Finset.sum_insert (insert_slot_not_mem hg), erase_insert_at_slot hg]
  rw [add_sub_assoc, ← Finset.sum_sub_distrib]
  have hs := Finset.sum_congr rfl (fun j hj => show
      (G (Collection.erase (Collection.insert γ g) j) - G (Collection.insert γ g)) -
          (G (Collection.erase γ j) - G γ) =
        d.delta E r G (Collection.erase γ j) g - d.delta E r G γ g by
    rw [erase_insert_of_mem hg hj]
    simp only [delta_of_allowed G (insertion_allowed_after_erase hg j), delta_of_allowed G hg]
    abel)
  rw [hs, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [show G γ - G (Collection.insert γ g) = -d.delta E r G γ g by
    simp [delta_of_allowed _ hg]]
  ring

abbrev rateChange (E : Set d.Word) (r : State X Y n) (γ : d.Collection) (g h : d.Word) : ℝ :=
  d.rate E r (Collection.insert γ g) h - d.rate E r γ h

abbrev retainedBirth (E : Set d.Word) (r : State X Y n) (G : d.Collection → ℂ)
    (γ : d.Collection) (g h : d.Word) : ℂ :=
  (d.rate E r (Collection.insert γ g) h : ℂ) * d.delta E r G (Collection.insert γ h) g

abbrev birthVariation (E : Set d.Word) (r : State X Y n) (G : d.Collection → ℂ)
    (γ : d.Collection) (g h : d.Word) : ℂ :=
  (rateChange E r γ g h : ℂ) * d.delta E r G γ h

private abbrev births (E : Set d.Word) (r : State X Y n) (G : d.Collection → ℂ)
    (γ : d.Collection) (h : d.Word) : ℂ :=
  (d.rate E r γ h : ℂ) * d.delta E r G γ h

private theorem births_difference_pointwise (hg : insertionAllowed d E r γ g) (h : d.Word) :
    births E r G (Collection.insert γ g) h - births E r G γ h =
      retainedBirth E r G γ g h + birthVariation E r G γ g h -
        (d.rate E r (Collection.insert γ g) h : ℂ) * d.delta E r G γ g := by
  classical
  by_cases hh : insertionAllowed d E r (Collection.insert γ g) h
  · obtain ⟨hh', hc⟩ := (insertion_allowed_after_insert hg).mp hh
    have hg' := (insertion_allowed_after_insert hh').mpr ⟨hg, hc.symm⟩
    simp only [births, retainedBirth, birthVariation, rateChange, Complex.ofReal_sub,
      delta_of_allowed G hh, delta_of_allowed G hh', delta_of_allowed G hg', delta_of_allowed G hg,
      compatible_insert_comm hg hh]
    ring
  · have hzero := rate_eq_zero_of_forbidden hh
    simp [births, retainedBirth, birthVariation, rateChange, hzero, neg_mul]

theorem integrable_retained_birth (hr : RateBounds (d := d) E r)
    [IsFiniteMeasure (reference d)] (hG : Measurable G) (hb : boundedTest G) :
    Integrable (retainedBirth E r G γ g) (reference d) := by
  obtain ⟨M, hM, hB⟩ := hb
  have hm : Measurable (fun η => d.delta E r G η g) := by
    classical
    have ha : MeasurableSet {η : d.Collection | insertionAllowed d E r η g} := by
      have hp : Measurable (fun η : d.Collection => d.rate E r η g) :=
        hr.measurable.comp (measurable_id.prodMk (measurable_const (a := g)))
      simpa only [Set.preimage, Set.mem_Ioi, rate_pos_iff] using
        hp (t := Set.Ioi 0) measurableSet_Ioi
    have hi : Measurable (fun η : d.Collection => Collection.insert η g) := by
      by_cases hf : g.1.failures.Nonempty
      · simp only [insert_eq_update hf]
        exact measurable_update_left
      · have he : (fun η : d.Collection => Collection.insert η g) = id := by
          funext η
          simp [Collection.insert, hf]
        rw [he]
        exact measurable_id
    unfold StepData.delta
    exact ((hG.comp hi).sub hG).ite ha measurable_const
  exact hr.integrable_mul _ (hm.comp (measurable_insert_word γ))
    (mul_nonneg (by norm_num) hM) (fun h => norm_delta_le hM hB _ _)

theorem integrable_birth_variation (hr : RateBounds (d := d) E r)
    [IsFiniteMeasure (reference d)] (hG : Measurable G) (hb : boundedTest G) :
    Integrable (birthVariation E r G γ g) (reference d) := by
  obtain ⟨M, hM, hB⟩ := hb
  have hm := measurable_delta hG γ (hr.section_measurable γ)
  have hi (η : d.Collection) := hr.integrable_mul η hm
    (mul_nonneg (by norm_num) hM) (norm_delta_le hM hB γ)
  convert (hi (Collection.insert γ g)).sub (hi γ) using 1
  funext h
  simp only [birthVariation, rateChange, Complex.ofReal_sub, sub_mul, Pi.sub_apply]

private theorem integral_births_difference (hg : insertionAllowed d E r γ g)
    (hr : RateBounds (d := d) E r) [IsFiniteMeasure (reference d)]
    (hG : Measurable G) (hb : boundedTest G) :
    (∫ h, births E r G (Collection.insert γ g) h ∂reference d) -
        (∫ h, births E r G γ h ∂reference d) =
      (∫ h, retainedBirth E r G γ g h ∂reference d) +
        (∫ h, birthVariation E r G γ g h ∂reference d) -
        ((∫ h, d.rate E r (Collection.insert γ g) h ∂reference d) : ℂ) * d.delta E r G γ g := by
  obtain ⟨M, hM, hB⟩ := hb
  have hi (η : d.Collection) : Integrable (births E r G η) (reference d) :=
    hr.integrable_mul η (measurable_delta hG η (hr.section_measurable η))
      (mul_nonneg (by norm_num) hM) (norm_delta_le hM hB η)
  have hret := integrable_retained_birth (γ := γ) (g := g) hr hG ⟨M, hM, hB⟩
  have hvar := integrable_birth_variation (γ := γ) (g := g) hr hG ⟨M, hM, hB⟩
  have hconst := hr.integrable_mul (Collection.insert γ g) (measurable_const
    (a := d.delta E r G γ g)) (norm_nonneg _) (fun _ => le_rfl)
  have hadd : Integrable (fun h => retainedBirth E r G γ g h + birthVariation E r G γ g h)
      (reference d) := hret.add hvar
  calc
    _ = ∫ h, retainedBirth E r G γ g h + birthVariation E r G γ g h -
        (d.rate E r (Collection.insert γ g) h : ℂ) * d.delta E r G γ g ∂reference d := by
      rw [← integral_sub (hi _) (hi _)]
      exact integral_congr_ae (ae_of_all _ (births_difference_pointwise hg))
    _ = _ := by
      rw [integral_sub hadd hconst, integral_add hret hvar, integral_mul_const,
        integral_complex_ofReal]

abbrev exitRate (E : Set d.Word) (r : State X Y n) (γ : d.Collection) (g : d.Word) : ℝ :=
  (members γ).card + ∫ h, d.rate E r (Collection.insert γ g) h ∂reference d

theorem inverse_difference (hg : insertionAllowed d E r γ g) (hr : RateBounds (d := d) E r)
    [IsFiniteMeasure (reference d)] (hG : d.inverseEquation E r F G) :
    (1 + (exitRate E r γ g : ℂ)) * d.delta E r G γ g =
      d.delta E r F γ g + (∑ j ∈ members γ, d.delta E r G (Collection.erase γ j) g) +
        (∫ h, retainedBirth E r G γ g h ∂reference d) +
        (∫ h, birthVariation E r G γ g h ∂reference d) := by
  classical
  have he (η : d.Collection) (ha : d.active E r η) :
      -(deaths G η + ∫ h, births E r G η h ∂reference d) =
        F η - ∫ ν, F ν ∂d.π E r := by
    simpa only [StepData.generator, ite_eq_left ha] using hG.2.2.2.1 η ha
  have hd := deaths_difference (G := G) hg
  have hb := integral_births_difference (G := G) hg hr hG.1 hG.2.1
  rw [delta_of_allowed F hg]
  simp only [exitRate, Complex.ofReal_add, Complex.ofReal_natCast, integral_complex_ofReal] at *
  linear_combination hd + hb + he (Collection.insert γ g) (insert_active hg) - he γ hg.1

end
end SigmaModel.HistoryInverseOscillation

